# LeanIn 0.34 reshape — plan of record

> Plan for reshaping the LeanIn adapter package (`packages/amqp-leanin`) and the F1/F2/A1/A2/S2/S1
> DAG items onto the LeanIn v0.34.0 / `sc_tls` v0.9.0 owner-lane shape. It follows the
> 2026-12-25 spike (`RECORD/LeanIn034Spike.md`) and the direction in `ROADMAP.md`
> §"LeanIn 0.34 and the reshaped AMQP client and service host". It supersedes the earlier
> "combined 0.12 migration after S1" plan and retires `wi/s1`. No code is changed by this record;
> each slice below lands its own code, contracts and evidence.

## Working principles

- **Ask upstream instead of working around it.** The runtime and engine dependencies are our own
  (`scidonia/leanin`, `scidonia/sc-tls-lean`, and the worked examples `scidonia/sc-http-lean` and
  `scidonia/nats-lean`, renamed from `leanin-nats`). When one of them is the limiting factor, raise
  it with the owning repository — a request or issue to the live session or the repo — and prefer
  waiting for the fix or an agreed issue over building an elaborate local workaround. This applies
  only to our own Scidonia dependencies; third-party constraints still need local designs.
- **The pure specification and engine layers stay untouched.** `lean/Spec`, `lean/Generated`,
  `lean/Client/*` engines, the message model, profiles and SASL construction are the core; the
  adapter only drives them.
- **Owner lane owns connection state; handlers own themselves.** A connection runs as one body on
  its owner lane (`Runtime.connectPinned`); handlers run on their own carriers and reach the
  connection through a bounded command queue with reply cells. No shared mutable connection objects,
  no per-link tasks.
- **Never cancel the in-flight native IO.** One native read is accepted at a time and may not be
  recalled; commands, per-link stops, close and deadlines never rely on cancelling it.
- **Old evidence is history.** The 0.10.1 contracts and proofs of the replaced mechanism
  (`Channel`, `Driver`, `Supervisor`, `Host`) remain in git history and `RECORD/`; each slice
  re-states and re-pins the intent it carries on the new mechanism.

## Pins and build scaffold — slice 0 (revised F1)

Pins: `scidonia/leanin` **v0.34.0** at tag commit `49e73fd50da0d53ab2f9dbf07b659b24ef84397d`, and
`scidonia/sc-tls-lean` **v0.9.0** at `d6496a88f9a08288b9fb418a40144095175deb86` (both already
materialised in the spike).

Changes:

- `flake.nix`: bump the `leanin` and `sc_tls` inputs to those revisions; update their comments;
  regenerate `flake.lock`. The `leanin` shell adds `pkgs.openssl` (out) beside `pkgs.openssl.dev`
  and, if the C bridges need them, `pkg-config` and the clang wrapper as `sc_tls`'s own shell does.
  `provision_leanin_dependencies` needs no new loop entry: the copied LeanIn tree includes its
  sibling `leanin-core` package; `sc_tls` stays a direct requirement (LeanIn 0.34 declares none, so
  the old comment about overriding a transitive Git `sc_tls` requirement is removed).
- `packages/amqp-leanin/lakefile.lean`: keep the path requirements (`LeanIn`, `sc_tls`,
  `specamqp`), add `require «leanin-core» from ".../LeanIn/leanin-core"`, set
  `precompileModules := true` on `lean_lib AmqpLeanIn` (LeanIn modules carry `@[extern]` opaques
  whose native archives must be linked), and give the executable explicit link arguments for the
  native libraries it uses (`-luv -lssl -lcrypto`, plus LeanIn's exported archives or an rpath so
  no `LD_LIBRARY_PATH` is needed at run time). Regenerate `lake-manifest.json`.
- **Build consequence:** the package's default library build now needs the native inputs, so it
  moves to the `leanin` shell; the aggregate gate and `packages/amqp-leanin/README.md` (pins table,
  build, API surface) are updated accordingly.
- **Superseded 0.10.1 code is removed in this slice**: `AmqpLeanIn/Channel.lean`,
  `Error.lean`, `Client.lean`, `Driver.lean`, `Supervisor.lean`, `Auth.lean` and the old test
  drivers under `tests/{channel,client,auth,supervisor}/` are deleted, because they import LeanIn
  APIs removed by 0.11–0.34 and the package cannot build with them present. The `*-contract.md`
  files are rewritten by the item that owns each surface; until then git history holds the old
  text. `AmqpLeanIn.lean` becomes the new echo smoke: a `connectPinned`/`PinnedConn` loopback echo
  with the one-read-arm/one-writer shape from the spike.
- `wi/s1` is not merged; see "Retiring `wi/s1`".

Evidence for slice 0: offline `lake build` in the `leanin` shell; the loopback echo smoke runs and
prints its pass line; the pinned revisions appear in `flake.lock`; no LeanIn import in `lean/Spec`,
`lean/Contracts`, `lean/Proofs`; the superseded modules are absent from the tree.

## Slice 1 — F2: pinned TLS carrier over `sc_tls` sessions

- `Channel.lean` becomes a pinned byte carrier over `PinnedConn` with a `Tls.Session` /
  `Tls.Server.Session` pump on the connection owner lane: session config from the connect options
  (host, CA file, client cert/key), handshake, `feed`/`takeOutput`/`read`/`write`/`shutdown`,
  `inputEof` once on transport EOF, ciphertext through `recvAsync`/`sendAllAsync`, `takeOutput`
  drained after **every** session call, typed `Tls.Error` failures (`.untrustedCa`,
  `.hostnameMismatch`, `.truncated`, …), clean `close_notify` (`.eof`) distinct from truncation.
- `Error.lean` replaces `LeanIn.Net.Tls` with `sc_tls`'s `Tls.Error` (LeanIn 0.34 has no TLS).
- Deadlines/cancellation use the owner-lane controls (`PinnedRecvControls` / `recvWithPinned`),
  never recalling an accepted native read; post-close operations fail with the typed closed error.
- Evidence: verified loopback exchange; untrusted CA and hostname mismatch refused with typed
  errors; clean close vs abrupt truncation; deadline/cancel typed failures; post-close refusal;
  `takeOutput`/`inputEof` discipline checked by the tests.
- Open decision: TLS duplex policy — sequential single-direction pump (reject `wantRead` on write,
  as the H2 client does) or one serialized session gate for overlapping read/write. Ask upstream if
  the chosen policy needs a `Tls.Session` change.

## Slice 2 — A1: owner-lane client driver

- `Driver.lean` becomes the `Runtime.connectPinned` body: one in-flight native read arm
  (`Submitted`/`selectOwner` or `readEvent`), a `Task.Join` wake cell with pending commands, a
  single serialized writer that batches octets into `sendAllAsync` (flush at end of turn, before
  parking, at a threshold; order preserved), the five pure engines plus link/session/credit/
  delivery/epoch tables, inbound frame demux and assembly, and an owner-lane close/drain state
  machine (`Pinned.finally` cleanup or explicit ordering; read slot drained before close).
- `Client.lean` is the public handle: commands posted to the connection owner lane and awaited
  through reply cells; send, receive, settlement, accounting, close and drain over the pure engine.
  Deferred settlement and connection-epoch identity are carried into delivery keys.
- SASL (A2 `Auth.lean`) runs inline on the owner lane over the verified carrier before the AMQP
  open; its credential/redaction logic is kept and its adapter changes from `Channel` to the new
  carrier seam.
- Evidence: loopback end-to-end send/receive with settlement and accounting; exactly one native
  read in flight (no second read observed) and none cancelled by commands; concurrent callers
  serialized through the single writer with batch order/flush points; close with an in-flight read
  returns without waiting on or cancelling it and leaves no unsettled work unaccounted; deferred
  settlement and epoch identity; AUTH* re-pinned (loading, PLAIN inline, typed rejection,
  redaction with affirmative control).
- Benchmark: port the spike's TCP actor modes (10k ping-pong p50/p99, 50k pipelined frames with
  window 64, 500 ms idle turns/CPU ticks) as a `bench` target with the spike baselines recorded.

## Slice 3 — S2: connection supervisor over `connectPinned` episodes

- `Supervisor.lean` runs `connectPinned` episodes and consumes `.done`/`.lost`: reconnect with the
  stated bounded backoff (100 ms exponential, capped at 1 s) driven by the injected harness clock,
  re-attach links under a pure on-loss policy (unsettled deliveries become link-detached; no old
  delivery tag is settled on a new link; reattach in retained order; resume credit), and keep the
  cumulative settled ledger across epochs.
- Close/drain is one state machine settling the single root and its waiters; no cross-loop
  `runtime.done` waits. CBS re-auth (when a profile needs it) runs on the handler worker and only
  the token application crosses to the owner lane.
- Evidence: dropped loopback connection re-established within the bound; links re-attached and no
  settled delivery replayed; unsettled deliveries link-detached and no old tag settled on a new
  link; settled ledger across epochs; supervisor-root liveness and close after a retained failure.

## Slice 4 — S1: service host on owner-lane source machines

- `Host.lean`: the host serves a configured set of sources; each source is a born-pinned
  connection machine on its owner lane (from S2/S1's own connection body). Handlers run on worker
  carriers with compiled machines, reached from the owner lane through a bounded
  `LaneHandoff.Mpsc`/`StreamMailbox` command queue and a reply `Task.Join` per delivery; handlers
  may await LeanIn work inline on their carrier.
- Ownership note (DAG amendment revision 7): the source connection body is the existing
  owner-lane A1/S2 body, extended additively by S1 rather than duplicated. `Driver.lean` and
  `Client.lean` gain a configurable receiver credit window replenished at settlement, and
  `Supervisor.lean` gains `drainReceiver` with retained drain intent; the defaults keep the A1
  and S2 contract behavior unchanged. `Host` is built on `Supervisor`, and `prepare` receives
  the connected supervisor.
- Credit is owner-lane state: receiver credit is released at settlement and tied to a **bounded**
  handler-admission queue; host-wide concurrency is an admission bound. Ordering is one in-flight
  delivery per ordered link, with parallelism across links; workers return typed disposition
  (accept/release/reject/modify) and credit intents that the owner applies in order through E5.
- Drain stops credit (AMQP drain Flow, idempotent), waits for admitted handlers under a configured
  **drain deadline** (typed expiry outcome; no product duration claim), settles what completed and
  closes. Close is the owner-lane close state machine; the peer observes `CLOSE_RECEIVED` then
  `P1_EOF` inside a liveness harness bound, not a product deadline. The `prepare` hook keeps its
  one-time source-setup role: a step run once on the source's own loop with its connected
  supervisor before serving starts.
- `Service.lean` keeps its vocabulary (sources, handlers, policies, accounting) and adapts
  signatures to the handler/owner-lane split.
- Evidence: re-pinned protocol service scenarios — multi-source loopback with bounded concurrency
  and per-source owner-lane machines; handler failure releases or rejects per policy and never
  accepts; deferred settlement across the handoff; drain stops credit, waits admitted handlers
  under the drain deadline, and settles them (typed deadline outcome); close with peer
  `CLOSE_RECEIVED`/`P1_EOF`; per-link ordering with cross-link parallelism; credit released at
  settlement.
- Benchmark: port the spike's bounded-`Mpsc` handoff-versus-inline mode (no-timer and 1 ms timer;
  spike: +16 µs p50 / +20 µs average) and the TLS clean/truncation mode.

## Tests and contracts re-pin

The old mechanism-specific drivers (about 13k lines) do not compile against the new shape and are
replaced by each item; the assertions of intent carry over:

- **F2 `tests/channel`**: keep verified exchange, untrusted CA/hostname typed failures, truncated
  close vs `close_notify`, post-close refusal; drop the old TLS stream/teardown-race contracts.
- **A1 `tests/client`**: keep the AMQP wire and accounting intents; add single-read-in-flight,
  close-with-in-flight-read, writer batch order/flush, concurrent-send serialization, deferred
  settlement/epoch identity.
- **A2 `tests/auth`**: keep credential loading, typed rejection and redaction; add inline PLAIN
  ordering before the AMQP open.
- **S2 `tests/supervisor`**: keep drop/reconnect/reattach, no settled replay, backoff bound and
  ledger; add link-detached marking and no-old-tag settlement.
- **S1 `tests/service`**: keep multi-source serving, credit/drain Flow fields, failure disposition
  (release/reject, never accept), deferred settlement, drain-waits-handlers, detached-close
  scenarios; drop the `Gate`/`Watch`/`nextDispatchSnapshot`/`withCarrierLoop`/per-source-thread and
  overlay-patch scenarios (`E2-concurrent`, `CLOSE_CANCEL`, `ASK_CANCEL`, `SOURCE_FAILURE`,
  `C8_RAW`'s Gate-slot rationale, `E4` Gate-idle, and C2/C3 scenarios using internal barriers).
  `peer.py` and the harness patterns are reused; drivers run on registered carrier lanes
  (`Runtime.withCarrierLoop`/`runOn` where needed).
- Harness commands change: native archives are folded into `libleanin_LeanIn.so`; interpreter runs
  load `libleanin_LeanIn.so`, `libtls_Tls.so` and `libopenssl.so`; the old `--load-dynlib` lines are
  replaced wherever they appear.

## Benchmarks and baselines

Carry the spike's four measurements into a package `bench` target as slices land and record the
baselines: loopback ping-pong p50 ≈ 25 µs (p99 36–44 µs), 50k pipelined frames (window 64) ≈ 40–44
MB/s, 500 ms idle = 1 turn / 0 CPU ticks, TLS clean vs truncation pass, and bounded-`Mpsc` handler
handoff +16 µs p50 / +20 µs average over inline (no timer), +18–33 µs with a 1 ms timer.

## Upstream requests instead of workarounds

The spike surfaced several places where the cleanest fix belongs upstream. Raise them with the
owning repository rather than coding around them; if a fix is not immediate, file an issue and
continue with the smallest acceptable interim choice, recorded here:

- `scidonia/sc-tls-lean`: `Tls.ReadOutcome` has no `Repr` (cost a pattern-match shim in the spike);
  confirm the intended client surface for `negotiatedAlpn` (and add subject/peer accessors only if
  the AMQP profiles need them).
- `scidonia/leanin`: `PinnedConn` has no cross-lane close (owner-lane only today — check whether
  A1/S2 need one); `Task.cancel` is synchronous/unbounded (consider a documented bounded or
  deferred cancellation form if drain warrants it); `servePinned`/caller-owned loop guidance for
  long-lived client connections (`Runtime.runFresh` vs `servePinned`), and the `Tls.ReadOutcome` /
  `PinnedConn` docs that the spike had to reconstruct.
- `scidonia/sc-http-lean` and `scidonia/nats-lean`: worked-example templates only; no runtime
  dependency for AMQP on TCP/TLS (WebSockets, if in scope later, would consume sc-http-lean's
  `websocket-leanin`).

## Decisions to settle before coding each slice

1. TLS duplex policy (sequential pump rejecting `wantRead` on write vs one serialized session
   gate) — F2.
2. Public API surface names and signatures: keep `Channel`/`Client`/`Host`/`Service` names? shape of
   the public `Client` handle (request-handle vs compiled `Pinned` machine); `Host.start` options.
3. Drain deadline: configuration surface, default, and typed expiry outcome.
4. On-loss observation: how handlers/callers observe link-detached deliveries; whether reattach is
   automatic in S2 or a caller decision.
5. Service Bus AMQP-over-WebSockets in v1 scope (no by default; it would add `sc-http-lean` and a
   `ws`/`wss` carrier).
6. S1 worker/executor topology and host-wide concurrency enforcement; multiple connections per
   source for tenant/credit isolation.
7. `wi/s1` worktree disposition after harvesting (archive or delete; see below).

## Retiring `wi/s1`

- `wi/s1` is **retired as a delivery branch**: it is not merged. Its tip is `1cbf9a3c` (the C10
  contract correction commit); the worktree also holds uncommitted work (untracked
  `AmqpLeanIn/Service.lean` and `tests/service/`, modified `Driver.lean`/`Supervisor.lean`) that
  cannot build from the committed tip alone.
- Keep the branch and worktree **frozen as reference** until the S1 slice has harvested: the
  deferred-settlement and receiver-drain Flow semantics, the `prepare` hook intent, the C10
  close-with-peer-`P1_EOF` contract, the C8_RAW deterministic `.ok` red / retained-primary close
  rows, and `peer.py`. Do not make further edits to it.
- After harvesting, delete the worktree and branch (the old evidence is already in git history and
  `RECORD/`), or archive them under a tag if the branch is wanted for reference; the plan's
  default is deletion.

## What is deliberately out of scope

- Re-implementing the pure specification or engine layers, proofs, the endpoint track and its
  corpus.
- Keeping the 0.10.1 `withCarrierLoop`/`runOn`/Gate/Watch host design or a `Channel` wrapper over
  LeanIn's removed TLS.
- Adopting `sc-http-lean`'s `TransportLeanin` HTTP types wholesale; only the pure-core plus
  owner-lane-driver pattern is reused.
- Windows; third-party dependency changes.
