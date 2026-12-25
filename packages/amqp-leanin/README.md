# amqp-leanin

The LeanIn adapter for the SpecAMQP client. It is a separate Lake package and
unproved IO code: its LeanIn runtime and socket layer are not part of the
root package's specification or proof tree. The pure client engine lives
under `lean/Client/`; this package is the runtime boundary beneath it.

## Pins

| component | pin |
|---|---|
| Lean | `leanprover/lean4:v4.35.0` (`lean-toolchain`) |
| LeanIn | `scidonia/leanin` `v0.34.0`, commit `49e73fd50da0d53ab2f9dbf07b659b24ef84397d` |
| sc_tls | `scidonia/sc-tls-lean` `v0.9.0`, commit `d6496a88f9a08288b9fb418a40144095175deb86` |

The root `flake.lock` records the upstream LeanIn and sc_tls revisions and their
content hashes, and the root flake materialises those sources. The `leanin`
shell copies them to the gitignored `lean/.lake/amqp-leanin/packages`, where
`LeanIn/` carries its sibling `leanin-core` package at
`LeanIn/leanin-core/` and `sc_tls/` holds the OpenSSL session bridge. The
package's `lake-manifest.json` records `leanin`, `«leanin-core»`, `tls`, and
`specamqp` as path dependencies pointing at those trees and the repository's
`lean/` package, keeping the inherited mathlib closure entries, so a build
resolves every dependency locally instead of fetching a Git revision. LeanIn
0.34 declares only its sibling `leanin-core`; it declares no `sc_tls`
requirement, so `tls` is a direct requirement of this package. Build results
are written to `lean/.lake/amqp-leanin/build`.

The `leanin` shell is the pinned `spec` shell plus libuv and OpenSSL
development and runtime inputs, which the LeanIn runtime and the sc_tls C
bridge compile and link against. The root `spec` shell stays compiler-only:
it runs the root specification build and contracts and supplies no native
inputs to this package.

## Building

The package is not part of the root `lake build`. Its default library sets
`precompileModules := true`, so it needs the `leanin` shell's native inputs;
build the library, the echo executable, and the channel, client,
authentication and supervisor contract drivers from the repository root with:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline --no-update-lock-file .#leanin --command \
  bash -euc 'cd packages/amqp-leanin && LAKE_NO_CACHE=1 lake build && LAKE_NO_CACHE=1 lake build amqp-leanin-echo && LAKE_NO_CACHE=1 lake build amqp-leanin-channel-contract && LAKE_NO_CACHE=1 lake build amqp-leanin-client-contract && LAKE_NO_CACHE=1 lake build amqp-leanin-auth-contract && LAKE_NO_CACHE=1 lake build amqp-leanin-supervisor-contract'
```

The first realisation of the flake needs the network; later shell entries and
the package build are offline. `amqp-leanin-echo`,
`amqp-leanin-channel-contract`, `amqp-leanin-client-contract`,
`amqp-leanin-auth-contract` and `amqp-leanin-supervisor-contract` are
non-default targets, so `lake build` alone
builds only the library. Lake 4.35 keeps a compiled configuration cache in the
package's own `.lake/config`, which is not configurable; it is transient build
state.

## API surface

The package has seven modules: the root `AmqpLeanIn` module holding the loopback
echo smoke, `AmqpLeanIn.Error` holding the typed failure vocabulary,
`AmqpLeanIn.Channel` holding the verified TLS byte carrier,
`AmqpLeanIn.Driver` holding the owner-lane connection machine and the shared
vocabulary types in namespace `AmqpLeanIn.Client`, `AmqpLeanIn.Client`
holding the public opaque boundary that re-exports those types and operations,
`AmqpLeanIn.Auth` holding the SASL PLAIN credential layer, and
`AmqpLeanIn.Supervisor` holding the long-lived owner-lane connection supervisor
that reconnects client episodes and re-attaches its links.

`AmqpLeanIn.lean` is the package's root module and the echo smoke. It drives
LeanIn 0.34's owner-lane transport: a dedicated listener thread serves one
loopback connection with `Runtime.serveGroupCarriers` and echoes
length-prefixed frames on the connection's `PinnedConn`; a client episode on
`Runtime.connectPinned` sends one framed payload containing every byte value
once through one `PinnedConn.sendAllAsync` writer, reads with at most one
`PinnedConn.readEvent` in flight at a time, compares the echoed frame with the
payload, and closes the `PinnedConn` before returning. No broker, TLS session,
injected harness clock, or randomness is involved; the 10 s dial timeout passed
to `Runtime.connectPinned` is the only clock use, and apart from that dial
timeout the echo round trip does not depend on elapsed time.

`AmqpLeanIn.Error` is one inductive error type with constructors `.net
(LeanIn.Net.Error)`, `.tls (Tls.Error)`, `.serverTls (Tls.Server.Error)`,
`.closed`, `.deadline`, `.cancelled`, and `.writeNeedsRead`. It carries hand-written
`BEq` and `Repr` instances over the underlying error types, so callers branch on
the constructor rather than parsing diagnostic text. `.serverTls` carries a
server-side refusal, including `.refused .truncated alert` for an abrupt close.

`AmqpLeanIn.Channel` is an opaque handle over one connected peer behind a
sc_tls client or server record session on a `PinnedConn` owner lane.
`Channel.client (pc : Runtime.PinnedConn) (cfg : Tls.Config) (opts : OpenOptions)`
and `Channel.server (pc : Runtime.PinnedConn) (ctx : Tls.Server.Context)
(opts : OpenOptions)` create a session and complete the handshake on the
connection's owner lane, returning a typed error and no channel on failure.
`OpenOptions` carries the clock used by handshake receive controls, the optional
handshake deadline and stop control, and the ciphertext read size
(`chunkSize`, default 65536). `Channel.read` takes `ReadOptions` (`maxBytes`,
default 65536, plus optional deadline and stop control) and returns
`ReadOutcome` data bytes or `.eof` for the peer's clean `close_notify`.
`Channel.write` writes one whole plaintext buffer; a write never submits a
native read, and a session `wantRead` settles `.writeNeedsRead` and leaves the
handle terminal. `Channel.shutdown` starts this side's `close_notify` and returns
`ShutdownOutcome` (`.queued`, `.wantRead`, or `.refused`); local writes after
shutdown return `.closed` while the read side stays usable. `Channel.close` is
idempotent, frees the session once, and closes the underlying `PinnedConn`; later
read, write, or shutdown calls return `.error .closed`, and it does not send
`close_notify`.

Session calls and queued output drain are serialized by an owner-lane session
gate, and reads are serialized by a read gate so at most one native read is
accepted at a time. The carrier follows a sequential single-direction pump: the
read path owns ciphertext input, while writes never read input. A read or
handshake deadline or stop control settles `.deadline` or `.cancelled` and
leaves the handle terminal without closing the socket or recalling the accepted
native read; per-call deadline and stop controls are not supported on
`Channel.write`. Clean `close_notify` yields `.eof`, and an abrupt transport end
yields the session-typed truncation (`.serverTls (.refused .truncated _)` on the
server and `.tls .truncated` on the client). The carrier makes no AMQP broker
connection or TLS route claim beyond this byte channel.

The echo executable target is `amqp-leanin-echo`; run it from the repository
root with `LD_LIBRARY_PATH` unset:

```sh
env -u LD_LIBRARY_PATH lean/.lake/amqp-leanin/build/bin/amqp-leanin-echo
```

On success it prints `amqp-leanin-echo: round-tripped 256 octets` and exits 0;
a failure goes to stderr with exit status 1. The binary links the LeanIn and
sc_tls native archives statically through Lake and has no `NEEDED` entry for
any project shared library.

## Channel behavior contracts

`tests/channel/channel-contract.md` states the channel behavior contracts
CH1–CH11, driven through the public `AmqpLeanIn.Channel` boundary by the
compiled `Driver.lean` caller and the independent loopback TLS peer `peer.py`
with fixed certificates under `tests/channel/fixtures/`. Build the contract
driver and run one scenario from `packages/amqp-leanin/tests/channel`, since
`peer.py` and the fixtures paths are relative to that directory:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#leanin --command bash -euc '
cd packages/amqp-leanin
LAKE_NO_CACHE=1 lake build
LAKE_NO_CACHE=1 lake build amqp-leanin-channel-contract
cd tests/channel
env -u LD_LIBRARY_PATH ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-channel-contract CH1
'
```

Use another `CH1`–`CH11` identifier for the other scenarios. Exit status 0 means
the scenario's assertion holds, 1 means its own assertion failed, and 2 means a
setup failure that never reached the assertion. The scenarios cover verified
client and server exchanges, untrusted-CA and hostname-mismatch refusals, clean
`close_notify` on both ends, abrupt close truncation on both sides,
deadline/cancel settlement without recall of the accepted native read,
idempotent close and post-close refusal, and drained session output at
handshake, write, and shutdown barriers.

## Client driver

`AmqpLeanIn.Client` is the public boundary of the owner-lane AMQP 1.0 client;
`AmqpLeanIn.Driver` holds the owner-lane connection machine and the vocabulary
types it shares, declared in namespace `AmqpLeanIn.Client` so a caller imports
only `AmqpLeanIn.Client`. One `connect` runs one `Runtime.connectPinned`
episode on the owner lane: one in-flight native TLS read arm over
`AmqpLeanIn.Channel` (never cancelled or replaced by a command, per-link work,
settlement or close), one serialized writer that batches octets in emission
order and flushes at the end of a turn, before parking, and when the batch
reaches `writeBatchBytes`, the pure `Client.Connection`, `Client.Session`,
`Client.Link`, `Client.Transfer`, `Client.Disposition` and `Client.Settlement`
engines with driver-owned link, credit, delivery, ledger and epoch tables, and
an owner-lane drain and close state machine.

The public surface is:

- opaque keyed `Client` and `Delivery`, the latter with read-only accessors
  `message`, `deliveryId`, `deliveryTag` and `epoch`;
- `Message := SpecAMQP.Client.Message`;
- `Options` with `clock : LeanIn.Runtime.Clock` and optional fields `caFile :=
  none`, `timeout := none`, `stop := none`, `receiveMode := .autoSettle`,
  `epoch := 1`, `sasl := none`, and `writeBatchBytes := 16384` (`0` flushes
  every append);
- `ReceiveMode` (`.autoSettle | .deferred`), `SettlementDecision` (`.accept |
  .release | .reject`), and `Error` (`.transport AmqpLeanIn.Error | .closed |
  .authentication mechanism outcome | .config | .protocol condition reasonClass
  message`);
- `Received { message, deliveryId, deliveryTag, epoch }`,
  `AccountingEntry { epoch, deliveryId, deliveryTag, outcome }`,
  `Accounting { settled, outstanding, receivedUnsettled }`, and
  `Observations { epoch, inFlightReads, maxInFlightReads, readStarts,
  readCompletions, turnFlushes, preParkFlushes, thresholdFlushes,
  octetsWritten }`;
- `SaslHandler := AmqpLeanIn.Channel → LeanIn.Runtime.Pinned (Except Error Unit)`;
- operations `connect (e : LeanIn.Runtime.Executor cap) (addr :
  Std.Net.SocketAddress) (host : String) (opts : Options) : LeanIn.Task.EAsync
  Error Client`, `send`, `receive`, `receiveDeferred`, `accept`, `release`,
  `reject`, `drainReceiver`, `accounting`, `drain`, `observations` and `close`.

`connect` must be called from a step on an owner lane of the supplied executor,
and the executor's carrier loop must stay alive until `close` completes; a
wrong-lane call returns a typed transport error
`.transport (.net (.io ...))`. `send` returns the delivery-number its transfer
carries; `receive` returns a `Received` on an auto-settling client and
`receiveDeferred` an opaque `Delivery` on a deferred client; `accept`,
`release` and `reject` apply a `SettlementDecision` to a deferred delivery and
refuse a delivery from another client or epoch as `.protocol` before writing
any octet, while a repeated or sender-settled decision is a no-op.
`drainReceiver` emits the receiver Flow with the AMQP `drain` flag and no new
credit; `drain` stops sends and reports the ledger; `accounting` reports the
ledger without stopping; `observations` reports the ordered read-only counters;
`close` is idempotent and returns the ledger.

The protocol shape is fixed: container id `"amqp-leanin-client"`, one session
on channel 0 with windows `(0, 64, 64)`, sender link `"send"` and receiver link
`"receive"`, one receiver link-credit grant of 8, delivery-id starting at 0
with a big-endian 4-octet delivery-tag, AMQP 1.0 message format 0, unsettled
transfers, and receiver-role dispositions carrying the settlement outcome.
When `Options.sasl` is present, the handler runs inline on the owner lane after
the verified TLS handshake and before the driver starts its read arm or emits
any AMQP protocol header or `open` octet; a handler failure aborts `connect`
with its typed error.

Because the adapter drives the pure engines, the package requires the root
`lean/` package; that package builds its `Client` library from the ten engine
modules and `Client.Profile`, keeps the `Client.Test.*` modules in a separate
default `ClientTest` library, and sets `roots := #[]` on all eight no-root
default libraries so a precompiled consumer can load `Client:shared`.

## Authentication

`AmqpLeanIn.Auth` is the credential and SASL PLAIN layer. `nameVariable` and
`keyVariable` name the environment variables `AMQP_LEANIN_POLICY_NAME` and
`AMQP_LEANIN_POLICY_KEY`. `Credentials` is opaque, with a private constructor
and private fields and a `Repr` that is exactly
`AmqpLeanIn.Auth.Credentials <redacted>`, withholding both values.
`load : (String → Option String) → Except AmqpLeanIn.Client.Error
(Option Credentials)` is the pure environment rule: both variables absent
yields `.ok none` (no authentication and no SASL frame), both present and
non-empty yields `.ok (some creds)`, and every other pair — one absent and the
other present, either present-but-empty, or both empty — yields `.error .config`
before any application byte is written. `plainResponse : Credentials →
ByteArray` builds the RFC 4616 message: empty authorization identity, NUL, the
policy name as UTF-8, NUL, and the key text as UTF-8, undecoded.
`plainHandler : Credentials → AmqpLeanIn.Client.SaslHandler` runs the inline
SASL exchange with those credentials; `handler : AmqpLeanIn.Client.SaslHandler`
reads the two environment variables per owner-lane invocation, applies `load`,
passes through without writing an application byte for absent/absent, reports
`.error .config` without writing an application byte for an invalid pair, and
otherwise runs `plainHandler` with the loaded credentials. The caller route is
`Options.sasl := some AmqpLeanIn.Auth.handler` with
`AmqpLeanIn.Client.connect e addr host opts`.

When `Options.sasl` is supplied, the handler runs inline on the connection owner
lane after the verified TLS handshake and before any AMQP protocol header or
`open` octet; no-auth passthrough writes no SASL frame, while credentials
complete the SASL exchange before the driver continues. A `sasl-challenge`
after the PLAIN initial response is refused as `.authentication "PLAIN"
"challenge"` with no `sasl-response` or second credential tuple. A non-ok
`sasl-outcome` is `.authentication "PLAIN" <name>` with the declared
`sasl-code` name (`auth`, `sys`, `sys-perm`, or `sys-temp`); carrier errors and
a clean end of stream before completion are `.transport` failures; a malformed
frame, a protocol-layer refusal with a condition, or trailing octets after the
successful outcome are `.protocol` failures. No credential, key, or
initial-response byte is rendered, logged, or placed in an error.

## Client behavior contracts

`tests/client/client-contract.md` states the client behavior contracts
AC1–AC20 (including controls AC2b and AC6c), driven through the public
`AmqpLeanIn.Client` boundary by the compiled `ClientDriver.lean` caller and the
independent Python standard-library loopback TLS peer `peer.py` with fixed
certificates read-only from `tests/channel/fixtures/`. Build the contract
driver and run one scenario from `packages/amqp-leanin/tests/client`, since
`peer.py` and the fixture paths are relative to that directory:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#leanin --command bash -euc '
cd packages/amqp-leanin
LAKE_NO_CACHE=1 lake build
LAKE_NO_CACHE=1 lake build amqp-leanin-client-contract
cd tests/client
env -u LD_LIBRARY_PATH ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-client-contract AC1
'
```

Use another `AC1`–`AC20` identifier for the other scenarios. Exit status 0 means
the scenario's assertion holds, 1 means its own assertion failed, and 2 means a
setup failure that never reached the assertion. The scenarios cover a loopback
exchange with settlement and accounting, the single read arm under commands and
receiver drain, concurrent sends and flush points including the batch
threshold, close with an in-flight read and idempotent close, deferred
settlement and epoch identity including cross-episode refusal, inline SASL
before the AMQP open and a failing handler, malformed peer Flow/Begin/disposition
refusals beside valid controls, a retained fatal failure across close, outcome
retention across settlement, session-window exhaustion and reopen, drain of
sends, and connect deadline and stop settlement.

## Authentication behavior contracts

`tests/auth/auth-contract.md` states the authentication behavior contracts
AUTH1–AUTH8, driven through the public `AmqpLeanIn.Auth` boundary and
`AmqpLeanIn.Client.connect` by the compiled `AuthDriver.lean` caller and the
independent Python standard-library loopback TLS peer `peer.py`, reading fixed
fixtures read-only from `tests/channel/fixtures/`. Build the contract driver and
run one scenario from `packages/amqp-leanin/tests/auth`, since `peer.py` and the
fixture paths are relative to that directory:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#leanin --command bash -euc '
cd packages/amqp-leanin
LAKE_NO_CACHE=1 lake build
LAKE_NO_CACHE=1 lake build amqp-leanin-auth-contract
cd tests/auth
env -u LD_LIBRARY_PATH ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-auth-contract AUTH1
'
```

For each other scenario, use the command and environment settings shown in
`tests/auth/auth-contract.md`: AUTH2–AUTH4 and AUTH6 need
`AMQP_LEANIN_POLICY_NAME` and `AMQP_LEANIN_POLICY_KEY` set, while AUTH1 and
AUTH8 run with both unset. Exit status 0
means the scenario's assertion holds, 1 means its own assertion failed, and 2
means a setup failure that never reached the assertion. AUTH5 runs one process
per environment row, with rows `R1`–`R9` set as shown in the contract page and
selected by the `A2_AUTH_ROW` environment variable; AUTH7 also checks a
parent-shell capture of combined
stdout and stderr against the sentinel key. The scenarios cover credential
loading and the PLAIN message as observed at the peer, inline ordering after
verified TLS and before AMQP open, challenge refusal, the four non-ok
`sasl-code` outcome names without reconnection, the nine-row environment matrix
with byte controls, the untrusted-CA zero-application-byte refusal, and
redaction with affirmative controls. Every scenario is recorded in
`auth-contract.md` as new surface at base
`21d48b3b15d42c69e5b58268bf9c50a02aa6df57`, with the base observation and
detector-validity control recorded there.

## Connection supervisor

`AmqpLeanIn.Supervisor` is the long-lived owner-lane root above
`AmqpLeanIn.Client`. The public surface is:

- opaque keyed `Supervisor` and `Delivery` handles, the latter with read-only
  accessors `message`, `deliveryId`, `deliveryTag` and `epoch`;
- `Message := AmqpLeanIn.Client.Message`, `Received :=
  AmqpLeanIn.Client.Received` and `AccountingEntry :=
  AmqpLeanIn.Client.AccountingEntry`;
- `Options` with required `clock : LeanIn.Runtime.HarnessClock` and optional
  fields `caFile := none`, `sasl := none`, `receiveMode := .autoSettle` and
  `writeBatchBytes := 16384`; no connect timeout or stop control is accepted,
  because the supervisor owns close and recovery;
- `Error` (`.client AmqpLeanIn.Client.Error | .linkDetached epoch | .closed |
  .foreignDelivery`);
- `Accounting { epoch, settled, outstanding, receivedUnsettled, linkDetached }`;
- operations `connect (e : LeanIn.Runtime.Executor cap) (addr :
  Std.Net.SocketAddress) (host : String) (opts : Options) : LeanIn.Task.EAsync
  Error Supervisor`, `send`, `receive`, `receiveDeferred`, `accept`, `release`,
  `reject`, `accounting`, `linkDetached` and `close`.

`connect` must be called from an owner-lane step of `e`, runs the first
`Client.connect` episode as epoch 1, and returns the typed error and no
supervisor on an initial failure. The root runs every episode on the owner lane
and observes it through one pending `Client.receiveDeferred` pump. A transport
failure (a client `.transport` error) or a clean episode end (the client
`.closed` error a peer Close surfaces) closes the failed client, merges its
accounting, applies the on-loss policy, and reconnects on a fresh epoch after
bounded exponential backoff of 100 ms doubling to a 1 s cap (100, 200, 400,
800, 1000, 1000 ms), scheduled off the carrier wheel on the injected
`HarnessClock`; the failure count resets after a successful attach.
Authentication, configuration and protocol failures, an initial `connect`
failure, and a failed public `send` while attached are terminal and start no
retry.

The logical link table is fixed and re-attached in retained order on every
epoch: sender `"send"` then receiver `"receive"`, each as a fresh AMQP Attach
with a null unsettled map; the supervisor performs no AMQP resume and keeps
no unsettled-delivery map across epochs. On loss, both links are marked
detached and the lost epoch's unsettled sent (`outstanding`) and received
(`receivedUnsettled`) entries move to `linkDetached` with their origin epoch
and exact delivery tag preserved. `accept`, `release` and `reject` refuse a
delivery from another supervisor as `.foreignDelivery` and a delivery whose
origin epoch was lost as `.linkDetached epoch`, before issuing any client
request or writing any wire octet, even when a new link reuses the same
numeric delivery tag. `linkDetached` reports whether a delivery of this
supervisor belongs to a lost epoch. The cumulative `settled` ledger is
idempotently merged by `(epoch, deliveryId, deliveryTag)` and reported sorted
by `(epoch, deliveryId)` across epochs; `outstanding` and `receivedUnsettled`
describe only the current epoch, and `Accounting.epoch` is the current or last
epoch. `receive` works only on an auto-settling supervisor (accepting each
inbound delivery before handing over the `Received`) and `receiveDeferred` only
on a deferred one; the wrong mode returns a typed `.protocol` illegal-state
error. `send` waits for the next attachment while reconnecting; a send already
accepted on a lost epoch is not replayed. A retained terminal failure resolves
pending operations and later sends, receives and settlements with the
retained `.client` failure and stops further reconnects. `close` cancels any
pending retry timer, closes the current client, resolves pending operations
with `.closed`, returns the cumulative `Accounting` or the retained `.client`
failure, and is idempotent; after close, `accounting`, `linkDetached` and every
other open operation return `.closed`.

## Supervisor behavior contracts

`tests/supervisor/supervisor-contract.md` states the supervisor behavior
contracts SC1–SC13, driven through the public `AmqpLeanIn.Supervisor` boundary
by the compiled `SupervisorDriver.lean` caller (Lake target
`amqp-leanin-supervisor-contract`, root module `SupervisorDriver`) and the
independent Python standard-library loopback TLS peer `peer.py` with fixed
certificates read-only from `tests/channel/fixtures/`. Build the contract
driver and run one scenario from `packages/amqp-leanin/tests/supervisor`, since
`peer.py` and the fixture paths are relative to that directory:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#leanin --command bash -euc '
cd packages/amqp-leanin
LAKE_NO_CACHE=1 lake build
LAKE_NO_CACHE=1 lake build amqp-leanin-supervisor-contract
cd tests/supervisor
env -u LD_LIBRARY_PATH -u AMQP_LEANIN_POLICY_NAME -u AMQP_LEANIN_POLICY_KEY \
  ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-supervisor-contract SC1
'
```

Use another `SC1`–`SC13` identifier for the other scenarios. `SC12` sets both
synthetic policy variables (`AMQP_LEANIN_POLICY_NAME=S2-SYNTHETIC` and
`AMQP_LEANIN_POLICY_KEY=S2-SYNTHETIC`), and `SC13` sets only
`AMQP_LEANIN_POLICY_NAME=S2-SYNTHETIC` with `AMQP_LEANIN_POLICY_KEY` unset, as
shown in `supervisor-contract.md`. Exit status 0 means the scenario's assertion
holds, 1 means its own assertion failed, and 2 means a setup failure that never
reached the assertion. The scenarios cover recovery at exactly 100 ms on the
injected `HarnessClock`, the bounded backoff schedule and its reset after a
successful attach, idle-loss detection without a pending caller operation,
retained-order link re-attachment, settled-ledger survival without replay across
reconnect, link-detached refusal of old deferred deliveries whose numeric tag
is reused, retention of detached outbound entries without automatic resend,
the cumulative sorted ledger and idempotent close, close cancelling a pending
retry, a terminal retained protocol failure, clean-close reconnection, a
terminal authentication refusal on a replacement, and a terminal configuration
refusal at `connect`. Every scenario is recorded in `supervisor-contract.md`
as new surface at base
`f71e235238b2565229eb8468049c71c76c9eced2`, with the base observation and
detector-validity controls recorded there.

Limits of the connection supervisor: there is no AMQP resume or unsettled
delivery map, and an old delivery tag is never settled on a new link. A failed
public `send` while attached is terminal with no recovery, so a queued send
that meets a fresh transport failure also ends recovery terminally. A retained
terminal failure is surfaced by `close` and resolves pending operations with
that `.client` failure. No timeout or stop options are accepted; retry waits
use only the injected `HarnessClock`, and the contract evidence is a finite
failure schedule that reaches and exceeds the 1 s cap (six recovery waits) and
makes no unbounded lifetime or long-term backoff claim. The deferred and
received queues are not cleared on loss: a deferred delivery already queued
before loss can still be returned by a later `receiveDeferred` and reports
`linkDetached` true with settlement refused, and an auto-settled `Received`
queued before loss remains deliverable with its origin epoch; no exactly-once
or deduplication guarantee is claimed beyond the ledger's detached-entry
report. No CBS re-authentication, no live broker or Service Bus smoke, and no
service host are part of these contracts.

Limits of the client driver: the driver never recalls or cancels an accepted
native read; `close` with a parked read returns without awaiting or cancelling
it and skips `Channel.close` (the parked read settles inertly when the
connection is released, the late child outcome is not asserted, and the session
may remain unfreed on an abnormal close). The TLS carrier's sequential pump
reports `writeNeedsRead` as a terminal `.transport .writeNeedsRead` failure.
On failure paths that return no client and after `close` returns a stored
fatal failure, the peer's connection-end observation is taken after the
caller's owner-lane program completes and its executor stops. `observations`
is a read-only diagnostic counter surface paired with peer-boundary assertions
and never replaces them, and no scenario claims elapsed-time or
threshold-timing guarantees.

Authentication is supplied by `AmqpLeanIn.Auth` with its behavior contracts
under `tests/auth/`, and the connection supervisor is `AmqpLeanIn.Supervisor`
with its behavior contracts under `tests/supervisor/`; the service host is
still absent from this package, and a later item owns that surface and its
behavior contract.

Limits of the authentication layer: `SaslHandler` carries only `Channel`, so
the SASL exchange has no injected deadline or stop control and is not bounded
by `Options.timeout`. Complete SASL frame assembly buffers up to the peer's
declared frame length, with no additional product size cap. No pipelined
post-outcome octets are accepted in the same read; trailing octets are refused
as `.protocol` rather than forwarded. Only PLAIN via the RabbitMQ profile is
supported: no mechanism negotiation beyond PLAIN offered or refused, no CBS,
and no re-authentication. The carrier's sequential single-direction pump
applies, so a write that requires peer input surfaces
`.transport .writeNeedsRead`. The key text is carried undecoded as UTF-8, and
no live broker or Service Bus smoke is part of these contracts.

This package, the client driver, the authentication layer and the connection
supervisor are unproved IO code, separate from the root `lake build`, and not
part of the specification or covered by the endpoint conformance proof.
