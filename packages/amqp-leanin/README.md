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
build the library, the echo executable, and the channel contract driver from
the repository root with:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline --no-update-lock-file .#leanin --command \
  bash -euc 'cd packages/amqp-leanin && LAKE_NO_CACHE=1 lake build && LAKE_NO_CACHE=1 lake build amqp-leanin-echo && LAKE_NO_CACHE=1 lake build amqp-leanin-channel-contract'
```

The first realisation of the flake needs the network; later shell entries and
the package build are offline. `amqp-leanin-echo` and
`amqp-leanin-channel-contract` are non-default targets, so `lake build` alone
builds only the library. Lake 4.35 keeps a compiled configuration cache in the
package's own `.lake/config`, which is not configurable; it is transient build
state.

## API surface

The package has three modules: the root `AmqpLeanIn` module holding the loopback
echo smoke, `AmqpLeanIn.Error` holding the typed failure vocabulary, and
`AmqpLeanIn.Channel` holding the verified TLS byte carrier.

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

This package is separate from the root `lake build`. The client driver,
authentication, and supervisor modules are not present in this package
revision; they are rebuilt on the owner-lane carrier by the later items that
own those surfaces and their behaviour contracts.
