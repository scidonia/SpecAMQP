# amqp-leanin

The LeanIn adapter for the SpecAMQP client. It is a separate Lake package and
unproved IO code: its runtime, socket layer, and verified TLS channel are not part
of the root package's specification or proof tree. The pure client engine lives
under `lean/Client/`; this package is the runtime boundary beneath it.

## Pins

| component | pin |
|---|---|
| Lean | `leanprover/lean4:v4.35.0` (`lean-toolchain`) |
| LeanIn | `scidonia/leanin` `v0.9.2`, commit `10f532be87525381cd681fff1012ebaab7b8757b` |
| sc_tls | `scidonia/sc-tls-lean` `v0.6.0`, commit `de0adf131e4ee262e2ec9777b2f5fe9084857970` |

The root `flake.lock` records the upstream LeanIn and sc_tls revisions and their
content hashes, and the root flake materialises those sources. The `spec` and
`leanin` shells copy them to the gitignored `lean/.lake/amqp-leanin/packages`;
the package's `lake-manifest.json` records them as path dependencies there, so a
build resolves both locally instead of fetching a Git revision. Build results are
written to `lean/.lake/amqp-leanin/build`.

The `leanin` shell is the pinned `spec` shell plus libuv and OpenSSL development
headers, which the socket shim and the transitive sc_tls C bridge need. The root
`spec` shell keeps its existing compiler environment and the aggregate gate runs
there; the package's default Lean library and its materialised source
dependencies build there without native inputs. Native-link targets are built
explicitly through `leanin`.

## Building

The package is not part of the root `lake build`. From the repository root:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline --no-update-lock-file .#spec --command \
  bash -euc 'cd packages/amqp-leanin && LAKE_NO_CACHE=1 lake build'
```

The first realisation of the flake needs the network; later shell entries and the
package build are offline. Lake 4.35 keeps a compiled configuration cache in the
package's own `.lake/config`, which is not configurable; it is transient build
state and is removed after the package checks.

## API surface

The package imports LeanIn narrowly: `LeanIn.Net.Tcp` for the client half and
`LeanIn.Runtime.Net` for the listener and connection operations. It does not
import the `LeanIn` umbrella or the HTTP library; verified TLS uses `LeanIn.Net.Tls`. The package's
default target is its Lean library; the native-link executable is a separate
target.

## Authentication

Authentication is not a client option. The process environment is the only
credential ingress, and exactly two variables are read:

| variable | meaning |
|---|---|
| `AMQP_LEANIN_POLICY_NAME` | the shared access policy's name |
| `AMQP_LEANIN_POLICY_KEY` | the policy's key, exactly as the issuer supplies it — base64 text for Service Bus — carried as PLAIN's password rather than decoded |

With neither variable set the client keeps its existing no-auth path. With both
set and non-empty it authenticates with SASL PLAIN, whose `sasl-init` carries
the RFC 4616 §2 message: an empty authorization identity, NUL, the policy name,
NUL, and the key text, all UTF-8. Any other pair — one variable set and the
other absent, either value empty, or both empty — fails closed before the client
writes a single application byte, as the payload-free
`AmqpLeanIn.Client.Error.config`. There is no local configuration file and no
caller-supplied credential. A peer that does not offer PLAIN ends the dialogue
as the typed `Error.authentication`, which carries only the mechanism and the
outcome the peer or the SASL layer reported.

The exchange runs on the channel `AmqpLeanIn.Channel.connect` returned, after
that constructor verified the peer's certificate against the configured trust
anchors and the requested host identity, and before the AMQP header exchange; a
peer that does not verify is refused before any SASL byte. The client has no
logger, and credential values are excluded from its errors and from the public
SASL request rendering. Supply the pair through the process environment: no
credential value belongs in a tracked file.

## TLS teardown

LeanIn bounds TLS teardown. If a stream cannot become quiet within that bound,
it reports an I/O close error and may retain the TLS session rather than free it
while work might still be active. The opaque TLS stream owns the client and
exposes no client handle for retry. The F2 Channel separately retains its own
`Tcp.Client` handle for typed teardown fallback: only a structured `.closed`
from that fallback becomes `.net.closed`; otherwise the TLS close failure is
reported. The Channel does not promise resource reclamation on this path.

## Connection supervisor

`AmqpLeanIn.Supervisor` is the owning layer above `AmqpLeanIn.Client`, reached
by importing `AmqpLeanIn.Supervisor`; the package's root module does not
re-export it. It holds one long-lived root on the caller's carrier loop behind
one opaque handle. The operations are `connect`, `send`, `receive`,
`accounting`, and `close`; each is a `Task.EAsync AmqpLeanIn.Client.Error`
computation, run with `Runtime.runOn` against the carrier loop and executor that
also drive the connection's own tasks. There is no public recovery operation
and no second handle: the root replaces a failed connection itself, and the
handle the caller holds is not reissued.

`Options` carries the CA bundle and the per-attempt budget every connection
attempt uses, plus the `LeanIn.Runtime.HarnessClock` that drives the retry
schedule. `connect` completes the first AMQP handshake and then starts the
root, so a refusal there is returned as the client's typed failure and no
supervisor exists.

Recovery is entered only from a read-side transport failure surfaced by
`receive`. A failed `send` is reported to its caller and starts no chain; a
clean peer close remains the terminal `.closed`; an authentication or
configuration refusal ends supervision with that failure instead of being
retried. A reconnect is a fresh `Client.connect`, so the handshake runs again
and both links attach on the replacement connection; the failed client is never
reused. A filled deliveries mailbox does not hide the loss either: the queued
deliveries drain first, and the `receive` that follows reports the original
transport failure rather than a close, so a real read-side loss is not mistaken
for a clean end.

Retry delays run on one `Runtime.Clock` derived from that `HarnessClock`, driven
from outside the carrier loop: its deadlines are registered with
`HarnessClock.scheduleId`, retired with `HarnessClock.cancelTimer`, and never
installed on the carrier's own timer wheel. The delay after the first read-side
failure is 100 ms; a reconnect that fails transiently doubles it up to a 1 s cap
(`min(100 ms × 2^(n−1), 1 s)` for the nth consecutive failure), and a successful
connection resets it. There is no total recovery deadline — an explicit `close`
is what ends a chain whose peer stays unavailable. `Client.Options.clock` is
left unset on every attempt, so the carrier loop keeps its live time base for
the client's connect, sender-credit wait, read and write deadlines, and the TLS
teardown of a failure-triggered close. This is a retry-timer bound, not a
connection bound: no AMQP idle-timeout or heartbeat field or frame is added.

`accounting` reports every peer-settled delivery the supervisor has observed
across its connections, ascending by delivery-number, together with the current
connection's outstanding deliveries. A replacement connection's delivery-numbers
restart, so two settled entries may share a number and keep the order they were
accumulated in. A delivery settled before a reconnect stays reported after it
and is not sent again; no exactly-once claim is made for a delivery the peer had
not settled. When the live client can no longer answer, because its connection
failed or closed, the accumulated settled ledger is reported with nothing
outstanding.

`close` marks supervision terminal, retires a pending retry, makes an attempt in
flight stop at its next phase boundary, closes the current client through the
client's own close path, and reports the ledger. A teardown failure is reported
to the caller rather than discarded into a ledger.

The route's evidence is the loopback contract suite in
`packages/amqp-leanin/tests/supervisor/`: `supervisor-contract.md` states the
scenarios, `driver.lean` is the Lean caller, and `peer.py` is a Python TLS/AMQP
listener that binds only loopback, reports the frames it parsed, and asserts
nothing. Each scenario drives the public boundary with an injected clock and
compares the peer's parsed frames with the caller's own values; no scenario
asserts elapsed host time. One scenario runs at a time, selected by `S2_CASE` —
`S2C1`, `S2C1a`, `S2C1b`, `S2C1c`, `S2C2a` through `S2C2e`, `S2C3`, `S2C4` — on
the invocation in that contract's "Running one scenario" section, which builds
the package and its native dependency libraries in the `leanin` shell. Exit
status 0 is the scenario holding, 1 its own assertion failing, and 2 a setup
failure that never reached the assertion.

