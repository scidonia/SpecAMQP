# amqp-leanin

The LeanIn adapter for the SpecAMQP client. It is a separate Lake package and
unproved IO code: its LeanIn runtime and socket layer are not part of the
root package's specification or proof tree. The pure client engine lives
under `lean/Client/`; this package is the runtime boundary beneath it.

## Pins

| component | pin |
|---|---|
| Lean | `leanprover/lean4:v4.35.0` (`lean-toolchain`) |
| LeanIn | `scidonia/leanin` `v0.36.0`, commit `02b5feb520ee03e2a33eef7cb38591c84be6e70a` |
| sc_tls | `scidonia/sc-tls-lean` `v0.9.0`, commit `d6496a88f9a08288b9fb418a40144095175deb86` |

The package's `lakefile.lean` declares every direct dependency as a pinned Git
requirement with a full 40-hex commit revision and no relative path into
`lean/.lake`:

- `leanin` — LeanIn v0.36.0 from `https://github.com/scidonia/leanin` at
  `02b5feb520ee03e2a33eef7cb38591c84be6e70a`;
- `tls` — sc_tls v0.9.0 from `https://github.com/scidonia/sc-tls-lean` at
  `d6496a88f9a08288b9fb418a40144095175deb86` (LeanIn v0.36.0 declares no
  `sc_tls` requirement, so `tls` is a direct requirement of this package);
- `specamqp` — this repository's root `lean/` package from
  `https://github.com/scidonia/specamqp` at
  `314c92c662ae417261168dbf04cfe7fb7efc0932`, with `subDir lean`;
- `mathlib` — from `https://github.com/leanprover-community/mathlib4` at
  `56a005855ea17e0b0958f73ec801ae140b0a1679`, required last so its manifest
  entry wins over an external project's transitive requirements.

The committed `packages/amqp-leanin/lake-manifest.json` records 12 Git entries
with exact full-SHA revisions — those four direct requirements plus mathlib's
eight inherited dependencies `plausible`, `LeanSearchClient`, `importGraph`,
`proofwidgets`, `aesop`, `Qq`, `batteries` and `Cli` — and
`packagesDir: .lake/packages`. It contains no relative path into `lean/.lake`
or `../../lean` and no `«leanin-core»` entry.

`«leanin-core»` is pinned through LeanIn v0.36.0 itself, not as a direct Git
requirement: it is LeanIn's sibling path package, the `leanin/leanin-core/`
directory inside the pinned LeanIn v0.36.0 checkout. LeanIn declares it by its
own relative path requirement (`require «leanin-core» from "leanin-core"`) and
its committed manifest carries that path entry (`dir: "leanin-core"`). A direct
`leanin-core` Git requirement is omitted because LeanIn v0.36.0 hardcodes its
sibling core build directory as `__dir__/leanin-core/.lake/build`
(`lakefile.lean:34,50,54`), so a separate top-level Git package would
materialise `leanin-core` outside the LeanIn checkout and break the
`LeanIn:shared` link. A committed `«leanin-core»` path entry in this package's
manifest is also omitted: external Lake rebases a dependency's manifest path
entry by that dependency's package directory when it inherits the entry, so it
would resolve outside the materialised LeanIn checkout. External consumers
therefore receive `dir: ".lake/packages/leanin/leanin-core"` from LeanIn's own
manifest, rebased once into the leanin checkout.

The pinned shell materialises the offline closure from the 12 repaired Git
dependency repositories: `flake.nix` pins each upstream source as a `fetchgit`
fixed-output derivation by content hash, and the flake's `leanin` and `sc_tls`
inputs (with their upstream revisions in `flake.lock`) record the same pins, so
no network is needed after realisation. The shell stages a writable copy of the
12 repositories under the gitignored `packages/amqp-leanin/.lake/packages`
(named by `SPECAMQP_LEANIN_PACKAGES`) with a marker keyed on the closure store
path, and installs the closure-derived
`packages/amqp-leanin/.lake/package-overrides.json` path override so an
in-repository offline `lake build` resolves `«leanin-core»` from
`.lake/packages/leanin/leanin-core` without `lake update`. External consumers
receive the same path entry from LeanIn's own committed manifest; this
package's own manifest omits it.

Build results are written to `packages/amqp-leanin/.lake/build`. The pinned
shell keeps the compatibility symlink `lean/.lake/amqp-leanin/build` ->
`../../../packages/amqp-leanin/.lake/build`, so the binary path examples in the
contract documents below, which name `lean/.lake/amqp-leanin/build/bin/...`,
resolve to the same binaries.

The `leanin` shell is the pinned `spec` shell plus libuv and OpenSSL
development and runtime inputs, which the LeanIn runtime and the sc_tls C
bridge compile and link against. The root `spec` shell stays compiler-only:
it runs the root specification build and contracts and supplies no native
inputs to this package.

## Building

The package is not part of the root `lake build`. Its default library sets
`precompileModules := true`, so it needs the `leanin` shell's native inputs;
build the library, the echo executable, and the ten loopback contract drivers
(channel, client, authentication, supervisor, service, addressing, message,
disposition, sender and publish — eleven executables with `amqp-leanin-echo`)
from the repository root with:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline --no-update-lock-file .#leanin --command \
  bash -euc 'cd packages/amqp-leanin && LAKE_NO_CACHE=1 lake build && LAKE_NO_CACHE=1 lake build amqp-leanin-echo && LAKE_NO_CACHE=1 lake build amqp-leanin-channel-contract && LAKE_NO_CACHE=1 lake build amqp-leanin-client-contract && LAKE_NO_CACHE=1 lake build amqp-leanin-auth-contract && LAKE_NO_CACHE=1 lake build amqp-leanin-supervisor-contract && LAKE_NO_CACHE=1 lake build amqp-leanin-service-contract && LAKE_NO_CACHE=1 lake build amqp-leanin-addressing-contract && LAKE_NO_CACHE=1 lake build amqp-leanin-message-contract && LAKE_NO_CACHE=1 lake build amqp-leanin-disposition-contract && LAKE_NO_CACHE=1 lake build amqp-leanin-sender-contract && LAKE_NO_CACHE=1 lake build amqp-leanin-publish-contract'
```

The first realisation of the flake needs the network; later shell entries and
the package build are offline. `amqp-leanin-echo`,
`amqp-leanin-channel-contract`, `amqp-leanin-client-contract`,
`amqp-leanin-auth-contract`, `amqp-leanin-supervisor-contract`,
`amqp-leanin-service-contract`, `amqp-leanin-addressing-contract`,
`amqp-leanin-message-contract`, `amqp-leanin-disposition-contract`,
`amqp-leanin-sender-contract` and `amqp-leanin-publish-contract` are non-default
targets, so `lake build` alone builds only the library. The aggregate gate
`scripts/gate.sh` runs this package block offline in the `leanin` shell: it
builds the default library, `amqp-leanin-echo` and all ten loopback contract
drivers, then checks that each
target binary exists under `packages/amqp-leanin/.lake/build/bin` and that the
compiled library artifact `AmqpLeanIn.olean` was produced.
`scripts/gate.sh --external-only` (also run in the `leanin` shell) runs the
external route contract described in the release notes section below: an
independent Lake project outside the repository requires the package by its
https URL,
`packages/amqp-leanin` subdirectory and `amqp-leanin-v0.1.0` tag in both a fresh
`lake update` + build mode and a clean consumer-manifest `lake build`-only
mode, and runs the sender loopback contract SE1–SE3. The Service Bus smoke
driver `amqp-leanin-servicebus-smoke` is not built by the gate; it remains a
separate target built in the `leanin` shell, with a script described under
[Service Bus live smoke](#service-bus-live-smoke):

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#leanin --command \
  bash -euc 'cd packages/amqp-leanin && LAKE_NO_CACHE=1 lake build && LAKE_NO_CACHE=1 lake build amqp-leanin-servicebus-smoke'
```

The live-broker smoke driver `amqp-leanin-rabbitmq-smoke` is a further
non-default target built in the `rabbitmq-smoke` shell described under
[RabbitMQ live smoke](#rabbitmq-live-smoke). Lake 4.35 keeps a compiled
configuration cache in the package's own `.lake/config`, which is not
configurable; it is transient build state.

## API surface

The package has ten modules: the root `AmqpLeanIn` module holding the loopback
echo smoke, `AmqpLeanIn.Error` holding the typed failure vocabulary,
`AmqpLeanIn.Channel` holding the verified TLS byte carrier,
`AmqpLeanIn.Driver` holding the owner-lane connection machine and the shared
vocabulary types in namespace `AmqpLeanIn.Client`, `AmqpLeanIn.Client`
holding the public opaque boundary that re-exports those types and operations,
`AmqpLeanIn.Auth` holding the SASL PLAIN credential layer and connection-string
parser, `AmqpLeanIn.Publish` holding the publish message builder,
`AmqpLeanIn.Supervisor` holding the long-lived owner-lane connection supervisor
that reconnects client episodes and re-attaches its links,
`AmqpLeanIn.Service` holding the service configuration vocabulary
(`Disposition`, `Handler`, `Source` and `Options`), and
`AmqpLeanIn.Host` holding the multi-source service host that serves each
configured source on its own owner-lane supervisor with bounded handler
admission on worker carriers.

`AmqpLeanIn.lean` is the package's root module and the echo smoke. It drives
LeanIn v0.36.0's owner-lane transport: a dedicated listener thread serves one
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
- `Message := SpecAMQP.Client.Message`, the freeform message model below;
- `Options` with `clock : LeanIn.Runtime.Clock` and optional fields `caFile :=
  none`, `timeout := none`, `stop := none`, `receiveMode := .autoSettle`,
  `epoch := 1`, `sasl := none`, `writeBatchBytes := 16384` (`0` flushes
  every append), `receiverCreditWindow := none`, `closeNotify := false`,
  the addressing fields `openHostname := none`, `senderSource := none`,
  `senderTarget := none`, `receiverSource := none`, `receiverTarget := none`,
  and the sender-only option `senderOnly := false` (true attaches only the
  sender link `"send"`, grants no receiver credit, and detaches only the sender
  link on close);
- `ReceiveMode` (`.autoSettle | .deferred`), `SettlementDecision` (`.accept |
  .release | .reject | .rejectWithError condition description`), `SendOutcome`
  (`.sent | .failed (condition? : Option String) (description? : Option String) |
  .unknown`), and `Error` (`.transport AmqpLeanIn.Error | .closed |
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
  Error Client`, `send`, `sendOutcome`, `receive`, `receiveDeferred`, `accept`,
  `release`, `reject`, `rejectWithError`, `drainReceiver`, `accounting`,
  `drain`, `observations` and `close`.

`Message` is the freeform message model: `sections : List Value` holds each
section as the complete described `Spec.Codec.Value` in wire order, preserving
unknown described types and section duplicates, and `encodeMessage` /
`decodeMessage` round-trip by value (`BEq`/`Spec.Codec.sameValue`) without
rewriting, reordering, defaulting or normalizing any section.

The pure message module also exposes raw, descriptor-resolving accessors in
namespace `SpecAMQP.Client`, available through the package's import of
`Client.Message`. Every accessor returns the decoded `Spec.Codec.Value` exactly
as the codec read it, with no constructor coercion and no declared default, so
present and absent are distinct:

- `AnnotationSection` (`.delivery | .message`) and `AnnotationKey`
  (`.symbol text | .ulong code`) name the two annotation sections and the two
  AMQP annotation key forms;
- `sectionByDescriptor? message typeName` returns the complete section whose
  descriptor matches the declared type name through the generated descriptor
  table — either its generated ulong descriptor code or its declared symbolic
  descriptor name — first in wire order, without merging duplicate sections;
  an unknown type name or absent section yields `none`;
- `sectionField? message typeName fieldName` returns the raw value of a declared
  field of a list-bodied section resolved by the generated `(owner, fieldName)`
  table; an absent section, unknown field name, non-list body, list shorter
  than the field's 1-based index, or explicit `.null` entry yields `none`;
- `headerDeliveryCount?` and `headerFirstAcquirer?` are raw header fields over
  `sectionField? "header" ...`; `some` only when the field is present and
  non-null (including `.uint 0` and `.boolean false`), `none` when absent or
  explicit `.null`, with no declared default applied;
- `propertiesField? message fieldName` is a raw declared standard properties
  field: symbol `content-type` and `content-encoding` stay `.symbol`, and
  non-string `message-id` / `correlation-id` keep their decoded constructors;
- `applicationProperty? message key` looks up a string-keyed
  `application-properties` entry; only a `.string` key matches, an absent
  section, map body or key yields `none`, and a present key whose value is
  `.null` yields `some .null`;
- `annotation? message sectionKind key` looks up `delivery-annotations`
  (`.delivery`) or `message-annotations` (`.message`) for a `.symbol text` or
  `.ulong code` key, matching the exact key constructor only (no
  string/symbol, uint/ulong or reserved-range coercion); an absent section, map
  body or key yields `none`, and a present key whose value is `.null` yields
  `some .null`.

There is no `redelivered` header field or accessor — the AMQP 1.0 header
declares `durable`, `priority`, `ttl`, `first-acquirer` and `delivery-count`
only — and no attempt-count convention such as `delivery-count + 1` is applied;
broker or provider policy stays outside the message model.

`connect` must be called from a step on an owner lane of the supplied executor,
and the executor's carrier loop must stay alive until `close` completes; a
wrong-lane call returns a typed transport error
`.transport (.net (.io ...))`. `send` returns the delivery-number its transfer
carries; `receive` returns a `Received` on an auto-settling client and
`receiveDeferred` an opaque `Delivery` on a deferred client; `accept`,
`release`, `reject` and `rejectWithError` apply a `SettlementDecision` to a
deferred delivery and refuse a delivery from another client or epoch as
`.protocol` before writing any octet, while a repeated or sender-settled
decision is a no-op. `rejectWithError` emits a rejected disposition whose
`error` composite carries the supplied condition symbol and description string
verbatim, with no condition-vocabulary validation; `reject` keeps the rejected
state with an empty field list and identical bytes.

`sendOutcome` sends one message on the sender link and resolves its classified
`SendOutcome`: `.sent` on an accepted disposition of the unsettled transfer;
`.failed condition? description?` on a rejected disposition or a sender-link
detach carrying an error, with each field `some` only when the wire carried
that field and absent otherwise (a described disposition state that is neither
`accepted` nor `rejected` also classifies `.failed none none`); and `.unknown`
when the connection or link is lost, the peer or local side closes, a sender
link detaches without an error, or a settled transfer receives no disposition
before settlement resolves it. A pre-transfer refusal that writes no transfer
returns a typed `Error`; every waiting outcome resolves on disposition, detach,
loss, close or terminal failure. `send` remains the delivery-number operation.
No sender settle-mode option exists, so the driver writes unsettled transfers;
a settled transfer gets no broker disposition, and the outcome model classifies
a settled transfer with no disposition as `unknown` without offering a
selectable settled path.

`drainReceiver` emits the receiver Flow with the AMQP `drain` flag and no new
credit on a default two-link connection, and is an idempotent no-op writing no
Flow on a sender-only connection; `drain` stops sends and reports the ledger;
`accounting` reports the ledger without stopping; `observations` reports the
ordered read-only counters; `close` is idempotent and returns the ledger.

For a default two-link connection, `Options.receiverCreditWindow` selects the
receiver link-credit behavior and defaults to `none`, which keeps the fixed
grant of 8 once with no replenishment and a bound of 8 started deliveries.
`some w` grants `w` at the peer sender attach, refuses a configured `w = 0` at
`connect` as the typed protocol illegal-state limit error, bounds unsettled
inbound deliveries at `w` and refuses a transfer beyond the window before
settlement, and emits one replenishing receiver Flow at each settlement
(sender-settled, auto-settled and deferred settlements each count once) with
the delivery-count and remaining credit, until the receiver drains; a repeated
or no-op settlement of an
already-settled delivery writes no Flow. `Options.closeNotify` defaults to
`false`, which keeps the AMQP Close byte path with no TLS shutdown; `true`
starts a clean TLS `close_notify` after the AMQP Close is flushed and leaves
the channel and connection close to episode teardown. Both defaults preserve
the existing client behavior contracts.

The protocol shape is fixed: container id `"amqp-leanin-client"`, one session
on channel 0 with windows `(0, 64, 64)`, sender link `"send"`, and with the
default `Options.senderOnly := false` receiver link `"receive"` with a receiver
link-credit grant of 8 once when `receiverCreditWindow` is `none` or the
configured window `some w` replenished at settlement, delivery-id starting at
0 with a big-endian 4-octet delivery-tag, AMQP 1.0 message format 0, unsettled
transfers, and receiver-role dispositions carrying the settlement outcome.

With `Options.senderOnly := true` the connection attaches only the sender link
`"send"`, emits no receiver link attach and no receiver credit grant,
replenishment or drain Flow, and requires the sender link handle and
peer-granted sender credit with the receiver link handle absent for readiness.
An inbound peer sender attach for `"receive"` and an inbound transfer are both
refused as typed `.protocol` errors. Close detaches only the sender link, and
a configured `receiverCreditWindow := some 0` is still refused at `connect`.
`receive` and `receiveDeferred` keep their existing mode checks and pending
waits, staying pending on a healthy connection and resolving with the existing
connection failure or close; `send` and `sendOutcome` are unchanged.

When `Options.sasl` is present, the handler runs inline on the owner lane after
the verified TLS handshake and before the driver starts its read arm or emits
any AMQP protocol header or `open` octet; a handler failure aborts `connect`
with its typed error.

Because the adapter drives the pure engines, the package requires the root
`lean/` package; that package builds its `Client` library from the ten engine
modules and `Client.Profile`, keeps the `Client.Test.*` modules in a separate
default `ClientTest` library, and sets `roots := #[]` on all eight no-root
default libraries so a precompiled consumer can load `Client:shared`.

## Addressing

The pure client and the adapter expose the AMQP addressing mechanism without
broker policy: configured strings are emitted verbatim, and no provider
validation, rewriting or default is applied.

`SpecAMQP.Client.Connection.Request.open` takes an optional `hostname :
Option String := none`, emitted at AMQP `open` field 2 when configured and
omitted otherwise, so the default `open` bytes are unchanged.
`SpecAMQP.Client.Link.Request.attach` takes optional `source` and `target :
Option String := none`, emitted as described `source` and `target` terminus
composites (the generated descriptor with the address at terminus field 1) at
attach fields 6 and 7. With both addresses unset, a sender attach keeps its
ten-field list with null optional fields and `initial-delivery-count` at field
10, and a receiver attach stops after the role; a configured receiver writes
explicit null `snd-settle-mode` and `rcv-settle-mode` placeholders (the declared
settle-mode default stays `first`) and stops at the last configured terminus
field, never emitting fields 8, 9 or 10.

The same five options are `Option String := none` fields on
`AmqpLeanIn.Client.Options` (`AmqpLeanIn.Driver`), on
`AmqpLeanIn.Supervisor.Options` (passed unchanged to every connection epoch and
reattachment), and on `AmqpLeanIn.Service.Source` (passed per source by
`AmqpLeanIn.Host`):

- `openHostname` — the AMQP `open` hostname field, distinct from the network
  `host` argument and emitted raw;
- `senderSource` and `senderTarget` — the `"send"` link's source and target
  terminus addresses;
- `receiverSource` and `receiverTarget` — the `"receive"` link's source and
  target terminus addresses.

With all five at `none` and the default `senderOnly := false`, the emitted
`open` and `attach` bytes are unchanged, the link names and order stay `"send"`
then `"receive"`, and receiver settlement behavior is unchanged. The values are
opaque wire strings supplied already rendered by the deployment or caller:
Service Bus entity node names come from `BrokerProfile.renderAddress` with
`Profile.ServiceBus.serviceBus` (its open hostname is the caller-supplied
non-empty host string), RabbitMQ `/queues/...` and `/exchanges/...` paths come
from `BrokerProfile.renderAddress` with `Profile.RabbitMQ.Profile`, and the
RabbitMQ `vhost:<name>` value is
supplied raw in `openHostname`.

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

`plainHandlerWith` and `handlerWith` take a `BrokerProfile` profile value
(`plainHandlerWith {Profile} [BrokerProfile Profile] (profile : Profile)
(creds : Credentials)` and `handlerWith {Profile} [BrokerProfile Profile]
(profile : Profile)`) and run the same inline exchange through that profile's
`selectAuthentication` mechanism selection. `plainHandler` and `handler` remain
the RabbitMQ defaults, delegating with the RabbitMQ profile. The Service Bus
profile selects exact `PLAIN` when it is offered and `none` otherwise, so the
Service Bus caller route is `Options.sasl := some (AmqpLeanIn.Auth.handlerWith
SpecAMQP.Client.Profile.ServiceBus.serviceBus)`. `AmqpLeanIn.Auth` has no
broker-name branch: the supplied profile value alone chooses the mechanism.

`parseConnectionString : String → Except ConnectionStringError Credentials` is
the pure connection-string rule for a Service Bus SAS policy of the form
`Endpoint=sb://<namespace>.servicebus.windows.net/;SharedAccessKeyName=<name>;SharedAccessKey=<key>`
(with an optional single trailing `/` on the endpoint). Segments are split on
`;` and empty segments are ignored; each non-empty segment splits at its first
`=`, so further `=` in a value are kept verbatim. The recognized field names are
case-sensitive: `Endpoint`, `SharedAccessKeyName`, `SharedAccessKey` and an
optional `EntityPath`, whose value is accepted and ignored. A segment without
`=`, an unknown field, or a second occurrence of any recognized field
(including `EntityPath`) is refused. After scanning, the endpoint must be
`sb://<namespace>.servicebus.windows.net` with an optional single trailing `/`,
an exact lowercase `sb://` prefix and `.servicebus.windows.net` suffix, and a
non-empty namespace of ASCII letters, digits and `-`; the key name and key must
both be present and non-empty. `ConnectionStringError` is a public payload-free
inductive (`malformedSegment`, `duplicateField`, `unsupportedField`,
`missingEndpoint`, `invalidEndpoint`, `missingSharedAccessKeyName`,
`emptySharedAccessKeyName`, `missingSharedAccessKey`, `emptySharedAccessKey`)
with `Repr`, `BEq`, `DecidableEq` and a `ToString` that returns only the
constructor label, so no key or connection-string text appears in an error
value, error rendering or thrown text. On success it returns the opaque
`Credentials`; the endpoint is validated but not returned, so the caller still
supplies `openHostname` and `senderTarget`. For a publish-only Service Bus
connection the caller route is `Options.senderOnly := true` with
`Options.sasl := some (AmqpLeanIn.Auth.plainHandlerWith
SpecAMQP.Client.Profile.ServiceBus.serviceBus creds)`, where `creds` comes from
`parseConnectionString`.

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

## Message behavior contracts

The raw accessors and the freeform message model have pure checks in
`lean/Client/Test/Message.lean` and loopback behavior contracts MS1–MS4 in
`tests/message/message-contract.md`. The pure checks run from `lean/` with:

```sh
cd lean && lake env lean --run Client/Test/Message.lean
```

They report one `ok`/`FAIL` line per check and a summary of the form
`message model: <n> check(s) passed` or `message model: <n> of <m> check(s)
failed`, exiting 0 when every check passes, 1 on a failing check, and 2 on a
setup failure.

`tests/message/message-contract.md` states the message behavior contracts
MS1–MS4, driven through the public `AmqpLeanIn.Client` and
`AmqpLeanIn.Supervisor` message surfaces and the `SpecAMQP.Client.Message` raw
accessors by the compiled `MessageDriver.lean` caller (Lake target
`amqp-leanin-message-contract`, root module `MessageDriver`) and the independent
Python standard-library loopback TLS peer `peer.py` with fixed certificates
read-only from `tests/channel/fixtures/`. Build the contract driver and run one
scenario from `packages/amqp-leanin/tests/message`, since `peer.py` and the
fixture paths are relative to that directory:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#leanin --command bash -euc '
cd packages/amqp-leanin
LAKE_NO_CACHE=1 lake build
LAKE_NO_CACHE=1 lake build amqp-leanin-message-contract
cd tests/message
env -u LD_LIBRARY_PATH ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-message-contract MS1
'
```

Use another `MS1`–`MS4` identifier for the other scenarios. Exit status 0 means
the scenario's assertion holds (`<ID>: pass`), 1 means its own assertion failed,
and 2 means a setup failure that never reached the assertion. The scenarios
cover the fixed message with standard properties (symbol `content-type` and
`content-encoding`), typed application-properties, symbol- and ulong-keyed
annotation maps, an unknown described section and one Data body surviving send
and receive with every accessor bound to its raw value (MS1); peer-supplied
header `delivery-count` and `first-acquirer` raw values across deferred release
and redelivery (MS2); present zero/false fields, explicit null and omitted list
fields, absent keys, null-valued map entries, wrong key constructors and a
Data-only message distinguished at the client boundary (MS3); and sections and
raw header values surviving supervisor reattachment across two epochs under the
injected `HarnessClock` (MS4). No assertion reads elapsed host time, and no
scenario involves a `redelivered` field.

## Authentication behavior contracts

`tests/auth/auth-contract.md` states the authentication behavior contracts
AUTH1–AUTH9, driven through the public `AmqpLeanIn.Auth` boundary and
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
`tests/auth/auth-contract.md`: AUTH2–AUTH4, AUTH6 and AUTH9 need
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
with byte controls, the untrusted-CA zero-application-byte refusal, redaction
with affirmative controls, and (AUTH9) the Service Bus profile handler running
PLAIN over the peer's offered `MSSBCBS`, `PLAIN`, `ANONYMOUS`, `EXTERNAL`
mechanism list. AUTH1–AUTH8 are recorded in `auth-contract.md` as new surface
at base `21d48b3b15d42c69e5b58268bf9c50a02aa6df57`, and AUTH9 as new surface at
base `4cd4146548846aa8643082b6a2ff44cf002f28a9`, each with the base observation
and detector-validity control recorded there.

## Connection supervisor

`AmqpLeanIn.Supervisor` is the long-lived owner-lane root above
`AmqpLeanIn.Client`. The public surface is:

- opaque keyed `Supervisor` and `Delivery` handles, the latter with read-only
  accessors `message`, `deliveryId`, `deliveryTag` and `epoch`;
- `Message := AmqpLeanIn.Client.Message`, `Received :=
  AmqpLeanIn.Client.Received`, `SendOutcome := AmqpLeanIn.Client.SendOutcome`
  and `AccountingEntry := AmqpLeanIn.Client.AccountingEntry`;
- `Options` with required `clock : LeanIn.Runtime.HarnessClock` and optional
  fields `caFile := none`, `sasl := none`, `receiveMode := .autoSettle`,
  `writeBatchBytes := 16384`, `receiverCreditWindow := none`,
  `closeNotify := false`, `openHostname := none`, `senderSource := none`,
  `senderTarget := none`, `receiverSource := none`, `receiverTarget := none`
  and `senderOnly := false`; the receiver credit window, close-notify,
  addressing and sender-only options are passed through to every connection
  epoch and reattachment, and no connect timeout or stop control is accepted,
  because the supervisor owns close and recovery;
- `Error` (`.client AmqpLeanIn.Client.Error | .linkDetached epoch | .closed |
  .foreignDelivery`);
- `Accounting { epoch, settled, outstanding, receivedUnsettled, linkDetached }`;
- operations `connect (e : LeanIn.Runtime.Executor cap) (addr :
  Std.Net.SocketAddress) (host : String) (opts : Options) : LeanIn.Task.EAsync
  Error Supervisor`, `send`, `sendOutcome`, `receive`, `receiveDeferred`,
  `accept`, `release`, `reject`, `rejectWithError`, `accounting`, `linkDetached`,
  `drainReceiver` and `close`.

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
epoch: sender `"send"` then receiver `"receive"` with the default
`Options.senderOnly := false`, each as a fresh AMQP Attach with a null
unsettled map; with `Options.senderOnly := true` the retained table holds only
the sender link `"send"`, every epoch passes `senderOnly := true` to its client
so no receiver link attaches, no receiver credit Flow is emitted and close
detaches only the sender link, and the internal `Client.receiveDeferred` pump
stays in place for transport-loss detection. The supervisor performs no AMQP
resume and keeps no unsettled-delivery map across epochs. On loss, every
retained link is marked detached and the lost epoch's unsettled sent
(`outstanding`) and received (`receivedUnsettled`) entries move to
`linkDetached` with their origin epoch and exact delivery tag preserved.
`accept`, `release`, `reject` and `rejectWithError` refuse a delivery from
another supervisor as `.foreignDelivery` and a delivery whose origin epoch was
lost as `.linkDetached epoch`, before issuing any client request or writing any
wire octet, even when a new link reuses the same numeric delivery tag.
`linkDetached` reports whether a delivery of this supervisor belongs to a lost
epoch. The cumulative `settled` ledger is
idempotently merged by `(epoch, deliveryId, deliveryTag)` and reported sorted
by `(epoch, deliveryId)` across epochs; `outstanding` and `receivedUnsettled`
describe only the current epoch, and `Accounting.epoch` is the current or last
epoch. `receive` works only on an auto-settling supervisor (accepting each
inbound delivery before handing over the `Received`) and `receiveDeferred` only
on a deferred one; the wrong mode returns a typed `.protocol` illegal-state
error. On a sender-only supervisor no receiver link exists, so a
correctly-modelled `receive` or `receiveDeferred` queues a pending waiter that
stays pending across reconnects and resolves only with the existing terminal
failure or close. `send` and `sendOutcome` are unchanged and
resolve on a replacement epoch without receiver attach or credit; `send` waits
for the next attachment while reconnecting; a send already
accepted on a lost epoch is not replayed. `sendOutcome` follows the same send
path and resolves its classified `SendOutcome`: a message still queued unsent
waits for the next attachment and is sent on the new epoch, a transfer already
written on a lost epoch resolves `.unknown` and is never replayed, a retained
terminal failure resolves pending and later `sendOutcome` sends with the
retained `.client` failure, and `close` resolves pending `sendOutcome` sends
with `.closed`. A retained terminal failure resolves pending operations and
later sends, receives and settlements with the retained `.client` failure and
stops further reconnects. `drainReceiver` is
idempotent: a repeated call while already draining writes no second drain
Flow. When the connection is lost or reattaching it retains the drain intent
and issues the client `drainReceiver` immediately after the replacement
attaches and before pumping replacement deliveries, so the replacement
session's initial Flow is followed by one drain Flow with `drain=true` and no
new credit, and later settlements emit no replenishing Flow; on a sender-only
supervisor the delegated `drainReceiver` is an idempotent no-op writing no Flow
and the retained intent remains harmless. `close` cancels
any pending retry timer, closes the current client, resolves pending operations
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
delivery map, and an old delivery tag is never settled on a new link. A
transfer already written on a lost epoch resolves `sendOutcome` as `.unknown`
and is not replayed; an outcome for a message never written waits for the next
attachment. A failed public `send` while attached is terminal with no recovery,
so a queued send that meets a fresh transport failure also ends recovery
terminally. A retained terminal failure is surfaced by `close` and resolves
pending operations with that `.client` failure. No timeout or stop options are accepted; retry waits
use only the injected `HarnessClock`, and the contract evidence is a finite
failure schedule that reaches and exceeds the 1 s cap (six recovery waits) and
makes no unbounded lifetime or long-term backoff claim. The deferred and
received queues are not cleared on loss: a deferred delivery already queued
before loss can still be returned by a later `receiveDeferred` and reports
`linkDetached` true with settlement refused, and an auto-settled `Received`
queued before loss remains deliverable with its origin epoch; no exactly-once
or deduplication guarantee is claimed beyond the ledger's detached-entry
report. No CBS re-authentication is part of these contracts, and no live broker
is part of the loopback contracts; the off-gate Service Bus smoke is documented
under `tests/servicebus/`, and the service host has its own contract under
`tests/service/`.

## Service host

`AmqpLeanIn.Service` holds the configuration vocabulary and `AmqpLeanIn.Host`
the host that serves a configured list of sources:

- `Disposition` (`.accept | .release | .reject (condition : String)
  (description : String)`), the delivery disposition a handler chooses;
- `Handler := AmqpLeanIn.Client.Message → LeanIn.Task.EAsync
  AmqpLeanIn.Client.Error AmqpLeanIn.Service.Disposition`; the host applies a
  successful return's disposition directly (`accept`, `release`, or
  `rejectWithError condition description`), while a typed `Client.Error` or a
  raw `IO.Error` escaping the handler is a fault that releases the delivery (or
  leaves it unsettled when release is refused or the epoch is lost), never
  accepting and never auto-rejecting. The additive `Coe Unit Disposition` maps
  a unit return to `.accept`, so existing `fun _ => pure ()` handlers keep
  compiling and accepting;
- `Source` with `name : String`, `host : String`, `port : UInt16`,
  `clock : LeanIn.Runtime.HarnessClock`, `handler : Handler`,
  `prepare : AmqpLeanIn.Supervisor.Supervisor → LeanIn.Task.EAsync
  AmqpLeanIn.Client.Error Unit := fun _ => pure ()`, per-source addressing
  fields `openHostname := none`, `senderSource := none`, `senderTarget := none`,
  `receiverSource := none` and `receiverTarget := none`, and `senderOnly :=
  false` (`true` connects the source's supervisor sender-only with no receiver
  link attach and no receiver credit Flow); `prepare` runs once on
  the source's owner lane with the connected supervisor handle before the source
  serves;
- `Options` with `caFile : Option System.FilePath := none`, `concurrency : Nat
  := 1` and `drainDeadline : Option Std.Time.Millisecond.Offset := none`.

`AmqpLeanIn.Host` exposes:

- opaque keyed `Host`;
- `Error` (`.source source error | .closed | .config message | .protocol
  condition reasonClass message`), where `.source` names the configured source
  and carries its `AmqpLeanIn.Supervisor.Error`;
- `DrainOutcome` (`.settled | .deadlineExpired (sources : List String)`);
- `SourceAccounting { source : String, accounting :
  AmqpLeanIn.Supervisor.Accounting }`, one row per configured source in
  configuration order; its `settled` and `outstanding` ledgers are the source
  supervisor's sender-side ledger, and an admitted inbound delivery appears in
  `receivedUnsettled` until the owner settles it, so inbound acceptance is
  observed at the peer's receiver dispositions;
- operations `start (sources : List AmqpLeanIn.Service.Source) (options :
  AmqpLeanIn.Service.Options) : LeanIn.Task.EAsync Error Host`, `accounting`,
  `drain` and `close`.

`start` must be called from an owner-lane step of the caller's executor (for
example a `Runtime.runFresh` driver). It refuses zero concurrency and duplicate
source names with `.config` before any thread starts; sources start in
configuration order, each awaited ready before the next; and a failing source
start or `prepare` rolls back the already-started sources and returns `.source`.
An empty source list is accepted: accounting is empty, drain settles
immediately, and close returns an empty ledger. `start` owns one dedicated OS
thread per source, running a one-worker executor whose owner lane runs
`AmqpLeanIn.Supervisor.connect` with the source's `HarnessClock`, deferred
receive, receiver credit window `some 1`, `closeNotify := true`,
`writeBatchBytes := 16384`, the source's addressing fields and
`senderOnly := source.senderOnly`. Every supervisor
operation for a source runs on that source's owner lane; host operations reach
a source only through its command mailbox and resolve replies with the caller's
captured resume push. A source with `senderOnly := true` connects sender-only:
no receiver link attaches and no receiver credit Flow is emitted; the source
pump's pending `Supervisor.receiveDeferred` waits without deliveries and the
source stays serving, `Host.accounting` reports its empty row, `Host.drain`
posts the supervisor's `drainReceiver` no-op and completes `.settled`, and
`Host.close` completes and returns the rows.

The host owns one dedicated handler-pool OS thread with an executor of
`Options.concurrency` workers, one `WorkerBinding.forWorker` per worker and a
capacity-one `StreamJobOwner` mailbox per worker. For a default source,
inbound deliveries are received deferred with the window-one credit, so a link
has at most one unsettled delivery in flight; a sender-only source admits no
inbound deliveries; a delivery is admitted only after reserving one
of the host-wide `Options.concurrency` admission slots, and the worker runs
the handler inline on its carrier and resolves a per-job reply join with the
source's captured push. The source owner applies the outcome in order on its
owner lane — the handler's returned disposition (`accept`, `release`, or
`rejectWithError condition description`), or `release` for a fault (a typed or
raw handler fault, a refused handler-worker mailbox submission, or a lost
worker), never accepting a fault and never auto-rejecting it — and the
settlement releases the window credit and an admission slot. A suspended or
drain-deadline-expired reply performs no settlement (SV9). Ordering is one
in-flight delivery per ordered link, with parallelism across sources bounded by
`Options.concurrency`.

`drain` stops admission, posts `Supervisor.drainReceiver` to every source, and
returns `.settled` only after admitted handlers have returned and their
deliveries settled. With `Options.drainDeadline := some d`, a timer of `d`
milliseconds is armed on each pending source's injected `HarnessClock`; when it
fires, `drain` returns `.deadlineExpired` naming the sources that still had
admitted work, does not settle their unreturned deliveries, and ignores late
handler replies. The default `none` makes no product duration claim. Draining
does not itself close connections.

`close` is idempotent through one shared result cell: the first caller bounds
the drain wait, posts the owner-lane close command to every source, joins the
source threads, seals the handler mailboxes, stops the handler executor and
joins its carriers, then reports the final accounting rows or the first typed
source error. Each source close runs `Supervisor.close`, `Client.close` and the
driver close state machine, which detaches its attached links (the sender link
only on a sender-only source), ends the session, writes and flushes the AMQP
Close, then starts and drains this side's TLS
`close_notify`; the channel and connection close follows in episode teardown.
The peer therefore observes `CLOSE_RECEIVED` followed by a clean TLS end of
stream in immediate order under a harness liveness bound. A repeated close
returns the stored result; after close, `accounting` and `drain` return
`.closed`.

Limits of the service host: there is no AMQP resume or unsettled-delivery map
and no redelivery of a lost-epoch delivery; settlement of such a delivery is
refused by the supervisor. A sender-only source has no receiver link or credit,
admits no inbound deliveries, waits on its pending receive without deliveries,
and reports an empty accounting row while drain and close still complete. The
handler chooses the delivery disposition (`accept`, `release`, or
`reject(condition, description)`) and the library holds no failure policy; a
handler fault, worker mailbox refusal or lost worker releases the delivery or
leaves it unsettled (link-detached) when release is refused or the epoch is
lost, never accepting and never auto-rejecting it.
There is no condition-vocabulary validation, workflow envelope, settle-intent
mapping, attempts convention, retry/dead-letter policy, or reporting layer in
the library, and no handler transaction grouping, CBS re-authentication, or
Service Bus WebSocket/live smoke. `Host.start`
requires a running caller owner-lane step and owns its per-source threads and
handler pool, one handler worker per concurrency unit. `Host` introduces no
per-source reconnect extension beyond the supervisor's existing policy. There
is no product close deadline: close bounds its drain wait with the configured
drain deadline (armed only for sources holding admitted work when close
begins), and a harness liveness watchdog bounds a scenario's await; with
`drainDeadline := none`, close waits for admitted handlers without a product
deadline. The source command mailbox is bounded by the caller's finite
outstanding host operations.

## Service behavior contracts

`tests/service/service-contract.md` states the service behavior contracts
SV1–SV13b, driven through the public `AmqpLeanIn.Client`,
`AmqpLeanIn.Supervisor`, `AmqpLeanIn.Service` and `AmqpLeanIn.Host`
boundaries by the compiled `ServiceDriver.lean` caller (Lake target
`amqp-leanin-service-contract`, root module `ServiceDriver`) and the
independent Python standard-library loopback TLS peer `peer.py` with fixed
certificates read-only from `tests/channel/fixtures/`. Build the contract
driver and run one scenario from `packages/amqp-leanin/tests/service`, since
`peer.py` and the fixture paths are relative to that directory:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#leanin --command bash -euc '
cd packages/amqp-leanin
LAKE_NO_CACHE=1 lake build
LAKE_NO_CACHE=1 lake build amqp-leanin-service-contract
cd tests/service
env -u LD_LIBRARY_PATH -u AMQP_LEANIN_POLICY_NAME -u AMQP_LEANIN_POLICY_KEY \
  ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-service-contract SV1
'
```

Use another `SV1`–`SV13b` identifier for the other scenarios. Exit status 0
means the scenario's assertion holds, 1 means its own assertion failed, and 2
means a setup failure that never reached the assertion. The scenarios cover
multi-source serving and accounting, bounded host-wide concurrency with
handlers on worker carriers and `prepare` on the source owner lane, window-one
receiver credit released only at settlement, one in-flight delivery per link
with parallelism across links, handler `release` and
`reject(condition, description)` decisions with an accept control and a typed
handler fault that releases or leaves the delivery unsettled without accepting
or auto-rejecting it, deferred settlement preserved across the handler handoff,
drain stopping credit and settling admitted handlers, typed drain-deadline
expiry under the injected `HarnessClock`, idempotent close with the peer's
`CLOSE_RECEIVED` then clean TLS end of stream, idempotent supervisor
`drainReceiver` retained across reattachment, and the client receiver credit
window's replenishment and over-window refusal paired with a default-option
control. Every scenario is recorded in `service-contract.md` with its base
observation and detector-validity controls; SV1–SV4 and SV7–SV13b keep base
`a178156f52206199ccca123e25336efdb9eb2c7b`, and SV5, SV6 and SV9 are recorded at
base `7bacdbc1c3f73b5e5cd746eadeba9efb2ae52e0a` for the handler-returned
disposition.

## Disposition behavior contracts

`tests/disposition/disposition-contract.md` states the disposition behavior
contracts DS1–DS6b. DS1 drives the pure `SpecAMQP.Client.Settlement` and
`SpecAMQP.Client.Disposition` boundaries through the `Client/Test/Settlement.lean`
and `Client/Test/Transfer.lean` callers: it checks a rejected-with-error
disposition whose `error` composite binds the supplied condition symbol and
description string with the optional `info` map omitted, keeps the old
reject-without-error state and bytes as an affirmative control, and checks
generic disposition emission for both states. Run the pure checks from `lean/`
in the `spec` shell:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#spec --command bash -euc '
cd lean && LAKE_NO_CACHE=1 lake env lean --run Client/Test/Settlement.lean && \
  LAKE_NO_CACHE=1 lake env lean --run Client/Test/Transfer.lean
'
```

DS2–DS6b are loopback contracts driven through the public `AmqpLeanIn.Client`
and `AmqpLeanIn.Host` boundaries by the compiled `DispositionDriver.lean`
caller (Lake target `amqp-leanin-disposition-contract`, root module
`DispositionDriver`) and the independent Python standard-library loopback TLS
peer `peer.py` with fixed certificates read-only from `tests/channel/fixtures/`
and the AMQP codec helpers read-only from `tests/client/peer.py`. Build the
contract driver and run one scenario from `packages/amqp-leanin/tests/disposition`,
since the peer and fixture paths are relative to that directory:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#leanin --command bash -euc '
cd packages/amqp-leanin
LAKE_NO_CACHE=1 lake build
LAKE_NO_CACHE=1 lake build amqp-leanin-disposition-contract
cd tests/disposition
env -u LD_LIBRARY_PATH -u AMQP_LEANIN_POLICY_NAME -u AMQP_LEANIN_POLICY_KEY \
  ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-disposition-contract DS2
'
```

Use another `DS2`, `DS3`, `DS4a`, `DS4b`, `DS5`, `DS6a` or `DS6b` identifier
for the other scenarios. Exit status 0 means the scenario's assertion holds
(`<ID>: pass`), 1 means its own assertion failed, and 2 means a setup failure
that never reached the assertion. The scenarios cover a deferred
reject-with-error observed at the peer beside an old-reject empty-state control
(DS2); `sendOutcome` returning `sent` on an accepted disposition and
`failed(condition, description)` on a rejected disposition beside a
delivery-number `send` control (DS3); `sendOutcome` returning `failed` with
the parsed condition and description on a sender-link detach error (DS4a) and
`unknown` on connection loss before a disposition (DS4b); a host handler's
accept, release and reject(condition, description) decisions observed as
matching peer dispositions (DS5); and a typed handler fault (DS6a) and a raw
handler exception (DS6b) each releasing the delivery or leaving it unsettled,
never accepted and never rejected. Every scenario is recorded in
`disposition-contract.md` with its base observation and detector-validity
controls.

## Settlement, disposition, and send-outcome limits

The rejected error, handler disposition and send outcome are generic AMQP 1.0
mechanism: `condition` is emitted and parsed as an AMQP symbol and
`description` as a string, verbatim, with no condition-vocabulary validation, no
workflow envelope, no settle-intent mapping, no attempts convention, no retry or
dead-letter policy, and no reporting layer in the library. The caller or
deployment owns all provider and retry policy. The disposition layer carries a
caller-supplied rejected state verbatim and validates only that it is a described
delivery state.

Measured live-provider limits from `RECORD/FirstBusSpike.md`: neither provider
stores the rejected error condition or description in its dead-letter queue.
RabbitMQ's death reason is the broker's generic `rejected` (`x-death` and the
`x-last-death-*` annotations); Service Bus explicit reject dead-letters
immediately with no dead-letter reason or description (only
`x-opt-message-state: i32:0` on the DLQ message), while Service Bus
`maxDeliveryCount` lock-expiry dead-lettering exposes `DeadLetterReason` and
`DeadLetterErrorDescription` in the message's `application-properties`. A
released delivery does not increment `delivery-count` on Service Bus (lock
expiry does); RabbitMQ requeues on release with `delivery-count` still 0 and
`first-acquirer` false, and increments `delivery-count` on link detach or
connection loss. The AMQP header carries `delivery-count` and
`first-acquirer`, not `redelivered`, and the raw accessors apply no
attempt-count convention.

On the send side, the driver writes unsettled transfers and has no sender
settle-mode option: an accepted disposition is `sent`, a rejected disposition
or sender-link detach carrying an error is `failed` with the wire's condition
and description (absent wire fields stay absent), and connection or link loss,
peer or local close, a detach without an error, or a settled transfer with no
disposition resolves `unknown`. A settled transfer gets no broker disposition,
so `sent` is never claimed for one.

## Service Bus live smoke

`packages/amqp-leanin/tests/servicebus/servicebus-contract.md` states the
off-gate live smoke scenarios SB1–SB12 for the Service Bus profile and generic
AMQP 1.0 mechanism against a live experimental Service Bus namespace, with the
sanitised run transcript in
`packages/amqp-leanin/tests/servicebus/servicebus-smoke-transcript.txt`. No
gated test invokes the network or a live broker; this smoke is manual off-gate
evidence whose outputs are committed sanitised. The compiled driver root module
is `ServiceBusSmoke` (Lake target `amqp-leanin-servicebus-smoke`, sources under
`tests/servicebus/`) and the script is
`packages/amqp-leanin/scripts/servicebus-smoke.sh`. Runtime configuration comes
only from untracked environment variables: `SB_HOST`, `SB_PORT`, `SB_POLICY`,
`SB_QUEUE`, `SB_SUB`, `SB_RG`, `SB_NS` and `SB_KEYS_FILE` (a JSON object with
`primaryKey` or `secondaryKey`; values are never echoed). The script creates
only a scratch queue with `maxDeliveryCount` 2 and `lockDuration` PT1M, uses
the existing SAS policy named by `SB_POLICY` without creating a policy, observes
queue and dead-letter counts through `az servicebus queue`, sanitises output
with placeholders and a synthetic control, and deletes the scratch queue in its
exit trap while verifying the namespace queue count is 0.

The smoke exercises SASL PLAIN with the Service Bus profile handler, the
required non-empty `open` hostname, entity node-name sender target and receiver
source addressing (with `<queue>/$deadletterqueue` for the dead-letter queue),
message section and property fidelity including non-string ids, symbol
content-type/content-encoding, annotations and typed application-properties,
raw `delivery-count` and `first-acquirer`, accept, release,
`reject(condition, description)`, lock-expiry redelivery, drain, and
`sendOutcome`. Observed provider limits: explicit release redelivers
immediately without incrementing `delivery-count` or enforcing
`maxDeliveryCount`; explicit reject dead-letters immediately with no
`DeadLetterReason`/`DeadLetterErrorDescription` and no stored rejected
condition or description (only `x-opt-message-state` and broker annotations
remain); lock expiry increments `delivery-count` and at `maxDeliveryCount`
dead-letters with `DeadLetterReason=MaxDeliveryCountExceeded` and
`DeadLetterErrorDescription` in `application-properties`; binary
application-properties are refused with condition
`amqp:link:message-size-exceeded`; string `content-type` or `content-encoding`
is refused with condition `amqp:invalid-field`; accepted unsettled sends
resolve `.sent`; and `drainReceiver` drains available messages with settled
accounted deliveries. The queue, entity and credential values stay untracked
and only placeholders appear in committed files.

## Addressing behavior contracts

`tests/addressing/addressing-contract.md` states the addressing behavior
contracts AD1–AD5, driven through the public `AmqpLeanIn.Client`,
`AmqpLeanIn.Supervisor` and `AmqpLeanIn.Host` boundaries by the compiled
`AddressingDriver.lean` caller (Lake target `amqp-leanin-addressing-contract`,
root module `AddressingDriver`) and the independent Python standard-library
loopback TLS peer `peer.py` with fixed certificates and the shared AMQP codec
read-only from `tests/channel/fixtures/` and `tests/client/peer.py`. Build the
contract driver and run one scenario from
`packages/amqp-leanin/tests/addressing`, since the peer and fixture paths are
relative to that directory:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#leanin --command bash -euc '
cd packages/amqp-leanin
LAKE_NO_CACHE=1 lake build
LAKE_NO_CACHE=1 lake build amqp-leanin-addressing-contract
cd tests/addressing
env -u LD_LIBRARY_PATH ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-addressing-contract AD1
'
```

Use another `AD1`–`AD5` identifier for the other scenarios. Exit status 0 means
the scenario's assertion holds and prints `<ID>: pass`, 1 means its own
assertion failed, and 2 means a setup failure that never reached the assertion.
The scenarios cover a configured client connection carrying an open hostname and
all four distinct link terminus addresses, Service Bus profile-rendered node
names, RabbitMQ profile-rendered `/queues/...` paths with a raw `vhost:<name>`
hostname, supervisor pass-through on initial and replacement epochs, and
per-source pass-through for two host sources; the default `open` and `attach`
lists are unchanged when the addressing options are unconfigured.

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
under `tests/auth/`, the connection supervisor is `AmqpLeanIn.Supervisor` with
its behavior contracts under `tests/supervisor/`, the service vocabulary
and host are `AmqpLeanIn.Service` and `AmqpLeanIn.Host` with their behavior
contracts under `tests/service/`, the rejected-error, send-outcome and
handler-disposition contracts are under `tests/disposition/`, the addressing
mechanism has its behavior contracts under `tests/addressing/`, the freeform
message model and its raw accessors have their behavior contracts under
`tests/message/`, the sender-only connection contracts are under
`tests/sender/`, and the off-gate Service Bus live smoke evidence lives under
`tests/servicebus/`.

Limits of the authentication layer: `SaslHandler` carries only `Channel`, so
the SASL exchange has no injected deadline or stop control and is not bounded
by `Options.timeout`. Complete SASL frame assembly buffers up to the peer's
declared frame length, with no additional product size cap. No pipelined
post-outcome octets are accepted in the same read; trailing octets are refused
as `.protocol` rather than forwarded. `plainHandler` and `handler` default to
the RabbitMQ profile, and `plainHandlerWith`/`handlerWith` accept any
`BrokerProfile` profile value (the Service Bus profile selects exact `PLAIN`
when offered); there is no mechanism negotiation beyond PLAIN offered or
refused, no CBS, and no re-authentication. The carrier's sequential
single-direction pump applies, so a write that requires peer input surfaces
`.transport .writeNeedsRead`. The key text is carried undecoded as UTF-8. No
live broker is part of these loopback contracts; the off-gate Service Bus
smoke is documented under `tests/servicebus/`.

## Sender behavior contracts

`tests/sender/sender-contract.md` states the sender-only behavior contracts
SE1–SE3, driven through the public `AmqpLeanIn.Client`,
`AmqpLeanIn.Supervisor`, `AmqpLeanIn.Service` and `AmqpLeanIn.Host`
boundaries by the compiled `SenderDriver.lean` caller (Lake target
`amqp-leanin-sender-contract`, root module `SenderDriver`) and the independent
Python standard-library loopback TLS peer `peer.py`, reading fixed
certificates read-only from `tests/channel/fixtures/` and the AMQP value and
frame codec read-only from `tests/client/peer.py`. Build the contract driver
and run one scenario from `packages/amqp-leanin/tests/sender`, since `peer.py`
and the fixture paths are relative to that directory:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#leanin --command bash -euc '
cd packages/amqp-leanin
LAKE_NO_CACHE=1 lake build
LAKE_NO_CACHE=1 lake build amqp-leanin-sender-contract
cd tests/sender
env -u LD_LIBRARY_PATH -u AMQP_LEANIN_POLICY_NAME -u AMQP_LEANIN_POLICY_KEY \
  ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-sender-contract SE2
'
```

Use another `SE1`–`SE3` identifier for the other scenarios. `SE1` sets the
synthetic policy variables `AMQP_LEANIN_POLICY_NAME=B6-SYNTHETIC` and
`AMQP_LEANIN_POLICY_KEY=B6-SYNTHETIC-KEY`; `SE2` and `SE3` run with both
unset, as shown in `sender-contract.md`. Exit status 0 means the scenario's
assertion holds (`<ID>: pass`), 1 means its own assertion failed, and 2 means a
setup failure that never reached the assertion. The scenarios cover: SE1, a
sender-only Service Bus-profile client connection (`senderOnly := true`, SASL
PLAIN with the Service Bus profile handler, non-empty `open` hostname and
sender target entity node name) publishing a message with string `message-id`,
symbol `content-type` `application/json`, primitive application-properties and
one UTF-8 `data` body via `sendOutcome` resolving `.sent`, with no receiver
link attach and no client receiver credit Flow, beside a same-run default
`Options` control connection that attaches both links and grants the default
receiver credit; SE2, a sender-only supervisor reconnecting on a replacement
epoch after a peer drop and resolving `sendOutcome` `.sent` without receiver
attach or credit, beside a default `Options` control; and SE3, a host with a
default and a `senderOnly := true` source paired by configured open hostname,
where the sender-only source emits no receiver attach or credit and
`Host.accounting` reports the source rows, `Host.drain` completes `.settled`,
and `Host.close` completes and returns the rows. Every scenario is recorded in
`sender-contract.md` as new surface at base
`314c92c662ae417261168dbf04cfe7fb7efc0932`, with the base observation
(absence evidence, equivalent-exposure check and detector-validity control)
recorded there.

Limits of the sender-only mode: the contracts are loopback TLS contracts only
and include no live broker or Service Bus namespace; provider policy and
routing stay outside `SpecAMQP` and the adapter, and the sender-only mode adds
no sender settle-mode option, AMQP resume, transaction or CBS support. The
publish message builder (`AmqpLeanIn.Publish`) and the connection-string parser
(`AmqpLeanIn.Auth.parseConnectionString`) are separate modules documented
above. The sender-only connection still refuses
a configured `receiverCreditWindow := some 0` at `connect`. A public `receive`
or `receiveDeferred` on a sender-only client stays pending while healthy and
resolves only with an existing connection failure or close; on a sender-only
supervisor it stays pending across reconnects and resolves only with an
existing terminal failure or close. `drainReceiver` is an idempotent no-op
writing no Flow.

## Publish message builder

`AmqpLeanIn.Publish` is the publish message builder. `ApplicationPropertyValue`
is an inductive with constructors `.string (value : String)` and `.ulong
(value : Nat)` (deriving `Repr`, `BEq` and `DecidableEq`); `PublishMessage`
carries `messageId : String`, `applicationProperties : List (String ×
ApplicationPropertyValue) := []` and `body : String`, deriving `Repr`; and
`buildMessage : PublishMessage → SpecAMQP.Client.Message` is pure and total.

`buildMessage` returns one freeform `SpecAMQP.Client.Message` with its sections
in wire order, resolving each section descriptor through `descriptorOf` rather
than writing a descriptor literal:

- `properties` always, described with the `descriptorOf "properties"` value
  (domain 0, code 115), as an eight-field list in the declared field order
  `message-id`, `user-id`, `to`, `subject`, `reply-to`, `correlation-id`,
  `content-type`, `content-encoding`: `[.string messageId, .null, .null, .null,
  .null, .null, .symbol "application/json", .null]`;
- `application-properties` only when `applicationProperties` is non-empty,
  described with the `descriptorOf "application-properties"` value (domain 0,
  code 116), as a map of string keys and `.string` or `.ulong` values in caller
  list order (each pair `.string key` with `.string value` or `.ulong value`);
  no section is emitted for an empty list, and the builder adds no duplicate-key
  validation (the value codec's duplicate-key refusal remains the only rule);
- `data` always, described with the `descriptorOf "data"` value (domain 0, code
  117), as `.binary message.body.toUTF8.data`, the UTF-8 bytes of the body.

Each section is `.described (.ulong (domain * 2^32 + code)) body` from the
generated descriptor table. Every section stays in its freeform
`Spec.Codec.Value` form: the builder performs no typed resolution, defaulting,
reordering or mutation of any section, and the built message round-trips
through `SpecAMQP.Client.encodeMessage` and `SpecAMQP.Client.decodeMessage`
with its descriptor values and freeform bodies preserved. `PUB1` pins the
generated descriptor codes 115, 116 and 117 and the exact section values.

## Publish behavior contracts

`tests/publish/publish-contract.md` states the publish behavior contracts
PUB1–PUB5, driven through the public `AmqpLeanIn.Publish` builder and the
`AmqpLeanIn.Auth` connection-string parser, error and PLAIN surfaces, plus
`AmqpLeanIn.Client.connect`, `sendOutcome` and `close` for the loopback publish
connections, by the compiled `PublishDriver.lean` caller (Lake target
`amqp-leanin-publish-contract`, root module `PublishDriver`) and the
independent Python standard-library loopback TLS peer `peer.py` in its `pub`
mode, reading fixed certificates read-only from `tests/channel/fixtures/` and
the AMQP value and frame codec read-only from `tests/client/peer.py`. PUB1 and
PUB5 are in-process; PUB2–PUB4 drive `peer.py pub` over loopback TLS. Build the
contract driver and run one scenario from `packages/amqp-leanin/tests/publish`,
since `peer.py` and the fixture paths are relative to that directory:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#leanin --command bash -euc '
cd packages/amqp-leanin
LAKE_NO_CACHE=1 lake build
LAKE_NO_CACHE=1 lake build amqp-leanin-publish-contract
cd tests/publish
env -u LD_LIBRARY_PATH -u AMQP_LEANIN_POLICY_NAME -u AMQP_LEANIN_POLICY_KEY \
  ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-publish-contract PUB1
'
```

Use another `PUB1`–`PUB5` identifier for the other scenarios; PUB1 runs
in-process, and all five run with the policy environment variables unset, as
shown in `publish-contract.md`. Exit status 0 means the scenario's assertion
holds (`<ID>: pass`), 1 means its own assertion failed, and 2 means a setup
failure that never reached the assertion. The scenarios cover: PUB1, the
publish message shape, descriptor bindings, empty application-properties
omission and freeform `encodeMessage`/`decodeMessage` round trip; PUB2, a
connection string without `EntityPath` parsed to credentials, the Service Bus
PLAIN exchange on a sender-only (`senderOnly := true`) loopback connection, and
`sendOutcome` resolving `.sent` with no receiver link attach or client receiver
credit Flow; PUB3, an optional `EntityPath` segment accepted and ignored, with
its value absent from credentials, the SASL initial response, the AMQP target,
the outbound message and failure output; PUB4, typed `ConnectionStringError`
refusals for missing, empty, unsupported, malformed, invalid-endpoint and
duplicate fields before any byte is written, with no operand echoed in the
error label; and
PUB5, redaction of the sentinel key and the full connection string from
`Credentials`/`ConnectionStringError` `Repr`, `ToString` and error text with
affirmative detector controls. Every scenario is recorded in
`publish-contract.md` as new surface at base
`3ca4e26e5f08f6bd236c23d2b599ae2162d97a3b`, with the base observation
(absence evidence, equivalent-exposure check and detector-validity control)
recorded there; the gate builds the `amqp-leanin-publish-contract` target
binary but does not run the PUB scenarios.

## RabbitMQ live smoke

`packages/amqp-leanin/tests/rabbitmq/rabbitmq-contract.md` states the live
broker scenarios RMQ1–RMQ7 against a local RabbitMQ 4.3.1 over a loopback TLS
listener. The live run is a manual, off-gate invocation: it is never part of
`scripts/gate.sh` or any broker-free contract suite.

RabbitMQ 4.3.1 is supplied by the additive `nixpkgs-rabbitmq` flake input in
`flake.nix`/`flake.lock`, pinned at rev
`151fa4e8ddfdd8dd25d945ad94ed54a13de9f6e4` with locked hash
`sha256-Miqqk/ammqnTUxaoCyvtwoPeLbI1ksFyLxi/CazZpWY=`, added at amendment
revision 9 for RabbitMQ 4.3.1 provenance. A fresh machine that has not yet
realised this flake must fetch that added input; it is not part of the existing
Lean closure. The input supplies only the additive
`packages.x86_64-linux.rabbitmq-server` output and the
`devShells.x86_64-linux.rabbitmq-smoke` development shell (the `leanin` shell's
native inputs plus that broker); the existing `nixpkgs` input, all other lock
entries, and the Lean closures and shells are unchanged.

The Lean driver root module `RabbitMQSmoke` lives under `tests/rabbitmq` and is
the non-default Lake target `amqp-leanin-rabbitmq-smoke` (source directory
`tests/rabbitmq`, linking `-luv`, `-lssl` and `-lcrypto` like the other
contract drivers). Build it from the repository root in the `rabbitmq-smoke`
shell:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#rabbitmq-smoke --command bash -euc '
cd packages/amqp-leanin && LAKE_NO_CACHE=1 lake build && \
  LAKE_NO_CACHE=1 lake build amqp-leanin-rabbitmq-smoke
'
```

The compiled binary at
`lean/.lake/amqp-leanin/build/bin/amqp-leanin-rabbitmq-smoke` takes one scenario
identifier (`RMQ1`–`RMQ5`); running it directly needs `LD_LIBRARY_PATH` unset
(`env -u LD_LIBRARY_PATH`). Run the whole smoke from the repository root with:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#rabbitmq-smoke --command bash \
  packages/amqp-leanin/scripts/rabbitmq-smoke.sh
```

Exit status 0 means every scenario and independent observation held, 1 means an
assertion failed, and 2 means a setup failure. The script loudly asserts the
broker's actual `rabbitmq-server` version is `4.3.1`; no version-selection
logic exists in the code. It starts a scratch broker node on dynamically
allocated loopback ports with a TLS listener reusing the existing channel
fixtures `tests/channel/fixtures/trusted-ca.pem`, `trusted-leaf.pem` and
`trusted-leaf-key.pem`, enables `rabbitmq_amqp1_0` and `rabbitmq_management`,
and declares a scratch topology in the scratch vhost `smoke-vh` (queue
`smoke-q` with dead-letter arguments to exchange `smoke-dlx` and queue
`smoke-dlq`, plus a decoy queue `smoke-q` in `/` to show vhost selection). The
scratch credential is generated at runtime and is never printed or committed.

The Lean driver runs `RMQ1`–`RMQ5` through the public `AmqpLeanIn.Client` and
`AmqpLeanIn.Auth` surfaces; the independent standard-library Python observer
`tests/rabbitmq/observer.py` runs `RMQ6`–`RMQ7` via the management HTTP API
state, a raw AMQP 1.0 TLS receive of the dead-letter message, and a raw
settle-mode-second probe. The script scans the transcript for the generated
credential and its Basic authorization header beside a same-detector positive
control, atomically installs the sanitised transcript at
`tests/rabbitmq/rabbitmq-live-transcript.txt`, and on every exit path stops the
scratch broker node and removes the scratch directory.

Observed broker limits: RabbitMQ's dead-letter `x-death`/`x-last-death-reason`
reason is the broker's generic `rejected` and does not carry the caller's
error condition or description; the broker refuses receiver settle mode
`second` with `amqp:not-implemented` (so no receiver settle-mode option is
added to the Lean client); management HTTP API queue counters may lag briefly
after settlement; and the client has no explicit link-only detach API, so
redelivery after teardown is exercised with connection close. A released
delivery flips `first-acquirer` while `delivery-count` stays 0, and a
connection close with an unsettled delivery increments `delivery-count` to 1.

This package, the client driver, the authentication layer, the connection
supervisor and the service host are unproved IO code, separate from the root
`lake build`, and not part of the specification or covered by the endpoint
conformance proof.

## Release notes — `amqp-leanin-v0.1.2`

The tag `amqp-leanin-v0.1.2` carries these release notes and the exact Lake
require stanza an external project pastes into its own `lakefile.lean`:

```lean
require «amqp-leanin» from git "https://github.com/scidonia/specamqp" @ "amqp-leanin-v0.1.2" / "packages/amqp-leanin"
```

The Git URL is `https://github.com/scidonia/specamqp` with
`subDir packages/amqp-leanin` and revision tag `amqp-leanin-v0.1.2`. The package
is pinned on LeanIn v0.36.0 (commit
`02b5feb520ee03e2a33eef7cb38591c84be6e70a`), sc_tls v0.9.0 (commit
`d6496a88f9a08288b9fb418a40144095175deb86`) and Lean 4.35.0
(`leanprover/lean4:v4.35.0`), and carries the LeanIn v0.36.0 `Pinned.local` /
`Pinned.withLocal` ambient-local API alongside the sender-only connection
mode, the publish message builder and the connection-string credential parser.
Its committed `lake-manifest.json` records the 12 pinned Git entries with full
revisions and `packagesDir: .lake/packages` and omits the `«leanin-core»` path
entry, so an external project receives `dir: ".lake/packages/leanin/leanin-core"`
from LeanIn's own manifest and resolves `«leanin-core»` inside the pinned LeanIn
checkout; the dependency and offline-closure details are recorded under
[Pins](#pins) above.

The tag is created by the tagger on acceptance, not by this branch. Its
proposed annotated tag message is:

```text
amqp-leanin-v0.1.2

Packaged amqp-leanin Lake dependency on LeanIn v0.36.0, sc_tls v0.9.0
and Lean 4.35.0, with the sender-only connection mode, the publish
message builder (AmqpLeanIn.Publish) and the Service Bus connection-string
credential parser (AmqpLeanIn.Auth.parseConnectionString).

External Lake require stanza:

  require «amqp-leanin» from git "https://github.com/scidonia/specamqp" @ "amqp-leanin-v0.1.2" / "packages/amqp-leanin"

Release notes and the pinned revisions are in packages/amqp-leanin/README.md.
```

## Release notes — `amqp-leanin-v0.1.0`

The tag `amqp-leanin-v0.1.0` carries these release notes and the exact Lake
require stanza an external project pastes into its own `lakefile.lean`:

```lean
require «amqp-leanin» from git "https://github.com/scidonia/specamqp" @ "amqp-leanin-v0.1.0" / "packages/amqp-leanin"
```

The Git URL is `https://github.com/scidonia/specamqp` with
`subDir packages/amqp-leanin` and revision tag `amqp-leanin-v0.1.0`. The package is
pinned on LeanIn v0.34.1 (commit
`8fd028ee28d00368e40c2fcfad1c31258f4ef099`), sc_tls v0.9.0 (commit
`d6496a88f9a08288b9fb418a40144095175deb86`) and Lean 4.35.0
(`leanprover/lean4:v4.35.0`). Its committed `lake-manifest.json` records the 12
pinned Git entries with full revisions and `packagesDir: .lake/packages` and
omits the `«leanin-core»` path entry, so an external project receives
`dir: ".lake/packages/leanin/leanin-core"` from LeanIn's own manifest and
resolves `«leanin-core»` inside the pinned LeanIn checkout; the dependency and
offline-closure details are recorded under [Pins](#pins) above.

The tag is created by the tagger on acceptance, not by this branch. Its
proposed annotated tag message is:

```text
amqp-leanin-v0.1.0

Packaged amqp-leanin Lake dependency on LeanIn v0.34.1, sc_tls v0.9.0
and Lean 4.35.0.

External Lake require stanza:

  require «amqp-leanin» from git "https://github.com/scidonia/specamqp" @ "amqp-leanin-v0.1.0" / "packages/amqp-leanin"

Release notes and the pinned revisions are in packages/amqp-leanin/README.md.
```
