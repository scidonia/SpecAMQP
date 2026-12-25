# Service contract

`AmqpLeanIn.Client` (and later `AmqpLeanIn.Supervisor`/`AmqpLeanIn.Host`) is
driven through its public boundary by the compiled Lean caller
`ServiceDriver.lean`, built as `amqp-leanin-service-contract` and started with
one scenario identifier as its only argument. The independent peer is the
Python standard-library TLS server `peer.py` on loopback. Certificate and key material is the fixed PEM set under
`../channel/fixtures/`, read-only. Nothing here reaches a non-loopback address,
generates a certificate, uses randomness, or asserts on elapsed time; a
`HarnessClock` supplies virtual time where a rule needs it, and peer-line and
socket timeouts only bound setup and deadlock liveness.

## Fixed buffers

`ServiceDriver.lean` and `peer.py` define the same fixed payloads, reusing the
client contract values:

* `MSG_D0` — 19 bytes `(17*i + 5) mod 256`;
* `MSG_D1` — 31 bytes `(23*i + 11) mod 256`;
* `MSG_D2` — 43 bytes `(31*i + 13) mod 256`.

Messages are AMQP 1.0 format-0 with one Data section. The peer carries parsed or
sent payload octets as lowercase hex; the caller decodes the line and compares
whole byte sequences and parsed numeric fields.

## Peer modes and reports

`peer.py` loads the AMQP value codec and frame helpers from
`../client/peer.py` read-only, binds `127.0.0.1` with an OS-assigned ephemeral
port, reads `../channel/fixtures/trusted-leaf.pem` and
`trusted-leaf-key.pem`, and serves the server side of the AMQP 1.0 dialogue. It
makes no assertions and reports one flushed line per parsed event:

* `READY <port>`;
* `ATTACH <name> <handle> <role>` for each client Attach in arrival order
  (`role` false = sender, true = receiver);
* `CONNECT <n>` for the nth parsed AMQP session;
* `INBOUND <delivery-id> <tag-hex> <payload-hex>` for an unsettled inbound
  delivery the peer wrote;
* `OUTBOUND <delivery-id> <tag-hex> <message-format> <data-hex> <other-sections>`
  for a parsed client Transfer;
* `FLOW_SENT <handle> <delivery-count> <link-credit> <drain>` for each parsed
  client Flow, with `drain` true, false, or `-` when the field is unset;
* `P1_DISPOSITION role=<role> first=<first> last=<last> settled=<settled>
  state=<state>` for each parsed client Disposition, with `state` accepted,
  released, rejected, or the canonical marker;
* `DISPOSITION_SENT role=<role> first=<first> last=<last> settled=<settled>
  state=<state>` for a Disposition the peer wrote to the caller (in `sv12` it
  settles the caller's outbound seed Transfer accepted as receiver role);
* `CLOSE_RECEIVED conn=<n> dispositions=<n> flows=<n>` when the client's Close
  is parsed, reporting the per-connection disposition and Flow counts and the
  connection's `CONNECT` number;
* `RESET_DONE conn=<n> dispositions=<n> flows=<n>` when `RESET` drops the
  active connection after parsing the frames already flushed to it, reporting
  that connection's disposition and Flow counts and its `CONNECT` number;
* `STATS attempts=<n> conns=<n> dispositions=<n> flows=<n>` in reply to `PROBE`,
  reporting the run totals across connections.

Peer stdin commands are `SEND <delivery-id> <payload-hex>`, which writes one
unsettled inbound Transfer and reports `INBOUND`, `PROBE`, which reports the
current counters as `STATS`, and `RESET`, which drops the active connection and
reports `RESET_DONE`. In `sv1` and `sv12` the session-scoped form
`SEND <session> <payload-hex>` writes one unsettled inbound Transfer on that
session's connection, assigning delivery ids from 0 in order, and reports
`INBOUND` with the assigned id, big-endian tag, and payload. The mode is
`sv11`, `sv13`, `sv13b`, `sv1`, or `sv12`; each connection serves one session,
`sv13b` accepts a positive-control connection followed by the subject
connection, `sv11` serves sequential attempts across a reconnection, `sv1`
accepts two sessions on one listener (session 1 mapped to source A, session 2 to
source B), and `sv12` settles a parsed outbound Transfer with an accepted
receiver-role Disposition and reports it as `DISPOSITION_SENT`.

## Running one scenario

Build the package library and the non-default contract target, then run one
scenario from `packages/amqp-leanin/tests/service`:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#leanin --command bash -euc '
cd packages/amqp-leanin
LAKE_NO_CACHE=1 lake build
LAKE_NO_CACHE=1 lake build amqp-leanin-service-contract
cd tests/service
env -u LD_LIBRARY_PATH -u AMQP_LEANIN_POLICY_NAME -u AMQP_LEANIN_POLICY_KEY \
  ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-service-contract SV13
'
```

Use another scenario identifier with the same command. Exit status 0 means the
scenario's `Then` holds, 1 means its own assertion failed, and 2 means a setup
failure that never reached the assertion. The driver runs from `tests/service`,
so `peer.py` and the `../channel/fixtures/` paths are relative to that
directory.

## Base observation

At base revision `a178156f52206199ccca123e25336efdb9eb2c7b` the client receiver
credit window boundary does not exist:

* **Absence evidence.** `AmqpLeanIn.Client.Options` has no
  `receiverCreditWindow` field, and `AmqpLeanIn.Driver` has no field, state, or
  Flow logic for a configurable window: the receiver Flow grants the fixed
  `linkCreditGrant = 8` once at the peer sender attach, the inbound bound is the
  fixed `receivedDeliveries >= 8`, and settlement writes no replenishing Flow.
  `packages/amqp-leanin/tests/service` and the
  `amqp-leanin-service-contract` target are absent, and
  `packages/amqp-leanin/README.md` states the service host is absent.
* **Equivalent-exposure check.** Searching every package module for a
  configurable window or replenishment name finds none: only the fixed
  `linkCreditGrant` and the fixed `sendReceiverFlow`/`sendReceiverDrain` grant
  and drain paths exist, and no equivalent option is exposed under another name.
* **Detector-validity control.** On the base-behavior tree whose `Driver.lean`,
  `Client.lean`, and `tests/client/peer.py` match the base revision, the
  existing `amqp-leanin-client-contract` target builds and its pinned scenarios
  AC5, AC20, AC2b, and AC18 exit 0 on the same build-and-run detector. AC2b and
  AC18 bind the peer's parsed receiver Flow fields (`INITIAL_FLOW`/
  `DRAIN_FLOW` with `flow_fields_text`) to link-credit 8, independently of the
  absent window boundary.

At the same base revision `a178156f52206199ccca123e25336efdb9eb2c7b` the
supervisor `drainReceiver` boundary does not exist:

* **Absence evidence.** `AmqpLeanIn.Supervisor` has no `drainReceiver`
  declaration and no `Command.drainReceiver`, and `Supervisor.Options` has no
  `receiverCreditWindow` field; elaborating `Supervisor.drainReceiver` or the
  configured window fails as an unknown identifier/field. The service contract
  driver and `amqp-leanin-service-contract` target are absent at that revision.
* **Equivalent-exposure check.** `AmqpLeanIn.Client.drainReceiver` exists
  (`Client.lean:77`; `Driver.lean:1544,1894`) but takes a `Client` handle and
  retains no intent across reconnection, so it is not an equivalent supervised
  boundary; no other declared supervisor operation drains or carries a receiver
  credit window.
* **Detector-validity control.** On the same base build/run detector, the
  existing `amqp-leanin-supervisor-contract` target builds and its byte-pinned
  scenarios SC1 and SC13 exit 0 (SC1 binds retry timer and reattached session
  behavior; SC13 binds supervisor accounting/close behavior), independently of
  the absent `drainReceiver` boundary.

At the same base revision `a178156f52206199ccca123e25336efdb9eb2c7b` the
service host boundary does not exist:

* **Absence evidence.** The package has no `AmqpLeanIn.Host` or
  `AmqpLeanIn.Service` module, no `tests/service` directory, and no
  `amqp-leanin-service-contract` Lake target; `LAKE_NO_CACHE=1 lake build
  amqp-leanin-service-contract` refuses the target and the driver source imports
  missing modules, while `packages/amqp-leanin/README.md` states the service
  host is absent. Equivalent-exposure check: the package module list and
  `lakefile.lean` contain no host or service entry point under another name, and
  `AmqpLeanIn.Supervisor` exposes no handler admission or service vocabulary.
* **Detector-validity control.** On the same base tree and the same Lake/build
  detector, `LAKE_NO_CACHE=1 lake build amqp-leanin-supervisor-contract`
  succeeds and its byte-pinned SC1 scenario is green (a separate existing
  boundary from the absence evidence).

### SV1

**Multi-source serving accounts for every source.**

**Actor:** a compiled Lean caller with a running `AmqpLeanIn.Host.Host` and a
peer.

**Boundary:** `AmqpLeanIn.Host.start`, `AmqpLeanIn.Host.accounting`,
`AmqpLeanIn.Host.close`, and the peer's parsed `CONNECT`/`STATS` counters.

**Given:** `peer.py sv1` accepts two sessions on one listener, mapping session 1
to source A and session 2 to source B, with fixed PEM fixtures and an injected
`HarnessClock` per source. The caller configures two sources A then B over that
listener, each with a handler that returns immediately, and `Options` with the
fixed CA bundle.

**When:** the caller starts the host, calls `Host.accounting`, asks the peer
`PROBE`, and closes the host.

**Then:** the accounting rows' `source` names are exactly `["A", "B"]` in
configuration order and each row's `settled`, `outstanding`, and
`receivedUnsettled` ledgers are empty; the peer's `STATS` reports `conns=2` and
`attempts=2`. Positive control in the same run: the two rows are present
(including row B) and the peer reports at least one connection before the
exact two-row, two-connection and empty-ledger readings are trusted.

**Why:** every configured source is served on its own connection and accounted
for.

**Base observation:** absent at `a178156f52206199ccca123e25336efdb9eb2c7b` as
recorded under the service host base observation above.

### SV11

**The supervisor `drainReceiver` is idempotent and retained across
reattachment.**

**Actor:** a compiled Lean caller with a public
`AmqpLeanIn.Supervisor.Supervisor`, a peer, and an injected
`LeanIn.Runtime.HarnessClock`.

**Boundary:** `Supervisor.connect` with
`Options.receiverCreditWindow := some 2` and `Options.closeNotify := false`,
`Supervisor.drainReceiver`, `Supervisor.receiveDeferred`, `Supervisor.accept`,
`Supervisor.close`, and the peer's per-attempt parsed Flows, dispositions, and
per-connection counts.

**Given:** `peer.py sv11` completes one session per accepted connection,
reports each attempt's `ATTACH`, `CONNECT`, `FLOW_SENT`, `INBOUND`,
`P1_DISPOSITION`, `RESET_DONE`, and `CLOSE_RECEIVED` lines, drops the active
connection on `RESET` after parsing already-flushed frames, and writes only
unsettled inbound deliveries requested over its stdin. The supervisor uses
`Options.receiveMode := .deferred`.

**When:** the caller connects and reads the original initial Flow; calls
`Supervisor.drainReceiver` twice; reads the original drain Flow; sends `RESET`;
waits for the supervisor retry timer, advances the injected clock once by the
armed 100 ms retry deadline, and awaits the replacement session; reads the
replacement initial Flow and the retained drain Flow; asks the peer to send one
unsettled delivery within the drain Flow's remaining credit; receives it
deferred, accepts it, reads the accepted disposition; and closes.

**Then:** both `drainReceiver` calls return `.ok`; the original session's
initial Flow binds the receiver ATTACH handle with delivery-count 0,
link-credit 2, and no drain flag, and its single drain Flow binds the same
handle with delivery-count 0, link-credit 2, and `drain=true` (no new credit);
the original session reports exactly one drain Flow (`RESET_DONE` conn=1,
dispositions=0, flows=2) with no extra Flow line before it. The replacement
session has an initial Flow (drain unset, link-credit 2) followed by one
retained drain Flow (`drain=true`, link-credit 2); the delivered message carries
the exact peer delivery id 0, tag, and Data payload on epoch 2; the accepted
disposition is receiver-role, settled, accepted, and bound to delivery 0; and
the replacement close reports no replenishing Flow after settlement
(`CLOSE_RECEIVED` conn=2, dispositions=1, flows=2), where the disposition count
1 is the in-run affirmative control for the disposition detector and the two
reported Flows are the in-run affirmative control for the Flow detector.
`Supervisor.close` returns `.ok` and the peer parses `CLOSE_RECEIVED`.

**Why:** supervisor-level drain intent is idempotent on an attached epoch and
survives reattachment, while drained settlement never grants new receiver
credit.

**Base observation:** absent at `a178156f52206199ccca123e25336efdb9eb2c7b` as
recorded under the supervisor base observation above.

### SV12

**Prepare runs once on the source owner lane with the connected supervisor.**

**Actor:** a compiled Lean caller with an `AmqpLeanIn.Host.Host`, a peer, and
an injected `HarnessClock`.

**Boundary:** `AmqpLeanIn.Service.Source.prepare` callback records,
`AmqpLeanIn.Host.start`, `AmqpLeanIn.Host.accounting`, the peer's parsed
`OUTBOUND`/`DISPOSITION_SENT`/`INBOUND`/`P1_DISPOSITION` lines, and
`AmqpLeanIn.Host.close`.

**Given:** `peer.py sv12` completes one session, parses a caller Transfer as
`OUTBOUND <delivery-id> <tag-hex> ...`, settles it with an accepted
receiver-role Disposition reported as `DISPOSITION_SENT`, and writes unsettled
inbound transfers requested by `SEND <session> <payload-hex>`. One source A is
configured; `prepare` receives the connected `Supervisor` handle directly on
the source owner lane, records source name `A`, the invocation count, its OS
thread id, and the delivery id returned by `Supervisor.send`, sends the fixed
seed message (`MSG_D1`) via `Supervisor.send`, and returns; the handler records
its OS thread id, the received message's exact Data payload, the prepare
invocation count and completion flag observed at entry, and its result, then
returns normally.

**When:** the caller starts the host; awaits the peer's seeds `OUTBOUND` and
`DISPOSITION_SENT` bound to the seed delivery number; reads `Host.accounting`
until the seed appears in row A's `settled`; sends one inbound delivery
(`SEND 1 <MSG_D0>`); awaits the peer's `INBOUND`, the handler record, and the
accepted receiver-role `P1_DISPOSITION`; checks the prepare count again; and
closes the host.

**Then:** prepare ran exactly once, before the handler (the handler's recorded
prepare count is 1 and completion flag true); prepare recorded source name `A`
and its TID differs from the handler worker TID; the seed Transfer is
peer-parsed with payload `MSG_D1` and the delivery id returned by
`Supervisor.send` equals the peer OUTBOUND delivery number, and the seed
appears exactly once in row A's `settled`
ledger bound to the peer-reported delivery number, tag, epoch 1, and accepted
outcome; the handler's recorded message payload equals the exact inbound Data
payload `MSG_D0`; and the accepted receiver-role disposition is bound to the
inbound delivery number with settled true.

**Why:** the one-time preparation hook keeps its place on the source loop
before serving, and its Supervisor sends share the accounting ledger.

**Base observation:** absent at `a178156f52206199ccca123e25336efdb9eb2c7b` as
recorded under the service host base observation above.

### SV13

**The client receiver credit window replenishes at settlement.**

**Actor:** a compiled `AmqpLeanIn.Client` caller with
`Options.receiverCreditWindow := some 2` and
`Options.receiveMode := .deferred`.

**Boundary:** `Client.connect`, `Client.receiveDeferred`, `Client.accept`, the
peer's parsed receiver Flow fields, and the peer's parsed receiver dispositions.

**Given:** `peer.py sv13` completes the handshake, grants sender credit, and
reports the caller's receiver ATTACH handle, the initial receiver Flow, and
every later Flow and Disposition. The peer writes only unsettled inbound
deliveries requested over its stdin.

**When:** the caller connects and reads the initial Flow; the peer sends
deliveries 0 and 1 and the caller receives both deferred; the caller accepts
delivery 0 and reads the replenishing Flow; the caller accepts delivery 1 and
reads the next Flow; the peer sends delivery 2 and the caller receives and
accepts it; the caller closes.

**Then:** the initial Flow binds the receiver ATTACH handle and has
delivery-count 0 and link-credit 2 with no drain flag. After accepting delivery
0 (two deliveries received, one unsettled) the peer-parsed Flow has
delivery-count 2 and link-credit 1; after accepting delivery 1 it has
delivery-count 2 and link-credit 2; after accepting delivery 2 it has
delivery-count 3 and link-credit 2. Each accepted disposition is receiver-role,
settled, accepted, and bound to the exact delivery number of the delivery
accepted (0, 1, then 2); each deferred delivery carries the exact peer-sent
delivery id, tag, and Data payload. Delivery 2 is accepted only after the window
reopens.

**Why:** the configured window grants at most that many unsettled deliveries
and replenishes one credit exactly at settlement.

**Base observation:** absent at `a178156f52206199ccca123e25336efdb9eb2c7b` as
recorded under Base observation above.

### SV13b

**The client receiver window refuses a transfer beyond its credit.**

**Actor:** a subject compiled `AmqpLeanIn.Client` caller with
`Options.receiverCreditWindow := some 2` and
`Options.receiveMode := .deferred`, and a control `AmqpLeanIn.Client`
connection with default options (`Options.receiverCreditWindow := none` and
`Options.receiveMode := .deferred`).

**Boundary:** `Client.connect`, `Client.receiveDeferred`, `Client.accept`, a
public client operation after the over-window Transfer, the typed
`Client.Error`, the peer's parsed receiver Flows and dispositions, and the
peer's per-connection disposition and Flow counts at `CLOSE_RECEIVED`.

**Given:** `peer.py sv13b` completes the handshake on sequential connections,
reports each connection's receiver ATTACH handle, `CONNECT` number, initial
receiver Flow, later Flows and Dispositions, and per-connection
`CLOSE_RECEIVED` counts, and writes only unsettled inbound deliveries requested
over its stdin. The control connection receives and accepts one deferred
delivery before the subject connection opens.

**When:** the control caller connects, receives and accepts delivery 0, and
closes; the subject caller then connects and reads the initial Flow; the peer
sends deliveries 0 and 1 and the subject caller receives both deferred; the
peer sends delivery 2 as a third first Transfer before any settlement; the
subject caller calls `Client.receiveDeferred` and observes the result; the
subject caller closes and reads the peer's final parsed per-connection counts
at `CLOSE_RECEIVED`.

**Then:** the public operation returns a typed `Client.Error.protocol` with
condition `amqp:illegal-state`, reasonClass `limit`, and a message naming the
configured credit window 2. The control connection's peer-parsed disposition is
receiver-role, settled, accepted, and bound to delivery 0, and its
`CLOSE_RECEIVED` count is 1, showing the same disposition detector reports a
positive count; the subject connection's `CLOSE_RECEIVED` disposition count is
exactly 0, so no disposition accepting the third delivery was written. The
subject connection parsed only the initial Flow (link-credit 2) and reports a
Flow count of 1, so no credit was granted beyond 2. The first two deferred
handles are distinct: their delivery ids are 0 and 1, their tags and Data
payloads equal the peer-sent values, and both carry the configured epoch.

**Why:** the window is a real bound on unsettled inbound transfers, not only an
initial grant size, and the zero disposition count is measured by a detector
shown to count dispositions in the same run.

**Base observation:** absent at `a178156f52206199ccca123e25336efdb9eb2c7b` as
recorded under Base observation above: the configured receiver credit window
and the service contract driver and peer do not exist at that revision, so
neither the subject nor its in-run positive control has a pre-change
observation.
