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
  released, rejected, or the canonical marker; a rejected state appends
  `rejected_fields=<n|-> error_fields=<n|-> error_condition=<sym|->
  error_description=<str|-> info=<absent|present>` parsed from the rejected
  state's described `error` composite, preserving the existing prefix;
* `DISPOSITION_SENT role=<role> first=<first> last=<last> settled=<settled>
  state=<state>` for a Disposition the peer wrote to the caller (in `sv12` it
  settles the caller's outbound seed Transfer accepted as receiver role, and
  in `sv7` each parsed outbound barrier Transfer);
* `BARRIER <index> count=<n> entries=<entry|entry|...>` in `sv7` for the
  caller's receiver dispositions parsed before the indexed barrier Transfer,
  each entry `role:first:last:settled:state`, or `-` when there are none;
* `CLOSE_RECEIVED conn=<n> dispositions=<n> flows=<n>` when the client's Close
  is parsed, reporting the per-connection disposition and Flow counts and the
  connection's `CONNECT` number;
* `P1_EOF conn=<n> close=<true|false> tls=<clean|ragged|timeout|error>` in
  `sv9` and `sv10` when the TLS stream ends, reporting whether the client's
  AMQP Close was parsed before the end and how the TLS session ended (`clean`
  is a `close_notify` shutdown, `ragged` an EOF without `close_notify`); other
  modes omit this line;
* `SYNCED conn=<n> dispositions=<n> flows=<n>` in reply to `SYNC`, reporting
  that connection's disposition and Flow counts after parsing every frame
  already flushed to it;
* `RESET_DONE conn=<n> dispositions=<n> flows=<n>` when `RESET` drops the
  active connection after parsing the frames already flushed to it, reporting
  that connection's disposition and Flow counts and its `CONNECT` number;
* `STATS attempts=<n> conns=<n> dispositions=<n> flows=<n>` in reply to `PROBE`,
  reporting the run totals across connections.

In the tagged session modes `sv2`, `sv3`, `sv4`, `sv5`, `sv6`, `sv7`, `sv8`,
`sv9`, and `sv10`, every per-connection report line carries a trailing
` conn=<n>`, as do `ATTACH` and `INBOUND` lines; the other modes keep the
untagged forms above. In `sv7` each parsed client Transfer is reported as
`OUTBOUND`, settled accepted as `DISPOSITION_SENT`, and followed by the
`BARRIER` snapshot of receiver dispositions parsed before that barrier.

Peer stdin commands are `SEND <delivery-id> <payload-hex>`, which writes one
unsettled inbound Transfer and reports `INBOUND`, `PROBE`, which reports the
current counters as `STATS`, and `RESET`, which drops the active connection and
reports `RESET_DONE`. In `sv1`, `sv12`, `sv2`, `sv3`, `sv4`, `sv5`, `sv6`,
`sv7`, `sv8`, `sv9`, and `sv10` the session-scoped form
`SEND <session> <payload-hex>` writes one unsettled inbound Transfer on that
session's connection, assigning delivery ids from 0 in order, and reports
`INBOUND` with the assigned id, big-endian tag, and payload. In `sv2`, `sv3`,
`sv4`, `sv5`, `sv6`, `sv7`, `sv8`, `sv9`, and `sv10`, `SYNC <session>` parses
every frame already flushed to that session and reports the per-connection
counts as `SYNCED`. The mode is `sv11`, `sv13`, `sv13b`, `sv1`, `sv12`, `sv2`,
`sv3`, `sv4`, `sv5`, `sv6`, `sv7`, `sv8`, `sv9`, or `sv10`; each connection
serves one session, `sv13b` accepts a positive-control connection followed by
the subject connection, `sv11` serves sequential attempts across a
reconnection, `sv1` accepts two sessions on one listener (session 1 mapped to
source A, session 2 to source B), `sv12` settles a parsed outbound Transfer
with an accepted receiver-role Disposition and reports it as
`DISPOSITION_SENT`, `sv2` and `sv4` accept two tagged sessions (session 1
mapped to source A, session 2 to source B), `sv3`, `sv5`, `sv6`, `sv8`, `sv9`,
and `sv10` each serve one tagged session, and `sv7` serves one tagged session
whose parsed outbound barrier Transfers are each settled accepted and reported
with a `DISPOSITION_SENT` line and a `BARRIER` snapshot of the receiver
dispositions parsed before that barrier. In `sv9` and `sv10`, after reporting
`CLOSE_RECEIVED` the peer reads the client's TLS stream to its end and reports
`P1_EOF`; a session end before the AMQP Close is reported as `P1_EOF` with
`close=false`.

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

At base revision `7bacdbc1c3f73b5e5cd746eadeba9efb2ae52e0a` the
handler-returned disposition boundary does not exist:

* **Absence evidence.** Base `packages/amqp-leanin/AmqpLeanIn/Service.lean`
  declares no `Disposition` type and its `Handler` returns
  `EAsync Client.Error Unit`; base `Host.lean` maps handler success only to
  accepted settlement and handler failure to `Options.failureDisposition`
  (`.release` or `.reject`) with no condition or description; base
  `Client.rejectWithError` and `Supervisor.rejectWithError` are absent. Base
  handlers return Unit, and `AmqpLeanIn.Service.Disposition` has no base
  declaration.
* **Equivalent-exposure check.** Base exposes no handler-returned accept,
  release, or reject-with-error decision under another name; handler success
  can only accept, handler failure follows the host policy without a
  condition or description, and no handler-selected reject error exists.
  Base policy release/reject is a host-level failure policy, not a handler
  decision, and its `.reject` path auto-rejects handler faults.
* **Detector-validity control.** On the same base tree, the existing `SV3`
  (accepted disposition and Flow) and `SV5` (release policy disposition)
  scenarios are the peer-parsed disposition detector controls, and `SV13`
  exercises the client disposition detector. Base `Options.failureDisposition
  := .reject` auto-rejects a handler fault.

### SV1

**Multi-source serving accounts for every source.**

**Actor:** a compiled Lean caller with a running `AmqpLeanIn.Host.Host` and a
peer.

**Boundary:** `AmqpLeanIn.Host.start`, `AmqpLeanIn.Host.accounting`,
`AmqpLeanIn.Host.close`, and the peer's parsed `CONNECT`/`STATS` counters.

**Given:** `peer.py sv1` accepts two sessions on one listener, mapping session 1
to source A and session 2 to source B, with fixed PEM fixtures and an injected
`HarnessClock` per source. The caller configures two sources A then B over that
listener, each with a handler that returns `.accept`, and `Options` with the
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

### SV10

**Close completes through the owner-lane close state machine.**

**Actor:** a compiled Lean caller with a running `AmqpLeanIn.Host.Host` and a
peer.

**Boundary:** `AmqpLeanIn.Host.close`, `AmqpLeanIn.Host.accounting`, and the
peer's ordered terminal stream `CLOSE_RECEIVED` then `P1_EOF`.

**Given:** `peer.py sv10` serves one tagged session, reports
`CLOSE_RECEIVED` on parsing the client's AMQP Close, then reads the TLS stream
to its end and reports `P1_EOF conn=<n> close=<true|false>
tls=<clean|ragged|timeout|error>`; the host configures `closeNotify := true`
on the source supervisor. One source A is configured with a handler that
returns `.accept` and the default `Options.drainDeadline := none`; no
delivery is sent and no handler is held.

**When:** the caller starts the host and reads the initial receiver Flow; calls
`Host.close` and reads the peer's terminal stream under the harness liveness
watchdog; calls `Host.close` again; then calls `Host.accounting`.

**Then:** the initial Flow binds the receiver ATTACH handle with delivery-count
0, link-credit 1, and no drain flag; the first `Host.close` returns `.ok` with
rows whose source names are `["A"]`; the peer's complete terminal lines are
`CLOSE_RECEIVED` immediately followed by `P1_EOF` with `conn=1`, `close=true`,
and `tls=clean` (a documented drain Flow is allowed only before
`CLOSE_RECEIVED`, and if present must be a drain Flow on the receiver ATTACH
handle with `drain=true`; a session end before the AMQP Close or a partial
line is a setup failure); the `CLOSE_RECEIVED` counts are `conn=1`,
`dispositions=0`, and `flows` equal to the initial Flow plus any documented
drain Flow; the repeated `Host.close` returns a structurally equal ledger; a
later `Host.accounting` returns `.closed`; no product deadline is asserted
(`HarnessClock` is not advanced and no elapsed time is read).

**Why:** close runs the owner-lane close state machine, `closeNotify` supplies
the clean TLS shutdown after the AMQP Close, and close is idempotent.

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
returns `.accept`.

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

### SV2

**Host-wide concurrency is bounded and handlers run on worker carriers.**

**Actor:** a compiled Lean caller with a running `AmqpLeanIn.Host.Host`, a
peer, and caller-owned handler release channels.

**Boundary:** `AmqpLeanIn.Host.start`, `AmqpLeanIn.Host.accounting`,
`AmqpLeanIn.Host.close`, the peer's tagged `INBOUND`/`P1_DISPOSITION`/
`FLOW_SENT`/`CLOSE_RECEIVED`/`STATS` reports, and caller-owned prepare and
handler records (TIDs, payloads, entry/exit order, active and maximum active
counters).

**Given:** `peer.py sv2` serves two tagged sessions on one listener (session 1
maps to source A, session 2 to source B) and routes `SEND <session>` per
session with delivery ids from 0. The caller configures sources A then B over
that listener with `Options.concurrency := 1` and fixed CA bundle; each source's
`prepare` records its owner-lane TID and invocation count; each handler records
its TID, received payload, entry and exit order, active and maximum active
counters, blocks on its caller-owned release channel, and then returns
`.accept`.

**When:** the caller starts the host; the peer sends delivery 0 to session 1
(source A) and the caller awaits A's handler entry; the peer sends delivery 0
to session 2 (source B) and the caller waits until `Host.accounting` row B's
`receivedUnsettled` ledger contains that delivery (epoch 1, delivery id 0,
big-endian tag, no outcome); the caller reads the handler records and confirms
B has not entered; the caller releases A and awaits B's entry; the caller
releases B and awaits B's exit, both settlements, and the settled accounting
rows with empty ledgers; the caller sends `PROBE` and closes the host.

**Then:** each source's prepare ran exactly once and recorded a non-empty
owner-lane TID; at the receipt barrier A is entered and not exited, B has not
entered, and active and maxActive are both 1; after releasing A, A has exited
and B enters with B's entry order strictly after A's exit order, active and
maxActive are again 1, and the final order is A entry, A exit, B entry, B exit
without overlap; each handler TID differs from both sources' prepare owner-lane
TIDs (a.handlerTid != prepA and != prepB; b.handlerTid != prepA and != prepB);
at concurrency 1 sequential handlers share the single worker carrier, so no
distinct-worker-TID claim is made at concurrency 1 (SV4 covers distinct worker
TIDs at concurrency 2); the handlers received exactly `MSG_D0` and `MSG_D1`;
inbound acceptance is peer-observed as receiver-role, settled, accepted
dispositions bound to the exact delivery id `first=last=0` on their sessions,
each followed by a replenishing Flow on the same receiver ATTACH handle with
delivery-count 1, link-credit 1, and no drain flag, and the pre-settlement
`receivedUnsettled` receipt entry in row B is cleared; after settlement rows A
and B report empty `settled`, `outstanding`, and `receivedUnsettled` ledgers;
the peer `STATS` reports `attempts=2 conns=2`; and close reports one
`CLOSE_RECEIVED` per session with `dispositions=1 flows=2`, proving two
sessions and that the disposition and Flow counts are positive on the same
detector that reported them.

**Why:** host-wide admission and worker carriers are observed externally as
bounded concurrency, worker-carrier handler TIDs distinct from both prepare
owner-lane TIDs, non-overlapping handler execution, and sender-side accounting
rows whose ledgers are empty after peer-observed settlement.

**Base observation:** absent at `a178156f52206199ccca123e25336efdb9eb2c7b` as
recorded under the service host base observation above (the Host and Service
modules, `tests/service`, and the `amqp-leanin-service-contract` target are
absent, with the byte-pinned `amqp-leanin-supervisor-contract` SC1 run as the
detector-validity control on the same build detector).

### SV3

**Host receiver credit is granted by window and released only at settlement.**

**Actor:** a compiled Lean caller with a running `AmqpLeanIn.Host.Host`, a
peer, and a caller-owned handler release channel.

**Boundary:** `AmqpLeanIn.Host.start`, `AmqpLeanIn.Host.accounting`,
`AmqpLeanIn.Host.close`, and the peer's parsed receiver `FLOW_SENT`,
`P1_DISPOSITION`, `SYNCED`, `INBOUND`, and `CLOSE_RECEIVED` reports.

**Given:** `peer.py sv3` serves one tagged session and routes `SEND 1 <payload>`
with delivery ids from 0. The caller configures one source A whose host
supervisor uses receiver credit window 1 and deferred receive; the handler
records entry and exit counts, its TID, and the received payload, blocks on a
caller-owned release channel, and then returns `.accept`.

**When:** the caller starts the host and reads the initial receiver Flow; the
peer sends delivery 0 on session 1 and the caller awaits handler entry and the
`Host.accounting` `receivedUnsettled` entry for delivery 0; the caller issues
`SYNC 1` while the handler is held and reads `SYNCED`; the caller releases the
handler and awaits the disposition and next receiver Flow; the peer sends
delivery 1 and the caller awaits entry, releases it, awaits its disposition and
Flow, and closes the host.

**Then:** the initial Flow binds the receiver ATTACH handle on session 1 with
delivery-count 0, link-credit 1, and no drain flag; while the handler is held
`SYNCED` reports `conn=1 dispositions=0 flows=1`, so no receiver disposition
and no replenishing Flow exist before release and only the initial Flow was
parsed; after release the peer reports a receiver-role, settled, accepted
disposition bound to `first=last=0` and a replenishing Flow on the same handle
with delivery-count 1, link-credit 1, and no drain flag, which is the in-run
affirmative control for the same detectors that showed zero dispositions and
one Flow while held; delivery 1 is accepted with a disposition bound to
`first=last=1` and a Flow on the same handle with delivery-count 2, link-credit
1; close reports `CLOSE_RECEIVED conn=1 dispositions=2 flows=3` and the close
rows are `["A"]`.

**Why:** receiver credit is tied to settlement rather than admission or
handler start, and the held-handler snapshot is measured by detectors shown to
report positive counts after release.

**Base observation:** absent at `a178156f52206199ccca123e25336efdb9eb2c7b` as
recorded under the service host base observation above (the Host and Service
modules, `tests/service`, and the `amqp-leanin-service-contract` target are
absent, with the byte-pinned `amqp-leanin-supervisor-contract` SC1 run as the
detector-validity control on the same build detector).

### SV4

**One in-flight delivery per link with parallelism across links.**

**Actor:** a compiled Lean caller with a running `AmqpLeanIn.Host.Host`, a peer,
and caller-owned handler release channels.

**Boundary:** `AmqpLeanIn.Host.start`, `AmqpLeanIn.Host.accounting`,
`AmqpLeanIn.Host.close`, the peer's per-session `INBOUND`/`P1_DISPOSITION`/
`FLOW_SENT`/`CLOSE_RECEIVED`/`STATS` reports, and caller-owned prepare and
handler records (TIDs, payloads, entry and exit order, active and maximum
active counters).

**Given:** `peer.py sv4` serves two tagged sessions on one listener (session 1
maps to source A, session 2 to source B) and routes `SEND <session>` per
session with delivery ids from 0. The caller configures sources A and B with
`Options.concurrency := 2` and fixed CA bundle; each source's `prepare` records
its owner-lane TID and invocation count; each handler records its TID, received
payload, entry and exit order, active and maximum active counters, blocks on
its source's caller-owned release channel, and then returns `.accept`.

**When:** the caller starts the host; the peer sends A0 (`MSG_D0`) on session 1
and B0 (`MSG_D1`) on session 2; the caller awaits both handler entries before
releasing either and reads the overlap; the caller releases both channels and
awaits both exits and both settlements; only after A0's settlement and
replenishing Flow does the peer send A1 (`MSG_D2`) on session 1; the caller
awaits A1's entry, releases A's handler, awaits A1's exit and settlement, reads
the settled accounting rows, sends `PROBE`, and closes the host.

**Then:** at the held point A0 and B0 have both entered and neither exited,
active and maxActive are both 2, and the final exit and entry orders show each
entry before either exit, proving overlap and that B0 does not wait for A0; A0
and B0 have distinct worker TIDs, each differing from its own source's
prepare TID, and A1's TID differs from source A's prepare TID; A1 enters strictly
after A0's exit order, showing one in-flight delivery per ordered link, and its
payload is exactly `MSG_D2` while A0 and B0 received exactly `MSG_D0` and
`MSG_D1`; inbound acceptance is peer-observed as accepted settled receiver-role
dispositions bound to the exact delivery ranges on each session (session 1
delivery 0 then delivery 1, session 2 delivery 0), each followed by a
replenishing Flow on that session's receiver ATTACH handle with delivery-count
1 then 2 on session 1 and 1 on session 2 and link-credit 1 with no drain flag;
after settlement rows A and B report empty `settled`, `outstanding`, and
`receivedUnsettled` ledgers; the peer `STATS` reports `attempts=2 conns=2`; and
close reports `CLOSE_RECEIVED conn=1 dispositions=2 flows=3` and
`CLOSE_RECEIVED conn=2 dispositions=1 flows=2`.

**Why:** ordering is per ordered link while parallelism is across links, both
observed through handler records and per-session peer dispositions and Flows.

**Base observation:** absent at `a178156f52206199ccca123e25336efdb9eb2c7b` as
recorded under the service host base observation above (the Host and Service
modules, `tests/service`, and the `amqp-leanin-service-contract` target are
absent, with the byte-pinned `amqp-leanin-supervisor-contract` SC1 run as the
detector-validity control on the same build detector).

### SV5

**Handler release decision produces a matching released disposition.**

**Actor:** a compiled Lean caller with a running `AmqpLeanIn.Host.Host` and a
peer.

**Boundary:** the peer's parsed `P1_DISPOSITION` lines, per-connection
`CLOSE_RECEIVED` and `STATS` disposition counts, handler message records, and
`AmqpLeanIn.Host.accounting`.

**Given:** `peer.py sv5` serves one tagged session and routes
`SEND 1 <payload>` with delivery ids from 0. One source A is configured with
`Options.concurrency := 1` and no `failureDisposition` option; the handler
records the exact received message and payload, returns `.accept` for the
control payload `MSG_D0`, and returns `.release` for the decision payload
`MSG_D1`.

**When:** the caller starts the host and reads the initial receiver Flow; the
peer sends `MSG_D0`; the caller awaits the handler record and the peer's
receiver-role settled accepted disposition bound to delivery 0 with its
replenishing Flow; the peer sends `MSG_D1`; the caller awaits the handler
record and the receiver-role settled released disposition with its replenishing
Flow; waits for the settled accounting row; closes the host; reads
`CLOSE_RECEIVED`; and sends `PROBE` to read `STATS`.

**Then:** the control handler record's exact message is `MSG_D0` and its
payload is `MSG_D0`; the control settlement is the receiver-role settled
accepted disposition bound to delivery 0 with a replenishing Flow on the
receiver ATTACH handle, the in-run affirmative control for the disposition
detector; the release handler record's exact message and payload are `MSG_D1`;
the delivery 1 disposition is the single receiver-role settled released
disposition bound to `first=last=1`, never accepted, with a replenishing Flow
on the same handle; the row A accounting ledgers `settled`, `outstanding`, and
`receivedUnsettled` are empty after settlement; close rows are `["A"]`; the
peer's `CLOSE_RECEIVED` and `STATS` disposition counts are exactly 2 (the
accepted control and the handler release decision), so no extra disposition
was written.

**Why:** a handler chooses release for a delivery and the library emits that
released disposition to the peer while sender-side accounting carries no
inbound delivery.

**Base observation:** the handler-returned release boundary is absent at
`7bacdbc1c3f73b5e5cd746eadeba9efb2ae52e0a` as recorded under the
handler-disposition base observation above: base handler success maps only to
accepted settlement and base policy release applies to a failed handler, not
to a handler decision.

### SV6

**Handler reject(condition, description) carries its error fields, and a
typed handler fault never auto-rejects.**

**Actor:** a compiled Lean caller with a running `AmqpLeanIn.Host.Host` and a
peer.

**Boundary:** the peer's parsed `P1_DISPOSITION` lines including rejected error
fields, per-connection `CLOSE_RECEIVED` and `STATS` disposition counts,
handler message records, and `Host.close` rows.

**Given:** `peer.py sv6` serves one tagged session and routes
`SEND 1 <payload>` with delivery ids from 0. One source A is configured with
`Options.concurrency := 1` and no `failureDisposition` option; the handler
records the exact received message and payload, returns `.accept` for the
control payload `MSG_D0`, returns `.reject "synthetic:service-reject"
"synthetic service rejection"` for the reject payload `MSG_D1`, and throws the
typed `Client.Error.config` for the fault payload `MSG_D2`.

**When:** the caller starts the host and reads the initial receiver Flow; the
peer sends `MSG_D0` and the caller awaits its handler record, accepted
disposition, and replenishing Flow; the peer sends `MSG_D1` and the caller
awaits its handler record, rejected disposition with parsed error fields, and
replenishing Flow; the peer sends `MSG_D2` and the caller awaits its handler
record with the typed throw; closes the host; reads peer lines through
`CLOSE_RECEIVED`; and sends `PROBE` to read `STATS`.

**Then:** the control handler record and accepted disposition are bound to
`MSG_D0` and delivery 0 with a replenishing Flow and are the in-run affirmative
control; the reject handler record's exact message and payload are `MSG_D1`,
and delivery 1's single disposition is receiver-role, settled, rejected,
bound to `first=last=1`, with `rejected_fields=1`, `error_fields=2`,
`error_condition=sym:synthetic:service-reject`,
`error_description=str:synthetic service rejection`, and `info=absent`, plus a
replenishing Flow on the same handle; the fault handler record's exact message
and payload are `MSG_D2` with the typed `Client.Error.config` thrown exactly
once; the fault delivery has either no disposition or one receiver-role
settled released disposition bound to `first=last=2`, never accepted and never
rejected; close rows are `["A"]`; the peer's `CLOSE_RECEIVED` and `STATS`
disposition counts are 2 (control and reject) when the fault had no disposition
or 3 (control, reject, and released fault), never more, with no extra
disposition.

**Why:** a handler can reject with an AMQP error condition and description
observed at the peer, while a typed handler fault is released or left
unsettled rather than accepted or auto-rejected.

**Base observation:** the handler-returned reject-with-error boundary is absent
at `7bacdbc1c3f73b5e5cd746eadeba9efb2ae52e0a` as recorded under the
handler-disposition base observation above; the handler fault-to-disposition
boundary exists through base `Options.failureDisposition`, whose `.reject`
policy auto-rejects a handler fault rather than releasing or leaving it
unsettled. Base `SV3` and `SV5` are the accepted and released disposition
detector controls on the same base tree.

### SV7

**Deferred settlement decision is preserved across the handoff.**

**Actor:** a compiled Lean caller with a running `AmqpLeanIn.Host.Host`, a
caller-owned spawned helper, and a peer.

**Boundary:** peer `BARRIER` snapshots, helper barrier `OUTBOUND` and
`DISPOSITION_SENT`, inbound `P1_DISPOSITION` and `FLOW_SENT`, handler message
records, and `AmqpLeanIn.Host.accounting`.

**Given:** `peer.py sv7` serves one tagged session, settles every parsed
outbound Transfer accepted reporting `DISPOSITION_SENT`, and reports a
`BARRIER` snapshot of the caller's receiver dispositions parsed before that
barrier; sender delivery ids start at 0. One source A is configured. Inside
`prepare` on the source owner lane, the caller spawns a helper explicitly on
the source executor with `LeanIn.Task.MonadAsync.spawn` and caller-owned
request and reply channels; the helper receives each request message, calls
public `Supervisor.send` on the exact connected supervisor handle, and returns
the delivery id over the reply channel. The handler records the exact received
message and payload, blocks on a caller-owned release channel, and then returns
`.accept`.

**When:** the caller starts the host and reads the initial receiver Flow; the
peer sends inbound delivery 0 with `MSG_D0`; the caller awaits handler entry;
requests barrier Transfer 0 with `MSG_D1` through the request channel while the
handler is held and awaits its reply, peer `OUTBOUND`, `DISPOSITION_SENT`, and
`BARRIER` snapshot; releases the handler and awaits the peer's accepted
receiver disposition and replenishing Flow for inbound delivery 0; requests
barrier Transfer 1 with `MSG_D2` and awaits its reply, `OUTBOUND`,
`DISPOSITION_SENT`, and `BARRIER` snapshot; reads `Host.accounting`; and closes
the host.

**Then:** barrier 0's snapshot count is 0 and has no receiver disposition for
inbound delivery 0, so the deferred decision was not taken before the handoff
returned; barrier 1's snapshot contains exactly one receiver-role settled
accepted disposition with `first=last=0` bound to the inbound delivery number,
the in-run affirmative control for the disposition detector; the handler's
recorded message equals the exact inbound Data message `MSG_D0` and its TID
differs from the prepare owner-lane TID; prepare ran exactly once; each
helper's returned delivery id equals the peer's `OUTBOUND` delivery number for
that barrier (0 then 1), each peer tag equals the big-endian delivery id, and
each outbound payload is the exact requested barrier payload; row A's
sender-side `settled` ledger contains exactly the two barrier entries (epoch 1,
delivery ids 0 then 1, matching peer tags, accepted outcome) and no inbound
delivery, while `outstanding` and `receivedUnsettled` are empty after
settlement; close rows are `["A"]`.

**Why:** the exact deferred delivery survives the handoff and is settled only
by the owner after return, while the helper's outbound sends are observed in
the separate sender ledger.

**Base observation:** absent at `a178156f52206199ccca123e25336efdb9eb2c7b` as
recorded under the service host base observation above.

### SV8

**Drain stops credit, waits for admitted handlers, then settles.**

**Actor:** a compiled Lean caller with a running `AmqpLeanIn.Host.Host`, a
peer, a caller-owned handler release channel, and a retained drain task.

**Boundary:** `AmqpLeanIn.Host.drain`, the retained `Host.drain` task cell, and
the peer's parsed `FLOW_SENT`, `SYNCED`, `P1_DISPOSITION`, and
`CLOSE_RECEIVED` reports.

**Given:** `peer.py sv8` serves one tagged session and routes
`SEND 1 <payload>` with delivery ids from 0. One source A is configured with
`Options.concurrency := 1` and `Options.drainDeadline := some 5000` on A's
injected `HarnessClock` (not advanced); the handler records its entry and
payload, blocks on the caller's release channel, and then returns `.accept`.

**When:** the caller starts the host and reads the initial receiver Flow; the
peer sends delivery 0 with `MSG_D0`; the caller awaits handler entry; starts
`Host.drain` as a retained task; observes the peer drain Flow; issues `SYNC 1`
while the handler is held; checks the drain task cell is unresolved; releases
the handler and awaits handler exit; reads the accepted disposition; awaits
the drain result; closes the host; and reads `CLOSE_RECEIVED`.

**Then:** the initial Flow binds the receiver ATTACH handle with delivery-count
0, link-credit 1, and no drain flag; the drain Flow binds the same handle with
delivery-count 1, link-credit 0 (the window of 1 minus the one received
delivery), and `drain=true`; while the handler is held `SYNCED` reports
`conn=1 dispositions=0 flows=2`, so no disposition and no replenishing Flow
exist before release; the drain task cell is unresolved and the handler still
held with payload `MSG_D0`; after release the peer reports a receiver-role,
settled, accepted disposition bound to `first=last=0` and no Flow follows the
drain Flow; the drain task resolves `.settled` only after the handler returned
and its accepted disposition appeared; close rows are `["A"]` and
`CLOSE_RECEIVED conn=1 dispositions=1 flows=2`, binding exactly one disposition
and the initial plus drain Flows with no replenishing Flow after drain or
settlement.

**Why:** drain stops receiver credit, waits for admitted handlers, and settles
only what completed, without granting new credit.

**Base observation:** absent at `a178156f52206199ccca123e25336efdb9eb2c7b` as
recorded under the service host base observation above.

### SV9

**Drain deadline expiry is a typed outcome, not a silent hang.**

**Actor:** a compiled Lean caller with a running `AmqpLeanIn.Host.Host`, a
peer, an injected `LeanIn.Runtime.HarnessClock`, and a caller-owned handler
release channel.

**Boundary:** `AmqpLeanIn.Host.drain`, `AmqpLeanIn.Service.Source.clock`, the
peer's parsed `FLOW_SENT`, `SYNCED`, `P1_DISPOSITION`, `CLOSE_RECEIVED`, and
`P1_EOF` reports, and `Host.close`.

**Given:** `peer.py sv9` serves one tagged session and routes
`SEND 1 <payload>` with delivery ids from 0. One source A is configured with
`Options.concurrency := 1` and `Options.drainDeadline := some 1000` on A's
injected `HarnessClock`; the handler returns `.accept` for the control payload
`MSG_D0`, and records its entry and payload for the subject payload `MSG_D1`,
blocks on the caller's release channel, and then returns `.accept`.

**When:** the caller starts the host and reads the initial receiver Flow; the
peer sends control delivery 0 with `MSG_D0` and the caller awaits its accepted
settlement and handler record; the peer sends subject delivery 1 with `MSG_D1`
and the caller awaits its handler entry; starts `Host.drain` as a retained
task; observes the peer drain Flow and waits for an armed timer on A's
`HarnessClock` (`HarnessClock.pending >= 1`); advances A's clock once by the
armed 1000 ms drain deadline; awaits the drain result; issues `SYNC 1` while
the subject handler is still held; releases the handler and awaits its exit;
closes the host; reads `CLOSE_RECEIVED` and `P1_EOF`.

**Then:** the initial Flow binds the receiver ATTACH handle with delivery-count
0, link-credit 1, and no drain flag; control delivery 0's accepted settlement
is a receiver-role, settled, accepted disposition bound to `first=last=0` with
a replenishing Flow on the same handle with delivery-count 1, link-credit 1,
and no drain flag, the in-run affirmative control for the disposition detector;
the drain Flow binds the same handle with delivery-count 2, link-credit 0, and
`drain=true`; after advancing the injected clock, `Host.drain` returns
`.deadlineExpired ["A"]` while the subject handler is still held (no elapsed
host time is read); `SYNCED` after expiry reports `conn=1 dispositions=1
flows=3`; after the handler is released and the host closes, the peer reports
`CLOSE_RECEIVED` with `conn=1 dispositions=1 flows=3` and then `P1_EOF` with
`conn=1 close=true tls=clean`, so the control disposition of 1 is the only
receiver disposition and subject delivery 1 has no receiver disposition after
expiry or teardown, with no replenishing Flow after expiry.

**Why:** under virtual time, deadline expiry is observable as a typed
`DrainOutcome` rather than a silent hang, and the unreturned delivery is never
settled or credited.

**Base observation:** the SV9 assertion and accepted control are unchanged at
`7bacdbc1c3f73b5e5cd746eadeba9efb2ae52e0a`; base `Service.Disposition` is
absent and the base handler returns Unit. Base `SV9` exercises the same drain
deadline, disposition, and EOF detector on the base tree.
