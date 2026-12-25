# Client contract

`AmqpLeanIn.Client` is one connected AMQP 1.0 peer behind an opaque keyed
handle: `connect` runs one owner-lane episode over a verified TLS channel,
`send` and `receive`/`receiveDeferred` carry messages over the pure connection,
session, link, transfer, disposition and settlement engines, `accept`/`release`
/`reject` settle deferred deliveries, `drainReceiver` emits the receiver drain
Flow, `drain` stops sends, and `accounting`, `observations` and `close` report
the delivery ledger, the read-arm and flush counters, and the terminal close
state. Every failure is a typed `AmqpLeanIn.Client.Error`.

These scenarios drive that public boundary only. The actor is the compiled Lean
caller `ClientDriver.lean`, built as `amqp-leanin-client-contract` and started
with one scenario identifier `AC1`–`AC20` (including controls `AC2b` and
`AC6c`) as its only argument. The independent peer is the Python
standard-library TLS server `peer.py` on loopback. Certificate and key material
is the fixed PEM set under `../channel/fixtures/`, read-only. Nothing here
reaches a non-loopback address, generates a certificate, uses randomness, or
asserts on elapsed time; `HarnessClock` supplies virtual time where a deadline
or stop is armed, and peer socket timeouts only bound accept, setup, teardown
and deadlock liveness.

## Fixed buffers

`ClientDriver.lean` and `peer.py` both define the same fixed payloads:

* `MSG_A` — 41 bytes `(29*i + 7) mod 256`;
* `MSG_B` — 67 bytes `(37*i + 19) mod 256`;
* `MSG_D` — 23 bytes `(13*i + 3) mod 256`;
* `MSG_D0`–`MSG_D3` — 19, 31, 43 and 59 bytes with patterns
  `(17*i + 5)`, `(23*i + 11)`, `(31*i + 13)`, `(41*i + 17)`;
* `MSG_BAR1` — 17 bytes `(7*i + 1) mod 256`;
* `MSG_BAR2` — 29 bytes `(11*i + 2) mod 256`;
* `MSG_FATAL` — 11 bytes `(3*i + 9) mod 256`;
* `MSG_EPOCH1` — 19 bytes `(17*i + 5) mod 256`;
* `MSG_EPOCH2` — 31 bytes `(23*i + 11) mod 256`.

The payloads differ in length and content, so an echo cannot satisfy the
response relations. Messages are AMQP 1.0 format-0 with one Data section.
The peer carries parsed or sent payload octets as lowercase hex; the caller
decodes the line and compares whole byte sequences and parsed numeric fields.

## Peer modes and reports

`peer.py` binds `127.0.0.1` with an OS-assigned ephemeral port, reads
`../channel/fixtures/trusted-leaf.pem` and `trusted-leaf-key.pem`, and runs the
server side of the AMQP 1.0 or SASL dialogue. Its modes are:

* `amqp-exchange` (AC1), `amqp-hold-command` (AC2), `amqp-hold-drain` (AC2b),
  `amqp-concurrent` (AC3), `amqp-gated-flush` (AC4), `amqp-threshold` (AC5),
  `amqp-close-inflight` (AC6), `amqp-close-disposition-control` (AC6c),
  `amqp-deferred` (AC7), `amqp-epoch-pair` (AC8), `sasl-amqp-ok` (AC9),
  `sasl-amqp-reject` (AC10), `amqp-no-sasl` (AC11), `amqp-flow-matrix` (AC12),
  `amqp-begin-matrix` (AC13), `amqp-disposition-matrix` (AC14),
  `amqp-fatal-handle` (AC15), `amqp-outcome-settlement` (AC16),
  `amqp-window-reopen` (AC17), `amqp-drain` (AC18), and
  `amqp-withhold-handshake` (AC19 and AC20).

The peer parses the caller's actual frames and reports parsed values; it makes
no assertions. Report lines are `READY <port>`, `OUTBOUND <id> <tag-hex>
<format> <data-hex> <other-sections>`, `INBOUND <id> <tag-hex> <payload-hex>`,
`DISPOSITION` and `DISPOSITION_SENT` with `role=`, `first=`, `last=`,
`settled=` and `state=` fields, `FLOW`/`INITIAL_FLOW`/`DRAIN_FLOW` numeric
fields, `CHECK` counters, `CLOSE_HOLD`/`CLOSE_FINAL` close traces (the deferred
mode's `CLOSE_HOLD` also reports the parsed Transfer count), `SASL_INIT`
and ordered `TRACE`/`EVENT` observations, `HEADER_RECEIVED`, `BEFORE_CLOSE`,
`FATAL_SENT`, and `TEARDOWN eof|closed|timeout`. The state marker names a
described delivery state as `described:<code>:list:<count>`; an absent state
is `-`. Peer stdin control lines (`SETTLE`, `RELEASE`, `CHECK`, `GO`,
`FATAL`, `STILL_OPEN`, `AFTER_CLOSE`, `REOPEN`, `READ`, `FINISH`) gate peer
actions for deterministic ordering.

The wire shape is fixed: one session on channel 0, session windows
`(0, 64, 64)`, sender link `"send"`, receiver link `"receive"`, one receiver
link-credit grant of 8, container id `"amqp-leanin-client"`; each Transfer uses
delivery-id starting at 0, a big-endian 4-octet delivery-tag, message-format 0
and `settled=false`; receiver settlement emits a receiver-role Disposition with
the decision's outcome marker. The peer attaches a sender endpoint `"receive"`
on handle 30 and a receiver endpoint `"send"` on handle 20.

## Running one scenario

Build the package library and the non-default contract target, then run one
scenario from `packages/amqp-leanin/tests/client`:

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

Use another scenario identifier with the same command. Exit status 0 means the
scenario's `Then` holds, 1 means its own assertion failed, and 2 means a setup
failure that never reached the assertion. The driver runs from `tests/client`,
so `peer.py` and the `../channel/fixtures/` paths are relative to that
directory.

## Limits

The driver never recalls an accepted native read; when a read is parked at
`close`, the episode returns without calling `Channel.close`, the parked read
settles inertly when the connection is released, and the late child outcome is
not an asserted public value. The TLS carrier's sequential pump reports
`writeNeedsRead` as a terminal mapped transport failure; no scenario asserts a
duplex write past that condition. `Client.observations` is a read-only counter
surface paired with real peer-boundary observations and never replaces them.
No scenario claims record or timing granularity for threshold flushes, and
none reads elapsed time.

On failure paths that return no client (AC10 SASL rejection, AC19/AC20 connect
deadline or stop) and after `close` returns a stored fatal failure (AC15), the
peer's `TEARDOWN`/connection-end observation is taken after the caller's
owner-lane program completes and its executor stops; the contract makes no
claim of peer EOF before executor stop.

### AC1

**A loopback exchange completes with settlement and accounting through the public client.**

**Actor:** a compiled `AmqpLeanIn.Client` caller on an owner-lane episode.

**Given:** `peer.py amqp-exchange` serves the fixed trusted certificate on
loopback; the caller configures host `localhost`, trusts the fixed CA file and
sets epoch 5. The caller sends one Data message carrying `MSG_A`; the peer
holds `MSG_B`.

**When:** the caller invokes `connect`, `send`, `accounting`, `receive` and
`close`, releasing the peer's settlement with `SETTLE` after the outbound
Transfer is parsed.

**Then:** the peer-parsed Transfer delivery-id equals the id `send` returned,
its tag equals the big-endian 4-octet encoding of that id, message-format is 0,
the Data payload equals `MSG_A`, and no non-Data section is present. Before
settlement, `accounting` lists the sent entry outstanding with that id and tag
and no outcome. The peer's settled receiver-role accepted disposition moves
the entry to `settled` with the peer-reported tag and the Value decoded from
the peer-reported accepted marker, and removes it from `outstanding`.
`receive` returns a `Received` whose Data payload equals the same-run
peer-reported inbound `MSG_B`, whose delivery-id and tag equal the peer-sent
fields, and whose epoch is 5; the peer parses the caller's settled accepted
receiver-role disposition for that inbound delivery. `close` returns the same
ledger with no invented settlement, and the peer observes the two link Detach
frames, session End and connection Close.

### AC2

**One read arm is in flight and a command neither starts nor replaces it.**

**Actor:** a compiled `AmqpLeanIn.Client` caller with the peer withholding
delivery data.

**Given:** `peer.py amqp-hold-command` grants sender credit and withholds
delivery data until `RELEASE`.

**When:** the caller connects, reads `observations` O1, sends `MSG_A`, reads
the peer-parsed Transfer and `observations` O2, sends `RELEASE`, receives the
peer delivery and reads `observations` O3.

**Then:** O1 has `inFlightReads = 1`, `maxInFlightReads = 1`,
`readStarts = 1` and `readCompletions = 0`. After the send returns and the peer
reports the Transfer, O2 still has those values: the command neither started a
second read nor completed or cancelled the parked one. After the delivery,
`receive` returns the peer-reported `MSG_B` with matching id and tag; O3 has
`readCompletions = 1`, `maxInFlightReads = 1` and `1 ≤ readStarts ≤ 2`, and the
peer-parsed Transfer and auto-settle Disposition bind the exchange.

### AC2b

**Per-link receiver drain work does not start or replace the parked read.**

**Actor:** a compiled `AmqpLeanIn.Client` caller in deferred mode.

**Given:** `peer.py amqp-hold-drain` completes the handshake, grants credit,
reports the caller's initial receiver Flow and withholds delivery data until
`RELEASE`.

**When:** the caller connects, reads observations O1, calls `drainReceiver`,
reads the peer-parsed drain Flow and observations O2, sends `RELEASE`,
receives the deferred delivery and reads observations O3.

**Then:** O1 has `inFlightReads = 1`, `maxInFlightReads = 1`,
`readStarts = 1`, `readCompletions = 0`. The peer-parsed drain Flow has the
drain flag true, delivery-count equal to the peer sender initial-delivery-count
plus received deliveries (0), link-credit equal to the granted 8 minus
received deliveries (8), and the same handle as the peer-parsed initial
receiver Flow. O2 is unchanged: no second start or cancellation occurred. The
deferred `Delivery` carries the peer-reported `MSG_D` payload, peer-sent
delivery id and tag, and configured epoch; O3 has `readCompletions = 1` and
`maxInFlightReads = 1`.

### AC3

**Concurrent callers are serialized by the owner-lane writer and bind to their ids.**

**Actor:** a compiled `AmqpLeanIn.Client` caller with two send computations
released concurrently through separate gates.

**Given:** `peer.py amqp-concurrent` grants credit and parses two Transfers.

**When:** the caller connects, releases the two gated `send` calls of `MSG_A`
and `MSG_B`, reads the peer-parsed Transfers, then calls `accounting` and
`close`.

**Then:** the returned ids are distinct and equal to `{0, 1}`. Each
peer-parsed Transfer carries an id equal to one returned id, a tag equal to
the big-endian encoding of that id, message-format 0, the complete Data
payload bound to that id, and no non-Data section; the peer order is 0 then 1,
and the two payloads appear once each. `accounting` and `close` list the two
outstanding sent entries sorted by id with exact tags and epoch, and no
invented settlement.

### AC4

**End-of-turn and before-parking flushes are observed at the peer.**

**Actor:** a compiled `AmqpLeanIn.Client` caller with the default batch
threshold 16384.

**Given:** `peer.py amqp-gated-flush` waits for the caller's 8-byte AMQP
protocol header before sending its handshake flight, reports ordered client
frame events and withholds its inbound delivery until `RELEASE`.

**When:** the caller connects, reads observations O1, sends `MSG_A`, reads the
peer events and observations O2, releases the peer, receives `MSG_B`, reads
the disposition event and observations O3, and closes.

**Then:** the peer event trace is header, Open container
`"amqp-leanin-client"`, Begin on channel 0, sender `"send"` attach, receiver
`"receive"` attach, receiver Flow, Transfer bound to the returned id/tag and
`MSG_A`, and the caller's receiver-role accepted disposition for the peer
inbound delivery. The header event precedes the peer's AMQP bytes. O1 has
`preParkFlushes ≥ 1` and `turnFlushes ≥ 1`; O2 has
`turnFlushes = O1.turnFlushes + 1` and unchanged `preParkFlushes`; O3 has
`turnFlushes = O2.turnFlushes + 1`. No elapsed time is asserted.

### AC5

**A threshold flush differs from a large threshold on identical payloads and octet counts bind to the peer.**

**Actor:** a compiled `AmqpLeanIn.Client` caller running two episodes with
`MSG_A`.

**Given:** `peer.py amqp-threshold` serves two sequential loopback connections
and parses each connection's complete ordered client frame sequence and total
application octets at the Transfer barrier.

**When:** episode E1 connects and sends with `writeBatchBytes = 0`; episode E2
connects and sends with `writeBatchBytes = 1048576`; each reads its
observations before and after the send and closes.

**Then:** both episodes show the frame sequence `header,open,begin,
attach:send,attach:receive,receiver_flow,transfer` and the same bound Transfer
fields and `MSG_A` payload, and each episode's `octetsWritten` equals that
episode's peer-reported client octets at the Transfer barrier. E1 has
`thresholdFlushes ≥ 1` after connect and one more on send. E2 has
`thresholdFlushes = 0` after connect and after send, while its `turnFlushes`
increases on send. No batch-size or timing claim is made.

### AC6

**Close returns with an in-flight read and an unsettled ledger without inventing settlement.**

**Actor:** a compiled `AmqpLeanIn.Client` caller in deferred mode.

**Given:** `peer.py amqp-close-inflight` completes the handshake, sends its
sender attach, credit Flow and one deferred `MSG_D` in that flight, then
withholds all further bytes and holds the socket open until `RELEASE`.

**When:** the caller connects, reads observations O1, receives `MSG_D`
deferred, sends `MSG_A`, reads the peer's parsed Transfer, calls `close`,
reads the peer's withheld close trace, calls a second `close`, `accounting`
and `send`, then sends `RELEASE`.

**Then:** O1 has `inFlightReads = 1`, `readStarts = 1`, `readCompletions = 0`.
`close` returns an `Accounting` whose `outstanding` has the sent entry (id 0,
tag `00000000`, epoch 9, no outcome), whose `receivedUnsettled` has the
peer-sent deferred entry (id/tag from the peer, epoch 9, no outcome), and
whose `settled` is empty. While the peer is still withholding, its parsed
client trace is exactly two Detach frames, session End and connection Close,
with zero Disposition frames and no error; the close return happened before
`RELEASE`. After `RELEASE`, the peer reports the connection end. The second
close returns an entry-by-entry identical ledger (`settled`, `outstanding` and
`receivedUnsettled` entries equal), the peer's total client octets are
unchanged and no extra frame is parsed, while `accounting` and `send` return
`Error.closed`.

### AC6c

**A caller settlement produces exactly one peer-parsed disposition on the same detector as AC6.**

**Actor:** a compiled `AmqpLeanIn.Client` caller in deferred mode.

**Given:** `peer.py amqp-close-disposition-control` sends one deferred
`MSG_D` and uses the same disposition parser as AC6.

**When:** the caller connects, takes `MSG_D` with `receiveDeferred`, calls
`accept` and then `close`.

**Then:** the peer parses exactly one client Disposition with role receiver,
`first = last = deliveryId` bound to the peer-sent id, settled true and state
equal to the declared accepted marker (descriptor 36, empty list). `close`
returns an `Accounting` with `settled`, `outstanding` and `receivedUnsettled`
all empty and no error.

### AC7

**Deferred decisions, repeat no-ops, drain and close preserve the unsettled ledger and epoch.**

**Actor:** a compiled `AmqpLeanIn.Client` caller in deferred mode with epoch 7.

**Given:** `peer.py amqp-deferred` sends four distinct deliveries `D0`–`D3`
with ids 0–3, tags `00000000`–`00000003`, and parses client dispositions.

**When:** the caller connects, takes the four deliveries, reads `accounting`
A0, calls `accept(D0)`, `release(D1)`, `reject(D2)`, calls `accept(D0)` again,
reads `accounting` A1, calls `drain` and then `send`, calls `close`, and the
peer reports counts after a `CHECK`.

**Then:** each `Delivery` binds its message Data, id, tag and epoch to the
peer report. A0 lists ids 0–3 in `receivedUnsettled` sorted by id with matched
tags/epoch and no outcome, with `settled` and `outstanding` empty. Each of the
three decisions writes exactly one receiver-role settled Disposition for its
delivery id, with state marker matching accepted, released and rejected
respectively; no disposition is written for `D3`. The repeated accept returns
ok, emits no extra octet, leaves the peer disposition count at 3, and A1 has
only `D3` unsettled with epoch and tag preserved. `drain` returns an
Accounting with `settled` and `outstanding` empty and only `D3` unsettled with
epoch and tag preserved; the subsequent `send` returns exactly `Error.closed`
and the peer parses zero Transfers (reported at the `CLOSE_HOLD` barrier);
`close` keeps `D3` unsettled with epoch 7 and empty settled/outstanding; the
peer observes Detach/End/Close and no disposition for `D3`.

### AC8

**Connection epoch identity is preserved and another episode's delivery is refused before any octet.**

**Actor:** two compiled `AmqpLeanIn.Client` callers in deferred mode with
epochs 11 and 22.

**Given:** `peer.py amqp-epoch-pair` serves two connections and sends
`MSG_EPOCH1` to client 1 and `MSG_EPOCH2` to client 2.

**When:** both clients connect and receive their deliveries, each calls
`accounting`, both cross-episode accepts are attempted (`client2.accept(D1)`
and `client1.accept(D2)`), peer counters are checked, then each client accepts
its own delivery and both close.

**Then:** each `Delivery` binds its message, id, tag and configured epoch to
its own peer's report; each client's `accounting.receivedUnsettled` entry
binds that client's peer-sent id, tag and configured epoch with `settled` and
`outstanding` empty. Both cross-episode accepts return exactly
`.protocol (amqp:illegal-state, "illegalState", message)` with condition from
the generated `illegal-state` choice; neither writes an octet or disposition
on either peer connection. The same peer disposition detector then reports
exactly one accepted receiver-role disposition bound to each delivery id for
the two own-client accepts (its parsed count is 1 per connection after those
accepts and remains 1 at connection end, with no extra disposition frame
before teardown), removing both `receivedUnsettled` entries. Both close
ledgers are empty and no cross-episode disposition appears.

### AC9

**SASL is negotiated inline over verified TLS strictly before the AMQP open.**

**Actor:** a compiled `AmqpLeanIn.Client` caller whose test `SaslHandler` uses
the pure `Client.Sasl` engine and a fixed test credential.

**Given:** `peer.py sasl-amqp-ok` offers PLAIN, parses the SASL exchange and
then runs the AMQP server side; the fixed initial response is
`\x00tester\x00fixed-secret`.

**When:** the caller connects with `Options.sasl`, then sends `MSG_A`,
receives `MSG_B` and closes.

**Then:** the peer's ordered trace is `sasl-header, sasl-mechanisms,
sasl-init, sasl-outcome, amqp-header, amqp-open`, with TLS completion reported
before the first SASL byte; the parsed `sasl-init` mechanism is PLAIN and its
initial-response bytes equal the fixed response. The exchange then binds the
Transfer id/tag/format/payload and the received message id/tag/epoch/payload,
and `close` succeeds.

### AC10

**A failing SASL handler aborts before any AMQP octet.**

**Actor:** a compiled `AmqpLeanIn.Client` caller with the test handler and a
rejecting peer.

**Given:** `peer.py sasl-amqp-reject` completes TLS, offers PLAIN, parses the
header and initiation, sends a non-success outcome and watches for further
bytes or connection end.

**When:** the caller invokes `connect` with `Options.sasl`.

**Then:** `connect` returns exactly
`.error (.authentication "PLAIN" "invalid-credentials")` and no client. The
peer trace records the SASL exchange, then reads post-outcome bytes to
connection end and reports `octets=0`, `amqp_header=0` and `amqp_open=0`; the
`amqp_header`/`amqp_open` counts come from parsing the received bytes with the
same `AMQP_HEADER` constant and `Conn.read_frame` parser that reports
`amqp-header`/`amqp-open` in AC9 and AC11. The peer observes the connection end
after the caller's program completes and its executor stops (see Limits).

### AC11

**A no-handler client sends the AMQP header first and no SASL event.**

**Actor:** a compiled `AmqpLeanIn.Client` caller with `Options.sasl := none`.

**Given:** `peer.py amqp-no-sasl` reports the first client application bytes
and the ordered event trace.

**When:** the caller connects, sends `MSG_A`, receives `MSG_B` and closes.

**Then:** the first application bytes equal `AMQP\x00\x01\x00\x00`; the trace
is exactly `amqp-header, amqp-open` with zero SASL events; the exchange binds
Transfer and received fields as in AC1; and `close` succeeds.

### AC12

**A malformed peer Flow matrix is refused with exact typed errors beside a valid control.**

**Actor:** a compiled `AmqpLeanIn.Client` caller connecting once per exchange.

**Given:** `peer.py amqp-flow-matrix` serves sequential loopback exchanges on
one listener, each with valid Open/Begin/Attaches and then one Flow variant.

**When:** the caller connects for each of ten defect variants: missing
`next-incoming-id`, missing `next-outgoing-id`, missing `incoming-window`,
missing `outgoing-window`, string `next-outgoing-id` `"64"`, string handle
`"20"`, numeric handle 99, handle unset with link fields set, receiver-route
missing `delivery-count`, and receiver-route string `link-credit` `"8"`; then
the caller connects to a valid control Flow with all session fields numeric,
`delivery-count=0`, `link-credit=8`, and closes.

**Then:** each exchange's exact peer report is required before its result is
judged. The unknown-handle variant returns
`.protocol (amqp:session:unattached-handle, "illegalState", message)`; the
other nine defect variants return
`.protocol (amqp:invalid-field, "malformed", message)` and no client. The
control returns a client and `close` succeeds. Each variant is asserted
separately and remaining variants still run after a failure.

### AC13

**A missing Begin `next-outgoing-id` is refused and a valid Begin initializes the receiver Flow.**

**Actor:** a compiled `AmqpLeanIn.Client` caller connecting once per exchange.

**Given:** `peer.py amqp-begin-matrix` serves two sequential exchanges; the
first answers the caller's Begin with `next-outgoing-id` unset, and the second
sends numeric `next-outgoing-id=7`, `incoming-window=64`, `outgoing-window=64`
and completes setup.

**When:** the caller connects on both exchanges, reads the peer-parsed Begin
and receiver Flow, and closes the second client.

**Then:** the first `connect` returns exactly
`.protocol (amqp:invalid-field, "malformed", message)` and no client. The
second returns a client, and the peer-parsed client receiver Flow's
`next-incoming-id` equals the peer-parsed Begin `next-outgoing-id` (= 7), with
both operands taken from the peer reports; `close` succeeds.

### AC14

**Malformed peer dispositions are refused before a barrier and a valid disposition is accepted.**

**Actor:** a compiled `AmqpLeanIn.Client` caller.

**Given:** `peer.py amqp-disposition-matrix` serves a fresh loopback connection
per variant plus a valid control exchange.

**When:** after the caller signals each malformed variant, the peer sends one
defective disposition and a distinct barrier delivery: receiver-role
`first=1,last=0`; unset role; unset `first`; and `last` encoded as string
`"0"`. In the control the caller sends `MSG_A`, the peer returns a valid
settled accepted disposition for the returned id and a barrier delivery, and
the caller receives and closes.

**Then:** the first variant's `receive` returns exactly
`.protocol (amqp:invalid-field, "malformed", message)` and no barrier; the
other three return exactly
`.protocol (amqp:connection:framing-error, "malformed", message)` and no
barrier. In the control, `receive` returns the peer-reported barrier payload
with matching delivery fields, and `close` reports the sent entry settled with
the peer tag and the Value decoded from the peer state marker. Each variant is
asserted separately.

### AC15

**A fatal inbound frame failure is retained through close.**

**Actor:** a compiled `AmqpLeanIn.Client` caller.

**Given:** `peer.py amqp-fatal-handle` completes positive setup, then on the
`FATAL` control sends one channel-0 Transfer naming unknown handle 99 with
fixed data.

**When:** after `connect`, the caller signals `FATAL`, calls `receive`, checks
the peer still sees the connection open before close, calls `close`, signals
`AFTER_CLOSE`, and calls `accounting`.

**Then:** `receive` returns exactly
`.protocol (amqp:session:unattached-handle, "illegalState", message)`.
`close` returns the same stored error with the same condition, reason class
and exact message; the peer's bounded read reports the connection end after
the caller's program completes and its executor stops (see Limits), and never
a timeout. `accounting` after close returns exactly `Error.closed`.

### AC16

**A peer disposition retains its outcome while unsettled and moves it to settled without loss.**

**Actor:** a compiled `AmqpLeanIn.Client` caller.

**Given:** `peer.py amqp-outcome-settlement` parses two Transfers, then sends
an unsettled accepted disposition for delivery 0 followed by barrier 1, and
later a settled disposition for delivery 0 with no state followed by barrier 2.

**When:** the caller sends `MSG_A` and `MSG_B`, calls `drain`, releases the
first peer phase, calls `receive` and `accounting`, releases the second phase,
calls `receive` and finally `close`.

**Then:** `drain` returns exactly ids 0 and 1 outstanding sorted, with tags
`00000000` and `00000001`, epoch 6, and no outcomes. After the unsettled
disposition and barrier 1, `accounting` still has both entries outstanding,
id 0 carrying the Value decoded from the peer-reported accepted marker and id
1 none. After the settled disposition and barrier 2, `close` reports id 0 in
`settled` with tag `00000000` and the retained accepted outcome, and id 1 in
`outstanding` with tag `00000001` and no outcome. Both barriers equal their
peer-reported payloads.

### AC17

**An exhausted session window refuses a send and a handle-less Flow reopen admits the next send.**

**Actor:** a compiled `AmqpLeanIn.Client` caller.

**Given:** `peer.py amqp-window-reopen` completes setup with sender credit 8
and a Flow whose session `incoming-window=0`, then sends barrier `D1`; on the
`REOPEN` control it sends a handle-less session Flow with
`incoming-window=64`, `next-incoming-id=1` and no link fields, then barrier
`D2`.

**When:** the caller connects, receives `D1`, sends `MSG_A`, signals `REOPEN`,
receives `D2`, sends `MSG_B`, closes, and the peer reports its final Transfer
count.

**Then:** `receive` returns `D1` matching the peer report; the send of `MSG_A`
returns exactly `.protocol (amqp:illegal-state, "limit", message)` and the
peer's transfer list has no Transfer for it. The handle-less Flow is accepted,
`receive` returns `D2` matching the peer report, and the send of `MSG_B`
returns an id whose Big-endian tag, format 0, Data payload `MSG_B` and no
non-Data section match the peer's one parsed Transfer; `close` succeeds. The
final peer Transfer count is 1.

### AC18

**Drain stops sends while receiver drain is idempotent and the receiver keeps receiving.**

**Actor:** a compiled `AmqpLeanIn.Client` caller in auto-settle mode with
epoch 8.

**Given:** `peer.py amqp-drain` parses the initial receiver Flow, grants
sender credit, parses the first Transfer and withholds delivery `MSG_D` until
`RELEASE`.

**When:** the caller connects, sends `MSG_A`, calls `drainReceiver` twice,
sends a second message after `drain`, calls `drain`, releases the peer,
receives `MSG_D`, and closes; the peer answers `CHECK` controls.

**Then:** the peer-parsed drain Flow has the same handle as the initial
receiver Flow, drain flag true, delivery-count equal to the peer sender
initial-delivery-count plus received deliveries (0), and link-credit 8; the
second `drainReceiver` returns ok and writes no new frame or second drain Flow.
`drain` returns an Accounting with `settled` and `receivedUnsettled` empty and
the sent entry id 0/tag `00000000`/epoch 8/outcome none outstanding, no
invented settlement; the subsequent `send` returns exactly
`Error.closed` and the peer parses no Transfer for it (Transfer count stays 1).
After the release, `receive` returns `MSG_D` matching the peer report and the
peer parses its auto-settle disposition; `close` preserves epoch 8 and the
outstanding sent entry.

### AC19

**A connect budget expires as typed `deadline` under an injected `HarnessClock`.**

**Actor:** a compiled `AmqpLeanIn.Client` caller with
`Options.clock = HarnessClock.clock` and `Options.timeout = 1000 ms`.

**Given:** `peer.py amqp-withhold-handshake` completes TLS, reads the eight
client AMQP header octets, reports `HEADER_RECEIVED`, then withholds its own
protocol header and Open.

**When:** the caller starts `connect`, waits for the peer header report,
advances the injected virtual clock past the budget, and awaits the result.

**Then:** `connect` returns exactly `.error (.transport .deadline)` matched
structurally and no client. The peer header report is the setup input that
shows the handshake read was reached; the peer's connection-end report is
observed after the caller's program completes and its executor stops (see
Limits), and no elapsed time is asserted.

### AC20

**A stop resolved during the handshake wait returns typed `cancelled` and sends no Open.**

**Actor:** a compiled `AmqpLeanIn.Client` caller with an unresolved stop task
and a `HarnessClock`.

**Given:** `peer.py amqp-withhold-handshake` reports the client's AMQP header
and withholds its own protocol header and Open.

**When:** the caller starts `connect`, waits for the peer header report,
resolves the stop task once the read has parked on the stop observer, and
awaits the result.

**Then:** `connect` returns exactly `.error (.transport .cancelled)` matched
structurally and no client. The peer trace contains the client header and zero
AMQP Open bytes after the stop, with zero extra application octets, and the
peer observes the connection end/teardown after the caller's program completes
and its executor stops (see Limits). No elapsed time is asserted and the
timeout is not the cause.
