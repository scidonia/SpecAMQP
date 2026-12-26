# Disposition contract

The client settlement and disposition layers are driven through their public
pure boundaries by the compiled Lean callers `lean/Client/Test/Settlement.lean`
and `lean/Client/Test/Transfer.lean` under `lake env lean --run`. The actor is
the compiled pure Lean contract caller; the boundary is the returned ordered
effects (`Effect.octets` and `Effect.notification`), the emitted disposition
frame parsed with `Spec.Frame.readFrame`, and the parsed `disposition.state`
delivery-state value. The observable outcome is the wiring of the frame's
`state` to the supplied condition and description, plus the old-reject
state/bytes, reported by pure test findings and exit status. Nothing here
reads a socket, a clock, a random source, or a file; the session and frame
parser run in memory.

## Running the checks

Run the pure checks through the `spec` development shell:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#spec --command bash -euc '
cd lean && LAKE_NO_CACHE=1 lake env lean --run Client/Test/Settlement.lean && \
  LAKE_NO_CACHE=1 lake env lean --run Client/Test/Transfer.lean
'
```

Exit status 0 means every check passed, 1 means a check's own assertion failed,
and a nonzero elaboration failure means the run never reached the assertions.

## Base observation

At base revision `7bacdbc1c3f73b5e5cd746eadeba9efb2ae52e0a` the
`Settlement.Request.rejectWithError` boundary does not exist:

* **Absence evidence.** `lean/Client/Settlement.lean` has `Request` constructors
  only `accept`, `release`, `reject`, and `modify`, with no `rejectWithError`,
  no `errorValue`, and no `rejectedWithErrorState`; `rejectedState` always
  emits the empty `rejected` field list. The new `Client/Test/Settlement.lean`
  names `.rejectWithError` and the rejected-with-error helpers, which have no
  declaration in the base settlement module.
* **Equivalent-exposure check.** Searching base `lean/Client` and the package
  modules for a reject-error path, a condition or description parameter on a
  settlement request, or a builder of the AMQP `error` composite finds none.
  Base `Disposition.Request.disposition` accepts an arbitrary `Value` state and
  carries it verbatim; a caller could hand-build the error composite with the
  generated descriptors there, but that is raw generic state pass-through, not
  a settlement decision boundary mapping a condition and description into a
  rejected error. It is retained as the disposition-layer affirmative control
  in DS1.
* **Detector-validity control.** On the same extracted base tree and
  `lake env lean --run` detector, (a) the unmodified base
  `lean/Client/Test/Settlement.lean` uses only the existing constructors and
  checks the empty rejected state, and (b) the base-compatible Transfer
  disposition additions use only the existing `Disposition.step` and generated
  descriptors, with no `Settlement.Request.rejectWithError`; the same
  frame/state detector parses the rejected error composite and the empty-list
  state while the Settlement `rejectWithError` boundary is absent. Absence
  evidence and detector-validity control are separate roles on the same
  detector.

### DS1

**Rejected-with-error settlement and disposition emission, with old-reject byte/state preservation.**

**Actor:** a compiled pure Lean contract caller (the `Client.Test.Settlement`
and `Client.Test.Transfer` entry points under `lake env lean --run`) driving
the public `SpecAMQP.Client.Settlement.Settlement.step` and
`SpecAMQP.Client.Disposition.Disposition.step` boundaries on an in-memory
synthetic begun session channel. No socket, peer, clock, randomness or file.

**Boundary:** the returned ordered effects (`Effect.octets` and
`Effect.notification`), the emitted disposition frame parsed with
`Spec.Frame.readFrame`, and the parsed `disposition.state` delivery-state
value.

**Given:** a settled receiver-role delivery number `71` and distinct synthetic
inputs `condition := "synthetic:rejected-condition"` and
`description := "synthetic rejection description"`; a separate delivery number
`72` for the old reject-without-error decision; and, for the disposition-layer
control, a direct `Disposition.step` request with an expected rejected-with-error
state built in the test from generated descriptors, and the same direct
disposition check with the old empty rejected state.

**When:** the caller steps
`Event.request (.rejectWithError delivery condition description)` for delivery
`71`; on a separate session steps the existing
`Event.request (.reject delivery)` for delivery `72`; and submits the direct
`Disposition.step` requests for the rejected-with-error and empty rejected
states through `Client.Test.Transfer`.

**Then:** for delivery `71`, one disposition frame is emitted on the session
channel with receiver role, `first=last=71`, `settled=true`, and its `state` is
a described `rejected` outcome whose one-item field list contains a described
`error` composite whose two-item list is exactly
`[.symbol condition, .string description]` (the optional `info` map omitted);
the error's condition and description are parsed and compared to the exact
supplied strings, not merely checked for presence in concatenated bytes; the
effects are exactly `[.octets frame, .notification (.disposed 71 71)]`. For
delivery `72`, the emitted frame's `state` is the described `rejected` outcome
with an empty field list, its octets equal the frame writer's octets for that
expected frame, and its effects are
`[.octets frame, .notification (.disposed 72 72)]` — the preservation assertion
for reject-without-error bytes and state. In the disposition-layer control, the
direct `Disposition.step` request for the rejected-with-error state emits the
same parsed state and exact writer octets, and the direct request for the old
empty rejected state emits the empty-list state and exact writer octets,
proving the detector reads the nested error composite through the generic
disposition emission path that existed at base.

**Why:** a receiver can settle a rejected delivery carrying an error condition
and description, while the existing reject without an error keeps its exact
state and wire bytes.

**Base observation:** absent at `7bacdbc1c3f73b5e5cd746eadeba9efb2ae52e0a`
as recorded under the base observation above.

## Loopback contract

The client reject-with-error and send-outcome boundaries are driven through
the public `AmqpLeanIn.Client` boundary by the compiled Lean caller
`DispositionDriver.lean`, built as `amqp-leanin-disposition-contract` and
started with one scenario identifier (`DS2`, `DS3`, `DS4a`, or `DS4b`) as its
only argument. The actor is the compiled Lean caller on an owner-lane executor
(`LeanIn.Sched.Executor LeanIn.Task.Item 256`). The independent peer is the
Python standard-library TLS server `peer.py` on loopback `127.0.0.1` with an
OS-assigned ephemeral port. The peer reads the fixed PEM fixtures
`../channel/fixtures/trusted-leaf.pem` and `trusted-leaf-key.pem` read-only
and loads the AMQP value and frame codec helpers from `../client/peer.py`
read-only. The driver connects with host `localhost`, a `HarnessClock`-backed
clock, `caFile := some "../channel/fixtures/trusted-ca.pem"`, default address
fields, and no policy environment variables. Nothing here reaches a
non-loopback address, generates a certificate, uses randomness, reads a real
clock, or asserts on elapsed time; peer socket timeouts and the host peer-line
watchdog bound only setup, teardown, and deadlock liveness.

Exit status 0 means the scenario's own assertion holds (`<ID>: pass`), 1 means
its own assertion failed (`ASSERT:`), and 2 means a setup failure that never
reached the assertion (`SETUP:`).

The peer modes are `ds2-reject-error`, `ds3-send-outcome`,
`ds4a-detach-error`, and `ds4b-connection-loss`. The peer makes no assertions;
it reports one flushed line per parsed wire event: `READY <port>`,
`OUTBOUND <delivery-id> <tag-hex> <message-format> <data-hex>
<other-section-count>` for each client Transfer, `INBOUND <delivery-id>
<tag-hex> <payload-hex>` for each peer Transfer, `CLOSE_RECEIVED conn=<n>
dispositions=<n>` when the client's Close is parsed, and `TEARDOWN
eof|closed|timeout` on connection end. A client disposition is reported as
`P1_DISPOSITION role=<role> first=<first> last=<last> settled=<settled>
state=<state> rejected_fields=<n|-> error_fields=<n|-> error_condition=<sym|->
error_description=<str|-> info=<absent|present>`; a peer-sent disposition is
reported as `DISPOSITION_SENT` with the same fields; a peer-sent Detach with
an error is reported as `DETACH_SENT handle=<handle> closed=<true|false>
error_condition=<sym|-> error_description=<str|->`. For a rejected state,
`rejected_fields` is the rejected state's field count, `error_fields` is the
described error composite's field count, and `error_condition` and
`error_description` are the parsed condition symbol and description string,
each `-` when absent; `info` reports whether the optional error info field is
present. For accepted, released, or other states the error fields report
`-`/`-`/`-`/`absent`.

`DispositionDriver.lean` and `peer.py` define the same fixed AMQP 1.0
format-0 one-Data-section payloads: `DSP_D0` (19 bytes, `(17*i+5) mod 256`),
`DSP_D1` (31 bytes, `(23*i+11) mod 256`), `DSP_A` (41 bytes,
`(29*i+7) mod 256`), `DSP_B` (67 bytes, `(37*i+19) mod 256`), `DSP_C` (23
bytes, `(13*i+3) mod 256`), and `DSP_D` (11 bytes, `(3*i+9) mod 256`). Tags
are the big-endian four-octet delivery id; message format is 0.

Run from `packages/amqp-leanin/tests/disposition` after building the package
library and the `amqp-leanin-disposition-contract` target:

```sh
env -u LD_LIBRARY_PATH -u AMQP_LEANIN_POLICY_NAME -u AMQP_LEANIN_POLICY_KEY \
  ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-disposition-contract DS2
```

The same invocation runs `DS3`, `DS4a`, and `DS4b`.

## Loopback base observation

At base revision `7bacdbc1c3f73b5e5cd746eadeba9efb2ae52e0a` the loopback
reject-with-error and send-outcome boundaries do not exist:

* **Absence evidence.** Base `lean/Client/Settlement.lean` has `Request`
  constructors only `accept`, `release`, `reject`, and `modify`; base
  `packages/amqp-leanin/AmqpLeanIn/Client.lean` declares no `rejectWithError`
  and no `sendOutcome`, base `Driver.lean` declares no
  `SettlementDecision.rejectWithError`, no `SendOutcome`, and no pending
  send-outcome state, base `Supervisor.lean` declares no `rejectWithError` or
  `sendOutcome`, and the package has no `tests/disposition` driver or peer and
  no `amqp-leanin-disposition-contract` target. `DispositionDriver.lean` names
  `Client.rejectWithError`, `Client.sendOutcome`, and
  `AmqpLeanIn.Client.SendOutcome`, which have no declaration at that revision.
* **Equivalent-exposure check.** Base `Client` and `Supervisor` expose no
  operation taking a reject error condition or description under another
  name; base `Client.reject` carries only the delivery and base settlement
  emits only the empty rejected field list. Base `Client.send` returns a
  delivery number immediately before any disposition, and base
  `Client.accounting` retains raw outcome values while
  `Supervisor.accounting.linkDetached` reports lost entries after the fact,
  but no base operation waits for or returns a per-send classification (sent,
  failed, or unknown) under any name. No equivalent boundary exists.
* **Detector-validity control.** On the same base revision, the existing
  client-contract detector (`amqp-leanin-client-contract`) exercises the base
  peer-parsed disposition and outbound-transfer fields through its deferred
  disposition scenario (`AC7`) and its send and outcome-retention scenarios
  (`AC1`, `AC16`). Those scenarios stay on the base deferred-disposition and
  outcome-settlement surfaces while the new reject-error and send-outcome
  boundaries are absent; the absent-boundary evidence and the detector-validity
  control are separate roles on the same loopback detector.

### DS2

**Rejected-with-error disposition carries condition and description at the
peer; old reject stays empty.**

**Actor:** the compiled Lean caller `DispositionDriver.lean`
(`amqp-leanin-disposition-contract DS2`) driving the public
`AmqpLeanIn.Client` boundary in `receiveMode := .deferred`, with peer mode
`ds2-reject-error`.

**Boundary:** the peer's parsed `P1_DISPOSITION` reports for the two client
Dispositions (receiver role, first and last delivery numbers, settled flag,
state, rejected state field count, error composite field count, error
condition, error description, and error info presence), the peer's disposition
count, and the caller's public `Client.receiveDeferred`,
`Client.rejectWithError`, `Client.reject`, and `Client.close` results.

**Given:** the peer completes the AMQP handshake, attaches its endpoints,
sends two unsettled inbound Transfers on its sender handle with delivery ids
0 and 1, big-endian tags `00000000` and `00000001`, and payloads `DSP_D0` and
`DSP_D1`.

**When:** the caller receives both deferred deliveries, binds each
`Delivery` message, id, tag, and epoch to the peer's `INBOUND` lines, calls
`Client.rejectWithError client d0 "synthetic:loopback-condition" "synthetic
loopback rejection"`, then calls the existing `Client.reject client d1`, and
closes.

**Then:** delivery 0's peer-parsed disposition is receiver-role, settled,
`first=last=0`, `state=rejected`, `rejected_fields=1`, `error_fields=2`,
`error_condition=sym:synthetic:loopback-condition`,
`error_description=str:synthetic loopback rejection`, and `info=absent`.
Delivery 1's peer-parsed disposition is receiver-role, settled,
`first=last=1`, `state=rejected`, `rejected_fields=0`, `error_fields=-`,
`error_condition=-`, `error_description=-`, and `info=absent`, preserving the
old reject's empty field list. The condition and description are compared to
the exact supplied values bound to delivery 0, not merely checked as tokens in
a line. The peer parses exactly two client dispositions and no disposition for
any other delivery id; the close report names connection 1 with two parsed
dispositions and the close follows the existing client close behavior.

**Why:** a receiver can reject a deferred delivery with an AMQP error
condition and description observed at the peer, while the existing reject
without an error keeps its empty rejected state.

**Base observation:** absent at `7bacdbc1c3f73b5e5cd746eadeba9efb2ae52e0a`
as recorded under the loopback base observation above.

### DS3

**sendOutcome reports sent on an accepted disposition and failed on a
rejected-disposition error, while send keeps returning the delivery number.**

**Actor:** the compiled Lean caller `DispositionDriver.lean`
(`amqp-leanin-disposition-contract DS3`) driving the public
`AmqpLeanIn.Client` boundary in the default auto-settle mode, with peer mode
`ds3-send-outcome`.

**Boundary:** the public return values of `Client.send` (delivery number
`Nat`) and `Client.sendOutcome` (`SendOutcome`), the peer-parsed `OUTBOUND`
lines for the client Transfers, the peer-sent `DISPOSITION_SENT` reports, and
the close report.

**Given:** the peer completes the handshake and grants sender credit; the
caller sends three distinct fixed payloads.

**When:** the caller calls the existing `Client.send client (dataMessage
DSP_A)` for delivery 0 and checks the returned delivery number; the peer
reports the `OUTBOUND` Transfer and sends a receiver-role settled accepted
disposition for delivery 0. The caller then calls `Client.sendOutcome client
(dataMessage DSP_B)` for delivery 1; the peer reports the Transfer and sends a
receiver-role settled accepted disposition for delivery 1. The caller then
calls `Client.sendOutcome client (dataMessage DSP_C)` for delivery 2; the
peer reports the Transfer and sends a receiver-role settled rejected
disposition whose error composite is condition symbol
`"synthetic:send-rejected"` and description string `"synthetic send
rejection"`. The caller awaits both outcomes and closes.

**Then:** the existing `Client.send` returns delivery number 0, bound to peer
`OUTBOUND` delivery id 0, tag `00000000`, format 0, payload `DSP_A`, and zero
other sections. The first `Client.sendOutcome` returns `.ok .sent` for
delivery 1, bound to peer `OUTBOUND` id 1, tag `00000001`, format 0,
payload `DSP_B`, zero other sections, and the peer-parsed receiver-role
settled accepted disposition for `first=last=1`. The second
`Client.sendOutcome` returns `.ok (.failed (some "synthetic:send-rejected")
(some "synthetic send rejection"))` for delivery 2, bound to peer `OUTBOUND`
id 2, tag `00000002`, format 0, payload `DSP_C`, zero other sections, and the
peer-parsed receiver-role settled rejected disposition for `first=last=2` with
`rejected_fields=1`, `error_fields=2`,
`error_condition=sym:synthetic:send-rejected`,
`error_description=str:synthetic send rejection`, and `info=absent`. The
peer reports exactly three `OUTBOUND` Transfers and three `DISPOSITION_SENT`
reports including the accepted control and the rejected error fields, no
extra frames or dispositions, zero client dispositions, and the caller closes
cleanly.

**Why:** a sender can wait for a single send's classified outcome, getting
sent on an accepted disposition and failed with the peer's condition and
description on a rejected disposition, while the delivery-number `send`
remains available.

**Base observation:** absent at `7bacdbc1c3f73b5e5cd746eadeba9efb2ae52e0a`
as recorded under the loopback base observation above.

### DS4a

**sendOutcome reports failed with the peer's condition and description on a
sender-link detach error.**

**Actor:** the compiled Lean caller `DispositionDriver.lean`
(`amqp-leanin-disposition-contract DS4a`) driving the public
`AmqpLeanIn.Client` boundary in the default auto-settle mode, with peer mode
`ds4a-detach-error`.

**Boundary:** the `Client.sendOutcome` return value, the peer-parsed
`OUTBOUND` Transfer, the peer's `DETACH_SENT` report with its parsed handle,
closed flag, error condition, and error description, the close report, and
the absence of any peer disposition for the transfer.

**Given:** the peer completes the handshake and grants sender credit; the
caller sends payload `DSP_D` through `Client.sendOutcome`.

**When:** the caller connects and calls `Client.sendOutcome client
(dataMessage DSP_D)` for delivery 0. The peer reads and reports the outbound
Transfer, sends no disposition for it, then sends a Detach on its endpoint for
the client's sender link (`"send"` endpoint, peer receiver handle 20) with
`closed=true` and an error composite carrying condition symbol
`"synthetic:detach-condition"` and description string `"synthetic detach
description"`. The caller awaits `sendOutcome` and closes.

**Then:** `Client.sendOutcome` returns `.ok (.failed (some
"synthetic:detach-condition") (some "synthetic detach description"))`, bound
to the peer's `DETACH_SENT` error fields. The peer reports exactly one
`OUTBOUND` Transfer for delivery id 0, tag `00000000`, format 0, payload
`DSP_D`, and zero other sections; one `DETACH_SENT` with handle 20,
`closed=true`, `error_condition=sym:synthetic:detach-condition`, and
`error_description=str:synthetic detach description`; zero client
dispositions for the delivery; and a close report naming connection 1 with
zero parsed client dispositions. There is no hang and no protocol error
returned to the caller before the outcome; an accepted-disposition control is
covered by DS3's sent outcome on the same outcome detector.

**Why:** a sender awaiting a send outcome sees the sender link's detach error
as a failed outcome carrying the wire condition and description, rather than
waiting forever for a disposition or losing the classification.

**Base observation:** absent at `7bacdbc1c3f73b5e5cd746eadeba9efb2ae52e0a`
as recorded under the loopback base observation above.

### DS4b

**sendOutcome reports unknown on connection loss before a disposition.**

**Actor:** the compiled Lean caller `DispositionDriver.lean`
(`amqp-leanin-disposition-contract DS4b`) driving the public
`AmqpLeanIn.Client` boundary in the default auto-settle mode, with peer mode
`ds4b-connection-loss`.

**Boundary:** the `Client.sendOutcome` return value, the peer-parsed
`OUTBOUND` Transfer, the peer's `TEARDOWN eof` report, the absence of any
peer disposition for the transfer, the caller's `Client.close` returning, and
bounded liveness (no elapsed-time assertion; peer and socket timeouts only
bound setup, teardown, and deadlock liveness).

**Given:** the peer completes the handshake and grants sender credit; the
caller sends payload `DSP_D` through `Client.sendOutcome`.

**When:** the caller connects and calls `Client.sendOutcome client
(dataMessage DSP_D)` for delivery 0. The peer reads and reports the outbound
Transfer, sends no disposition, then closes the connection abruptly without an
AMQP Close or a disposition (TLS/TCP EOF) and reports `TEARDOWN eof`. The
caller awaits `sendOutcome`, observes its result, and then calls
`Client.close`, captured as returning the stored connection failure or
accounting without hanging.

**Then:** `Client.sendOutcome` returns `.ok .unknown`; it is not `.ok .sent`,
not `.ok (.failed ...)`, and not a thrown error before the outcome. The peer
reports exactly one `OUTBOUND` Transfer for delivery id 0, tag `00000000`,
format 0, payload `DSP_D`, and zero other sections, sends no disposition for
the transfer, and reports `TEARDOWN eof`. The call returns within the peer
and socket liveness bounds with no hang, and `Client.close` returns. An
accepted-disposition control (DS3) on the same outcome detector returns
`.sent`, and a rejected-disposition or detach control (DS3 or DS4a) returns
`.failed`, distinguishing unknown from sent and failed.

**Why:** a sender awaiting an outcome of an unsettled transfer whose
connection is lost before any disposition learns that the outcome is unknown
rather than sent or failed.

**Base observation:** absent at `7bacdbc1c3f73b5e5cd746eadeba9efb2ae52e0a`
as recorded under the loopback base observation above.

## Handler disposition loopback contract

The handler disposition decisions and handler fault outcomes are driven
through the public `AmqpLeanIn.Host` boundary by the compiled Lean caller
`DispositionDriver.lean`, built as `amqp-leanin-disposition-contract` and
started with one scenario identifier (`DS5`, `DS6a`, or `DS6b`) as its only
argument. The actor is the compiled Lean caller owning one configured source
`A` over the independent loopback peer `peer.py`. The driver sets `Host`
`Options` with `caFile := some "../channel/fixtures/trusted-ca.pem"`,
`concurrency := 1`, and `drainDeadline := none`, with one source
`name := "A"`, `host := "localhost"`, an OS-assigned peer port, and an
injected `HarnessClock`; no policy environment variables are set. Nothing here
reaches a non-loopback address, generates a certificate, uses randomness,
reads a real clock, or asserts on elapsed time; peer socket timeouts and the
host peer-line watchdog bound only setup, teardown, and deadlock liveness.

The peer modes are `ds5-handler-disposition`, `ds6a-typed-fault`, and
`ds6b-raw-fault`. The peer makes no assertions and reports the same
`READY`, `INBOUND`, `OUTBOUND`, `P1_DISPOSITION`, `CLOSE_RECEIVED`, and
`TEARDOWN` lines defined above. The fixed payloads match the driver:
`DSP_H0` (19 bytes, `(17*i+5) mod 256`, accept control), `DSP_H1` (31 bytes,
`(23*i+11) mod 256`, release decision or typed fault), and `DSP_H2` (23 bytes,
`(13*i+3) mod 256`, reject decision or raw fault). Host receiver credit is
one: the peer sends the control or previous delivery, reads and reports its
`P1_DISPOSITION`, and only then sends the next delivery. The driver reads peer
lines and asserts the disposition fields; the peer only reports wire events.

### DS5

**Handler accept, release and reject(condition, description) decisions
produce matching peer dispositions.**

**Actor:** the compiled Lean caller `DispositionDriver.lean`
(`amqp-leanin-disposition-contract DS5`) driving the public
`AmqpLeanIn.Host` boundary with one source `A`, peer mode
`ds5-handler-disposition`.

**Boundary:** peer `P1_DISPOSITION` lines (role, first and last delivery
numbers, settled flag, state, rejected state field count, error composite
field count, error condition, error description, and info presence), peer
`INBOUND` lines, `CLOSE_RECEIVED` counts, handler message records, and
`Host.accounting` and `Host.close` results.

**Given:** the peer completes the handshake and, for delivery ids 0, 1, and
2, sends the fixed payloads `DSP_H0`, `DSP_H1`, and `DSP_H2` with big-endian
tags `00000000`, `00000001`, and `00000002`, waiting for each parsed client
disposition before sending the next. The handler records each exact received
message and payload and returns `.accept` for `DSP_H0`, `.release` for
`DSP_H1`, and `.reject "synthetic:handler-condition" "synthetic handler
rejection"` for `DSP_H2`.

**When:** the caller starts the host, reads each peer `INBOUND` and
`P1_DISPOSITION` line in delivery order, reads the handler records, waits for
the settled accounting row, closes the host, and reads `CLOSE_RECEIVED`.

**Then:** delivery 0's disposition is receiver-role, settled,
`first=last=0`, `state=accepted`, with rejected and error fields `-` and
`info=absent`; delivery 1's disposition is receiver-role, settled,
`first=last=1`, `state=released`, with rejected and error fields `-` and
`info=absent`; delivery 2's disposition is receiver-role, settled,
`first=last=2`, `state=rejected`, `rejected_fields=1`, `error_fields=2`,
`error_condition=sym:synthetic:handler-condition`,
`error_description=str:synthetic handler rejection`, and `info=absent`. The
handler records the exact messages and payloads `DSP_H0`, `DSP_H1`, and
`DSP_H2` in that order; the peer reports exactly three `INBOUND` transfers;
close rows are `["A"]`; row A's `settled`, `outstanding`, and
`receivedUnsettled` ledgers are empty after settlement; and `CLOSE_RECEIVED`
names connection 1 with exactly three dispositions and no extra disposition.

**Why:** a handler chooses accept, release, or reject with an AMQP error
condition and description, and the library emits exactly that disposition to
the peer.

**Base observation:** the handler-returned disposition boundary is absent at
`7bacdbc1c3f73b5e5cd746eadeba9efb2ae52e0a` as recorded under the handler
disposition loopback base observation below.

### DS6a

**Typed handler fault leaves the delivery released or unsettled, never
accepted or rejected.**

**Actor:** the compiled Lean caller `DispositionDriver.lean`
(`amqp-leanin-disposition-contract DS6a`) driving the public
`AmqpLeanIn.Host` boundary with one source `A`, peer mode
`ds6a-typed-fault`.

**Boundary:** peer `P1_DISPOSITION` lines, `CLOSE_RECEIVED` disposition count,
handler message records, `Host.close` result, and absence of any
accepted or rejected disposition for the fault delivery.

**Given:** the peer completes the handshake and sends control delivery 0
(`DSP_H0`), waits for its disposition, then sends fault delivery 1 (`DSP_H1`),
and reads frames until the client's Close. The handler records each exact
received message and payload; it returns `.accept` for `DSP_H0` and throws
the typed `Client.Error.config` exactly once for `DSP_H1`.

**When:** the caller starts the host, reads the peer `INBOUND` and accepted
control disposition, awaits the fault handler record, captures `Host.close`,
and reads peer lines through `CLOSE_RECEIVED`.

**Then:** delivery 0 has exactly one receiver-role settled accepted
disposition bound to `first=last=0`; delivery 1 has either no disposition or
exactly one receiver-role settled `released` disposition bound to
`first=last=1`, never accepted and never rejected; `CLOSE_RECEIVED conn=1`
reports one disposition when the fault delivery had none (the control only)
or two when it had the released disposition (control plus fault), never more;
the handler records the exact messages and payloads `DSP_H0` and `DSP_H1` and
the typed `Client.Error.config` throw count is exactly one. The close result
is captured without requiring `.ok`; peer lines are read under the host
peer-line watchdog.

**Why:** a typed handler fault settles the delivery safely as released or
leaves it unsettled, rather than accepting it or auto-rejecting it.

**Base observation:** the fault-to-disposition boundary exists at
`7bacdbc1c3f73b5e5cd746eadeba9efb2ae52e0a` through the base Host API, where
`Options.failureDisposition := .reject` auto-rejects a handler fault and base
handlers return Unit. Base `Service.Disposition` and the handler-returned
disposition API are absent. Base `SV3` and `SV5` are the accepted and released
disposition detector controls on the same base tree.

### DS6b

**Raw handler fault leaves the delivery released or unsettled, never
accepted or rejected.**

**Actor:** the compiled Lean caller `DispositionDriver.lean`
(`amqp-leanin-disposition-contract DS6b`) driving the public
`AmqpLeanIn.Host` boundary with one source `A`, peer mode `ds6b-raw-fault`.

**Boundary:** peer `P1_DISPOSITION` lines, `CLOSE_RECEIVED` disposition count,
handler message records, `Host.close` result, and absence of any accepted or
rejected disposition for the fault delivery.

**Given:** the peer completes the handshake and sends control delivery 0
(`DSP_H0`), waits for its disposition, then sends fault delivery 1 (`DSP_H2`),
and reads frames until the client's Close. The handler records each exact
received message and payload; it returns `.accept` for `DSP_H0` and for
`DSP_H2` returns a public `LeanIn.Task.EAsync` step that raises a raw
`IO.Error` exception, which escapes the handler body and is caught by the
host's handler fault path, without using a typed `Client.Error` or any unsafe
or private mechanism.

**When:** the caller starts the host, reads the peer `INBOUND` and accepted
control disposition, awaits the fault handler record, captures `Host.close`,
and reads peer lines through `CLOSE_RECEIVED`.

**Then:** delivery 0 has exactly one receiver-role settled accepted
disposition bound to `first=last=0`; delivery 1 has either no disposition or
exactly one receiver-role settled `released` disposition bound to
`first=last=1`, never accepted and never rejected; `CLOSE_RECEIVED conn=1`
reports one disposition when the fault delivery had none or two when it had
the released disposition, never more; the handler records the exact messages
and payloads `DSP_H0` and `DSP_H2` with the raw fault path executed once and
no typed throw. The close result is captured without requiring `.ok`; peer
lines are read under the host peer-line watchdog.

**Why:** a raw exception escaping a handler is treated as a fault that
releases or leaves the delivery unsettled, rather than accepting it,
auto-rejecting it, or crashing the host.

**Base observation:** the fault-to-disposition boundary exists at
`7bacdbc1c3f73b5e5cd746eadeba9efb2ae52e0a` through the base Host API, where
base `Handler` returns `EAsync Client.Error Unit`, a raw `IO.Error` escaping
a handler becomes a handler failure, and `Options.failureDisposition :=
.reject` auto-rejects a handler fault. Base `Service.Disposition` and the
handler-returned disposition API are absent. Base `SV3` and `SV5` are the
accepted and released disposition detector controls on the same base tree.

## Handler disposition loopback base observation

At base revision `7bacdbc1c3f73b5e5cd746eadeba9efb2ae52e0a` the
handler-returned disposition boundary does not exist:

* **Absence evidence.** Base `packages/amqp-leanin/AmqpLeanIn/Service.lean`
  declares no `Disposition` type and its `Handler` returns
  `EAsync Client.Error Unit`; base `Host.lean` maps handler success only to
  accepted settlement and handler failure to `Options.failureDisposition`
  (`.release` or `.reject`) with no condition or description; base
  `Client.rejectWithError` and `Supervisor.rejectWithError` are absent; base
  has no handler-returned disposition boundary and no `DS5`, `DS6a`, or
  `DS6b` scenario.
* **Equivalent-exposure check.** Base exposes no handler-returned accept,
  release, or reject-with-error decision under another name; handler success
  can only accept, handler failure follows the host policy without a
  condition or description, and no handler-selected reject error exists at
  the `AmqpLeanIn.Host` boundary. The base policy `release`/`reject` is a
  host-level failure policy, not a handler decision, and its `.reject` path
  auto-rejects faults.
* **Detector-validity control.** On the same base tree, the existing base
  service scenarios `SV3` (accepted disposition and Flow) and `SV5` (release
  policy disposition) are the peer-parsed disposition detector controls.
  Base `Options.failureDisposition := .reject` auto-rejects a handler fault.
