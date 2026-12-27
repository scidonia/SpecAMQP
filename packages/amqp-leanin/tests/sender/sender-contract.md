# Sender-only connection contracts

The compiled driver `SenderDriver.lean` (Lake target
`amqp-leanin-sender-contract`, root module `SenderDriver`) drives the public
`senderOnly` boundary of `AmqpLeanIn.Client`, `AmqpLeanIn.Supervisor`,
`AmqpLeanIn.Service`, and `AmqpLeanIn.Host` against the independent loopback
peer `peer.py`. Every scenario runs one process with the scenario identifier as
its single argument. Exit status `0` means the scenario's own assertions hold
(driver prints `<ID>: pass`), `1` means its own assertion failed (driver prints
`ASSERT: <relation>`), and `2` means a setup failure before the assertion
(driver prints `SETUP: <reason>`).

`AmqpLeanIn.Client.Options.senderOnly := true` attaches only the sender link
`"send"`, emits no receiver credit Flow, refuses a peer sender attach for the
receiver link, and detaches only the sender link on close. The option reaches
`AmqpLeanIn.Supervisor.Options.senderOnly` (which retains only the sender link
on every epoch) and `AmqpLeanIn.Service.Source.senderOnly` (which a host
passes to the source supervisor). With the default `senderOnly := false`, both
logical links attach, receiver credit is granted as before, and both links
detach on close.

## Peer, modes, and report lines

`peer.py` is an independent Python standard-library loopback TLS server. It
binds `127.0.0.1` port `0`, prints `READY <port>`, serves the fixed certificate
and key fixtures `../channel/fixtures/trusted-leaf.pem`,
`../channel/fixtures/trusted-leaf-key.pem`, and reads the CA fixture
`../channel/fixtures/trusted-ca.pem` read-only. It loads the AMQP value and
frame codec read-only from `../client/peer.py` with bytecode writing disabled.
Nothing here reaches a non-loopback address, generates a certificate, uses
randomness, or asserts on elapsed time; socket timeouts only bound accept,
setup, and liveness.

Peer modes and their connection scripts:

- `se1` — connection 1 is a sender-only Service Bus-profile client connection
  with the SASL Service Bus mechanism list and PLAIN exchange; connections 2
  and later are default two-link control connections.
- `se2` — connections 1 and 2 are sender-only supervisor epochs; connections 3
  and later are default two-link control connections.
- `se3` — connection 1 is the default host source and connection 2 is the
  sender-only host source; the caller pairs them by the parsed OPEN hostname.

The peer reports one flushed line per parsed wire event. It makes no
assertions:

- `READY <port>`
- `MECHANISMS conn=<n> list=MSSBCBS,PLAIN,ANONYMOUS,EXTERNAL`
- `SASL_INIT conn=<n> mechanism=<name> len=<n>` (never credential bytes)
- `AUTH_ACCEPTED conn=<n>`, `AUTH_REFUSED conn=<n>`
- `OPEN conn=<n> container-id=<value> hostname=<value>`
- `ATTACH conn=<n> name=<value> handle=<int> role=<true|false>
  source=<value> target=<value>` (client Attach in arrival order; `false` =
  sender, `true` = receiver)
- `CREDIT_SENT conn=<n> handle=<int> link-credit=<int>`
- `CONNECT conn=<n>`
- `CLIENT_FLOW conn=<n> handle=<int> delivery-count=<int>
  link-credit=<int> drain=<true|false|->` (client Flow frames)
- `OUTBOUND conn=<n> id=<int> tag=<hex> format=<int> sections=<int>
  section-types=<comma-list> message-id=<value> content-type=<value>
  app=<none|key:value|...> data-count=<int> data=<hex>`
- `DISPOSITION_SENT conn=<n> role=receiver first=<int> last=<int>
  settled=<true> state=<marker>`
- `CLIENT_DISPOSITION conn=<n> role=<sender|receiver> first=<int> last=<int>
  settled=<true|false> state=<marker>`
- `FRAME conn=<n> <performative>`
- `RESET_DONE conn=<n>`
- `CLOSED conn=<n>`

A `<value>` token is `absent` when the field list stops before that index,
`null` for AMQP null, `bool.true`/`bool.false`, `int.<n>`, `str.<hex>`,
`sym.<hex>`, `bin.<hex>`, `list.<n>[...]`, `map.<n>{...}`, or
`described.<descriptor>(<body>)`. A described target terminus with one string
address appears as `described.int.<descriptor>(list.1[str.<hex>])`. The
application-properties token is `none` for an empty map, else `key:value`
pairs separated by `|`. Peer standard input accepts `RESET`, which drops the
active connections, each reporting `RESET_DONE conn=<n>`.

## Fixed synthetic values and fixtures

The driver and peer use only synthetic values:

- SE1 message: string `message-id` `b6-message-0001`, symbol `content-type`
  `application/json`, application properties `str-key` = string
  `synthetic-string`, `u32-key` = uint `7`, `bool-key` = boolean `true`, and
  one data section carrying the UTF-8 bytes of `{"b6":"synthetic"}`.
- SE1 addressing: `openHostname` `b6-synthetic-host.example`, `senderTarget`
  `b6-synthetic-entity`, default control `openHostname`
  `b6-control-host.example`.
- SE1 credentials: synthetic environment values
  `AMQP_LEANIN_POLICY_NAME=B6-SYNTHETIC` and
  `AMQP_LEANIN_POLICY_KEY=B6-SYNTHETIC-KEY`, carried by the
  `AmqpLeanIn.Auth.handlerWith SpecAMQP.Client.Profile.ServiceBus.serviceBus`
  handler.
- SE2 message: one data section carrying the UTF-8 bytes of
  `b6-synthetic-se2`.
- SE3 addressing: source A `openHostname` `b6-source-a.example` and
  `senderTarget` `b6-entity-a`; source B `openHostname`
  `b6-source-b.example` and `senderTarget` `b6-entity-b`.

Certificate fixtures are read from `../channel/fixtures/`:
`trusted-ca.pem` by the driver's options and `trusted-leaf.pem` /
`trusted-leaf-key.pem` (with `trusted-ca.pem`) by the peer.

## Base observation at 314c92c662ae417261168dbf04cfe7fb7efc0932

The sender-only boundary does not exist at base
`314c92c662ae417261168dbf04cfe7fb7efc0932` under any name; each of SE1, SE2,
and SE3 is a `new surface` at that revision, with no pre-change assertion
observation. Three roles are recorded separately:

- **Absence evidence.** `git grep -n 'senderOnly'
  314c92c662ae417261168dbf04cfe7fb7efc0932 -- packages/amqp-leanin` returns no
  matches. In base `packages/amqp-leanin/AmqpLeanIn/Driver.lean`, `structure
  Options` (lines 130–170) has no `senderOnly` field;
  `advanceHandshakeOnce` (lines 1466–1492) unconditionally attaches
  `sendLinkName` then `receiveLinkName`; `readyForOpen` (lines 1508–1515)
  requires both the sender and receiver link handles and
  `receiverInitialCount.isSome`; `handleAttach` (line 839) always calls
  `sendReceiverFlow` on the peer sender attach for `"receive"`; `handleClose`
  (lines 1678–1722) always detaches the sender then the receiver link. In base
  `Supervisor.lean`, `structure Options` (lines 77–100) has no sender-only
  field; base `Service.lean` `structure Source` (lines 65–89) has no
  sender-only field; base `Host.lean` `supOptionsFor` (lines 430–442) has no
  sender-only field and imports none from a source. Base
  `packages/amqp-leanin/lakefile.lean` (targets at lines 100–202) declares the
  channel, client, auth, supervisor, service, addressing, message,
  disposition, rabbitmq, and servicebus targets but no
  `amqp-leanin-sender-contract` target, and base `packages/amqp-leanin/tests`
  has no `sender` directory. `SenderDriver.lean` names
  `Options.senderOnly` and `Service.Source.senderOnly`, absent at base.
- **Equivalent-exposure check.** No base option, field, or operation named or
  unnamed suppresses receiver link attach or receiver credit. Base
  `Driver.Options` (lines 130–170) exposes only `receiveMode`,
  `receiverCreditWindow`, `closeNotify`, the addressing fields, and SASL;
  `receiverCreditWindow` (line 151) changes only the credit window value and
  replenishment (`sendReceiverFlow` lines 746–753, `settleReceiverCredit`
  lines 758–782) and cannot suppress attach or Flow; `receiveMode` (line 140)
  changes only settlement handling (auto-settle versus deferred, line 950).
  Base `handleAttach` and `readyForOpen` make the receiver attach and initial
  Flow unconditional for every connection, base `handleClose` detaches both
  links, base `Supervisor.retainedLinkTable`/reattach holds the fixed two-link
  table, and base `Host.supOptionsFor` (line 436) fixes
  `receiverCreditWindow := some 1`; no existing supervisor drain or client
  option exposes a sender-only boundary under another name.
- **Detector-validity control.** The same loopback TLS peer detector is shown
  by byte-pinned base contract definitions and parsers that detect receiver
  attach, receiver credit Flow, and transfer fields, and run green at base
  (separate from the absence search, not evidence of absence):
  - `packages/amqp-leanin/tests/addressing/addressing-contract.md` blob
    `6a129df885c2159f1c58e80c6063f714e37a1a76`, AD1 (lines 32–42) and AD5
    (lines 76–90): peer-parsed open hostname and sender/receiver attach
    roles/terminuses, and host multi-source connections with sender-before-
    receiver attach order; `packages/amqp-leanin/tests/addressing/peer.py`
    blob `22d8940b6a4f33fda21db8df5f7be51a1c62b679`, `report_open` (lines
    125–129) and `report_attach` (lines 132–143).
  - `packages/amqp-leanin/tests/client/client-contract.md` blob
    `ad354d468b4972ece40da137a605b10c70b44bb3`, AC1 (lines 121–145):
    peer-parsed Transfer delivery-id/tag/format/data of a received/decoded
    message and receiver-role accepted disposition; AC2b/AC18 bind parsed
    receiver Flow records; `packages/amqp-leanin/tests/client/peer.py` blob
    `0d9b12a567009c4e87b8f7f8ac606824f3c302ae`, `amqp_handshake` (lines
    854–884, reading two client Attach frames), `report_flow` (lines
    738–751), and `report_transfer` (lines 677–699).
  - `packages/amqp-leanin/tests/supervisor/supervisor-contract.md` blob
    `0814baafe588d0a8fd8df089e91141bddd6a82f1`, SC4 (lines 197–216):
    two-link attach order sender `"send"` then receiver `"receive"` on every
    epoch; `packages/amqp-leanin/tests/supervisor/peer.py` blob
    `ffcd35e7f92d4e5c645dcaf2d6cb98b6d3a0db12` (lines 381–398, parsing two
    client Attach frames and reporting `CREDIT_SENT`).
  - `packages/amqp-leanin/tests/service/service-contract.md` blob
    `d8d8205944e165bae19049b692edc10aa6a0d456`, SV1 (lines 214–244) for host
    multi-source connections, and
    `packages/amqp-leanin/tests/service/peer.py` blob
    `bdd4cde3bb2e12209259b49be0df4e9b7e387af4`, `_handshake` (lines
    404–430, reading two client Attach frames) and `_report_flow` (lines
    488–499, reporting parsed `FLOW_SENT`); cross-referenced by addressing
    AD5.

## Running one scenario

Build the package library and the non-default contract target, then run one
scenario from `packages/amqp-leanin/tests/sender`:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline --no-update-lock-file .#leanin --command bash -euc '
  cd packages/amqp-leanin
  LAKE_NO_CACHE=1 lake build
  LAKE_NO_CACHE=1 lake build amqp-leanin-sender-contract
'
```

Run SE1 with the synthetic environment values:

```sh
cd packages/amqp-leanin/tests/sender
env -u LD_LIBRARY_PATH AMQP_LEANIN_POLICY_NAME=B6-SYNTHETIC \
  AMQP_LEANIN_POLICY_KEY=B6-SYNTHETIC-KEY \
  ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-sender-contract SE1
```

Run SE2 or SE3 with both policy variables unset:

```sh
cd packages/amqp-leanin/tests/sender
env -u LD_LIBRARY_PATH -u AMQP_LEANIN_POLICY_NAME -u AMQP_LEANIN_POLICY_KEY \
  ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-sender-contract SE2
env -u LD_LIBRARY_PATH -u AMQP_LEANIN_POLICY_NAME -u AMQP_LEANIN_POLICY_KEY \
  ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-sender-contract SE3
```

The driver runs from `tests/sender`, so `peer.py` and the
`../channel/fixtures/` paths are relative to that directory. Exit status `0`
means the scenario's `Then` holds, `1` means its own assertion failed, and `2`
means a setup failure that never reached the assertion.

## SE1

**A sender-only Service Bus-profile client publishes without a receiver link or receiver credit while default connections keep both.**

**Actor:** a compiled `AmqpLeanIn.Client` caller (`amqp-leanin-sender-contract SE1`) on an owner-lane executor.

**Boundary:** public `AmqpLeanIn.Client` (`connect`, `sendOutcome`, `close`) and the peer-parsed wire events (`SASL`, `OPEN`, `ATTACH`, client `CLIENT_FLOW`, `OUTBOUND` message sections, peer `DISPOSITION_SENT`), plus the default-options control connection's wire events.

**Given:** `peer.py se1` offers the Service Bus mechanism list `MSSBCBS,PLAIN,ANONYMOUS,EXTERNAL` and drives the SASL and AMQP handshake. The caller configures `senderOnly := true`, `caFile := some "../channel/fixtures/trusted-ca.pem"`, `sasl := some (AmqpLeanIn.Auth.handlerWith SpecAMQP.Client.Profile.ServiceBus.serviceBus)`, synthetic environment variables `AMQP_LEANIN_POLICY_NAME=B6-SYNTHETIC` and `AMQP_LEANIN_POLICY_KEY=B6-SYNTHETIC-KEY`, `openHostname := some "b6-synthetic-host.example"`, and `senderTarget := some "b6-synthetic-entity"`. The message carries a properties section with string `message-id` `b6-message-0001` and symbol `content-type` `application/json` (nulls in the preceding fields), an application-properties map of primitive values (`str-key` string `synthetic-string`, `u32-key` uint `7`, `bool-key` boolean `true`), and one data section with the UTF-8 bytes of `{"b6":"synthetic"}`. The peer attaches its receiver endpoint for the caller's `"send"` link and sends a Flow granting sender credit; on the transfer it sends a receiver-role settled accepted disposition.

**When:** the caller connects sender-only, calls `sendOutcome` with the message, and closes. In the same scenario run (same peer process, second connection) the caller also runs a default-options control client connection (`senderOnly` false/unset, default receiver credit window, no SASL) and closes it.

**Then:** on the sender-only connection the peer reports the SASL PLAIN exchange accepted with no credential or key bytes rendered; `OPEN` carries container-id `amqp-leanin-client` and a non-empty hostname equal to the configured `b6-synthetic-host.example`; exactly one client `ATTACH` appears, name `"send"`, sender role `false`, with target terminus composite whose address equals the configured entity `b6-synthetic-entity`; no client `ATTACH` has receiver role or name `"receive"`; zero client-sent `CLIENT_FLOW` frames appear on this connection; the `OUTBOUND` transfer has message format `0` and parsed message sections bound to the exact configured values: properties `message-id` a string with exact text `b6-message-0001`, `content-type` a symbol with exact text `application/json`, application-properties primitive entries bound key by key with their exact primitive constructors and values, one data section with the exact UTF-8 bytes of `{"b6":"synthetic"}`, and no other sections; the peer's accepted disposition is receiver-role, settled, accepted and bound to the transfer delivery; `sendOutcome` returns `.sent`; `close` completes. On the default-options control connection the peer reports both client `ATTACH` frames (`"send"` sender role and `"receive"` receiver role) and the client receiver credit `CLIENT_FLOW` (default grant `8` on the receiver attach handle), proving the same peer detector sees receiver attach and receiver credit when present.

**Relational bindings:** `OPEN` container-id and hostname tokens equal the derived `str.<hex>` tokens of `amqp-leanin-client` and the configured hostname; `ATTACH` name/role tokens equal `"send"`/`false` and its target token equals the described `target` composite over the configured entity address; the sender-only connection's complete line sequence through `CLOSED` is `MECHANISMS`, `SASL_INIT`, `AUTH_ACCEPTED`, `OPEN`, `ATTACH`, `CREDIT_SENT`, `CONNECT`, `OUTBOUND`, `DISPOSITION_SENT`, `CLOSED`, so a second `ATTACH`, any receiver-role attach, or any `CLIENT_FLOW` fails the line relation; `OUTBOUND` tag equals the big-endian 32-bit encoding of its delivery id, format is `0`, sections is `3` with section types exactly `properties,application-properties,data`, message-id/content-type/app tokens compare against the configured message's typed tokens, and the decoded data bytes equal the configured payload; `DISPOSITION_SENT` first and last equal the `OUTBOUND` delivery id and state equals the accepted descriptor marker; `sendOutcome` `.sent` binds to that accepted disposition; the control connection's `CLIENT_FLOW` handle equals the receiver `ATTACH` handle and link-credit equals `8` with no drain flag.

**Why:** a publish-only Service Bus caller must publish without attaching a receiver link or granting receiver credit that could consume messages, while default connections stay unchanged.

**Peer mode:** `se1`.

**Base observation:** new surface at `314c92c662ae417261168dbf04cfe7fb7efc0932`; see the base observation above.

## SE2

**A sender-only supervisor reconnects and publishes without a receiver link or receiver credit while default supervisor connections keep both.**

**Actor:** a compiled `AmqpLeanIn.Supervisor` caller (`amqp-leanin-sender-contract SE2`) on an owner-lane executor with an injected `HarnessClock`.

**Boundary:** public `AmqpLeanIn.Supervisor` (`connect`, `sendOutcome`, `close`) and peer-parsed wire events per connection/epoch (`OPEN`, `ATTACH`, `CLIENT_FLOW`, `OUTBOUND`, `DISPOSITION_SENT`), plus the injected `HarnessClock` retry advance and the default-options control connection's events.

**Given:** `peer.py se2` accepts connections, completes the AMQP handshake with its receiver attach for the caller's `"send"` link and a sender credit Flow, parses caller attaches/flows/transfers, and drops the active connection on stdin `RESET`. The sender-only supervisor options set `senderOnly := true`, the injected `HarnessClock`, `caFile := some "../channel/fixtures/trusted-ca.pem"`, and no SASL. The default-options control supervisor (`senderOnly` false/unset) connects in the same run on the same peer.

**When:** the sender-only supervisor connects (epoch 1); the caller drops the peer connection with `RESET`, waits for the supervisor retry timer to be armed, issues a `sendOutcome` while reconnecting, and advances the `HarnessClock` to the 100 ms retry deadline (no elapsed host-time assertion); replacement epoch 2 attaches, the `sendOutcome` resolves on epoch 2, and the caller closes. In the same run, the default control supervisor connects and closes.

**Then:** every sender-only epoch (initial and replacement) has exactly one client `ATTACH`, name `"send"` and sender role `false`, and zero receiver-role or `"receive"` client attaches and zero client receiver-credit `CLIENT_FLOW` frames; the epoch 2 connection is parsed after the retry advance, whose instant is `100000000` ns on the injected clock; the peer accepts the outbound transfer on the sender link only; `sendOutcome` resolves `.sent` bound to the peer's `OUTBOUND` delivery fields and accepted disposition; `close` completes. On the default control supervisor the peer reports both client `ATTACH` frames (`"send"` sender role and `"receive"` receiver role) and the client receiver credit `CLIENT_FLOW`, proving the detector finds receiver attach and credit when present and default options preserve them.

**Relational bindings:** before the advance the armed timer count is at least `1` and `HarnessClock.now == 0`; after the advance `HarnessClock.now == 100000000`; epoch connection numbers `1` and `2` are distinct and each epoch's complete line sequence through `CLOSED` is `OPEN`, `ATTACH`, `CREDIT_SENT`, `CONNECT`, then (epoch 2) `OUTBOUND`, `DISPOSITION_SENT`, `CLOSED`, so any receiver attach or `CLIENT_FLOW` fails the relation; epoch 1 ends with `RESET_DONE conn=1`; epoch 2 `OUTBOUND` tag equals the big-endian encoding of its delivery id, format is `0`, section types are exactly `data` with one data section whose bytes equal the configured `b6-synthetic-se2` payload; `DISPOSITION_SENT` first and last equal the `OUTBOUND` delivery id and state equals the accepted descriptor marker; `sendOutcome` `.sent` binds to that disposition; the control connection's `CLIENT_FLOW` handle equals its receiver `ATTACH` handle and link-credit equals `8`.

**Why:** a sender-only supervisor must reconnect and publish without attaching a receiver link or granting receiver credit, while default supervisor options keep both links and receiver credit.

**Peer mode:** `se2`.

**Base observation:** new surface at `314c92c662ae417261168dbf04cfe7fb7efc0932`; see the base observation above.

## SE3

**A sender-only host source is accounted and drained without a receiver link or receiver credit while a default host source keeps both.**

**Actor:** a compiled `AmqpLeanIn.Host` caller (`amqp-leanin-sender-contract SE3`) driving `Host.start`, `Host.accounting`, `Host.drain`, and `Host.close` with two `AmqpLeanIn.Service.Source` values on an owner-lane executor and a per-source injected `HarnessClock`.

**Boundary:** public `AmqpLeanIn.Host` operations, the per-source `AmqpLeanIn.Service.Source.senderOnly` option, and peer-parsed wire events per connection paired by configured open hostname.

**Given:** `peer.py se3` accepts the two connections on one loopback listener. Source A is the default (`senderOnly` false/unset) with `openHostname := some "b6-source-a.example"` and `senderTarget := some "b6-entity-a"`; source B is `senderOnly := true` with `openHostname := some "b6-source-b.example"` and `senderTarget := some "b6-entity-b"`. Both handlers return `.accept` and are never invoked because the peer sends no inbound transfers. `Host.start` receives `concurrency := 1` and `caFile := some "../channel/fixtures/trusted-ca.pem"`. The peer accepts both connections independently, attaches its receiver for each client sender link and grants sender credit; for the default source A it also attaches its sender for the client receiver link so the default client sends its receiver credit Flow with window `1` (the host passes `receiverCreditWindow := some 1` to its sources).

**When:** the caller starts the host, reads `Host.accounting`, calls `Host.drain`, and calls `Host.close`.

**Then:** the peer pairs the two connections by parsed `OPEN` hostname: default source A shows both client `ATTACH` frames (sender `"send"` and receiver `"receive"`) and a client receiver credit `CLIENT_FLOW` on the receiver attach handle with link-credit `1`; sender-only source B shows only the sender `"send"` attach, zero receiver-role/client `"receive"` attaches, and zero client `CLIENT_FLOW` frames over the whole connection. `Host.accounting` returns two rows in configured order naming `"A"` then `"B"`, with empty `settled`, `outstanding`, `receivedUnsettled`, and `linkDetached` ledgers and no admitted delivery for source A. `Host.drain` resolves `.settled` without closing the sender-only source queue: the sender-only supervisor `drainReceiver` is an idempotent no-op and writes no Flow on source B. `Host.close` completes and returns two `SourceAccounting` rows naming `"A"` then `"B"`.

**Relational bindings:** each `OPEN` hostname token is matched by exact equality to the derived `str.<hex>` token of the configured source hostname, giving distinct paired connection numbers for sources A and B regardless of arrival order; filtered `ATTACH` records by paired connection equal exactly `["send"/false, "receive"/true]` for A and exactly `["send"/false]` for B, with each sender target token equal to the described `target` composite over that source's configured entity address; filtered `CLIENT_FLOW` records for A bind their handle to A's receiver `ATTACH` handle and include a non-draining flow with link-credit `1` while all A flows stay on that handle; B's `CLIENT_FLOW` record list is empty across the connection through `CLOSED`, and the close lines for both paired connections are observed after `Host.drain` and `Host.close`; the accounting and close row source lists equal `["A", "B"]` in configured order and the accounting ledger lists are empty; the drain result `.settled` binds to the completed drain while no Flow exists on B.

**Why:** host connections can be sender-only through `Service.Source` without receiver attach or credit, while host accounting, drain, and close still complete and default host sources keep both links and receiver credit.

**Peer mode:** `se3`.

**Base observation:** new surface at `314c92c662ae417261168dbf04cfe7fb7efc0932`; see the base observation above.
