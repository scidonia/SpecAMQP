# Publish message builder and connection-string credentials behavior contract

`amqp-leanin-publish-contract` is a compiled Lean caller over the public
`AmqpLeanIn.Publish` publish message surfaces, the `AmqpLeanIn.Auth`
connection-string parser and PLAIN credential surfaces, and the
`SpecAMQP.Client` message codec and comparison surfaces. It drives one
scenario per invocation (`PUB1`–`PUB5`). `PUB1` and `PUB5` are in-process: no
peer process, socket, TLS, clock, random source, or external service is used.
`PUB2`–`PUB4` drive the independent loopback TLS peer `peer.py pub`.

Exit status 0 means the scenario's own assertions hold (`<ID>: pass` on
stdout), 1 means its own assertion failed (`<ID>: ASSERT: <relation label>` on
stderr), and 2 means a setup failure that never reached the assertion
(`<ID>: SETUP: <detail>` on stderr). Peer `ERROR`/`PEER ` lines and malformed
peer report lines are setup failures. Failure output carries fixed relation
labels and structural counts only: it never embeds credential bytes,
initial-response hex, peer hex lines, the connection string, the EntityPath
value, or the sentinel key.

## Boundary and fixtures

`PUB1` drives `AmqpLeanIn.Publish.PublishMessage`,
`AmqpLeanIn.Publish.ApplicationPropertyValue`,
`AmqpLeanIn.Publish.buildMessage`, `SpecAMQP.Client.encodeMessage`,
`SpecAMQP.Client.decodeMessage`, the `SpecAMQP.Client.Message` `BEq` instance,
the `SpecAMQP.Spec.Codec.Value` `BEq` instance, and
`SpecAMQP.Generated.Oasis.descriptorOf`. Descriptor values bind through
`descriptorOf` for `properties`, `application-properties`, and `data`; the
generated table gives domain 0 and codes 115, 116, and 117.

`PUB2`–`PUB5` drive `AmqpLeanIn.Auth.parseConnectionString`,
`AmqpLeanIn.Auth.ConnectionStringError` (`Repr`, `BEq`, `ToString`),
`AmqpLeanIn.Auth.plainResponse`,
`AmqpLeanIn.Auth.plainHandlerWith SpecAMQP.Client.Profile.ServiceBus.serviceBus`,
`AmqpLeanIn.Publish.PublishMessage` / `ApplicationPropertyValue` /
`buildMessage`, and — on the loopback publish connections —
`AmqpLeanIn.Client.connect`, `sendOutcome`, and `close` with
`Options.senderOnly := true`. The peer-parsed wire events are `MECHANISMS`,
`SASL_INIT`, `AUTH_ACCEPTED`, `OPEN`, `ATTACH`, `CREDIT_SENT`, `CONNECT`,
`OUTBOUND`, `DISPOSITION_SENT`, `CLOSED`, and stdin `PROBE`/`STATS`.

Fixed synthetic inputs and expected values:

- **Input A (PUB1)** — `messageId` `b8-msg-0001`; application properties in
  order `("trace", .string "b8-value")` and `("attempt", .ulong 42)`; body
  `{"sink":"b8","note":"café"}`.
- Expected UTF-8 octets of the body, pinned as a literal 28-octet array
  independent of `String.toUTF8`:
  `[123, 34, 115, 105, 110, 107, 34, 58, 34, 98, 56, 34, 44, 34, 110, 111,
  116, 101, 34, 58, 34, 99, 97, 102, 195, 169, 34, 125]`.
- Expected properties field list: `[.string "b8-msg-0001", .null, .null,
  .null, .null, .null, .symbol "application/json", .null]`.
- Expected application-properties pair list:
  `[(.string "trace", .string "b8-value"),
  (.string "attempt", .ulong 42)]`.
- **Input B (PUB1)** — `messageId` `b8-msg-0001`, empty application
  properties, and the same body `{"sink":"b8","note":"café"}` with the same
  expected octet list.
- PUB1 near-miss controls compared unequal to the corresponding actual values:
  string-valued `attempt` (`(.string "attempt", .string "42")`); symbol keys
  (`(.symbol "trace", ...)`, `(.symbol "attempt", ...)`); swapped key/value
  positions (`(.string "b8-value", .string "trace")`, `(.ulong 42, .string
  "attempt")`); `.uint 42` in place of `.ulong 42`; properties field 7
  (index 6) as `.string "application/json"` in place of `.symbol`; and a body
  octet list with a single `233` octet in place of `195, 169`.

Connection-string and loopback publish fixtures (PUB2–PUB5):

- Connection string without EntityPath:
  `Endpoint=sb://b8-synthetic.servicebus.windows.net/;SharedAccessKeyName=B8-POLICY;SharedAccessKey=B8-SYNTHETIC-KEY`.
- Connection string with optional EntityPath:
  `Endpoint=sb://b8-synthetic.servicebus.windows.net/;SharedAccessKeyName=B8-POLICY;SharedAccessKey=B8-SYNTHETIC-KEY;EntityPath=b8-path-ignored`.
- Independently declared operands: policy name `B8-POLICY`, policy key
  `B8-SYNTHETIC-KEY`, EntityPath value `b8-path-ignored`, sentinel key
  `B8-SENTINEL-KEY-7E4A`, unsupported field value `B8-TOKEN`, invalid endpoint
  `sb://other.example.com/`, duplicate key name value `B8-POLICY-DUP`.
- Expected PLAIN bytes: `[0] ++ utf8(policyName) ++ [0] ++ utf8(policyKey)`
  (27 bytes for the PUB2/PUB3 operands). Near-miss PLAIN sequences derived
  from the same operands: non-empty authorization identity,
  base64-decoded key, swapped name/key, and name only; PUB3 adds EntityPath
  appended as a third PLAIN field and EntityPath appended to the key value.
- PUB2/PUB3/PUB4 publish message built with `buildMessage`:
  `messageId` `b8-pub-0001`; application properties in order
  `("trace", .string "b8-value")` and `("attempt", .ulong 42)`; body
  `{"sink":"b8","note":"café"}` with the same 28-octet expected list.
- Publish options: `openHostname := some "b8-synthetic-host.example"`,
  `senderTarget := some "b8-entity"`, `caFile := some
  "../channel/fixtures/trusted-ca.pem"`, `senderOnly := true`,
  `HarnessClock`-backed clock, and `sasl := some
  (AmqpLeanIn.Auth.plainHandlerWith
  SpecAMQP.Client.Profile.ServiceBus.serviceBus creds)`.
- PUB4 negative rows:

  | Row | Connection string operand | Expected `ConnectionStringError` |
  | --- | --- | --- |
  | R1 | `Endpoint=sb://b8-synthetic.servicebus.windows.net/;SharedAccessKey=B8-SYNTHETIC-KEY` | `missingSharedAccessKeyName` |
  | R2 | `Endpoint=sb://b8-synthetic.servicebus.windows.net/;SharedAccessKeyName=;SharedAccessKey=B8-SYNTHETIC-KEY` | `emptySharedAccessKeyName` |
  | R3 | `Endpoint=sb://b8-synthetic.servicebus.windows.net/;SharedAccessKeyName=B8-POLICY` | `missingSharedAccessKey` |
  | R4 | `Endpoint=sb://b8-synthetic.servicebus.windows.net/;SharedAccessKeyName=B8-POLICY;SharedAccessKey=` | `emptySharedAccessKey` |
  | R5 | `Endpoint=sb://b8-synthetic.servicebus.windows.net/;SharedAccessKeyName=B8-POLICY;SharedAccessKey=B8-SYNTHETIC-KEY;SharedAccessSignature=B8-TOKEN` | `unsupportedField` |
  | R6 | `Endpoint=sb://b8-synthetic.servicebus.windows.net/;SharedAccessKeyName=B8-POLICY;SharedAccessKey=B8-SYNTHETIC-KEY;malformed` | `malformedSegment` |
  | R7 | `SharedAccessKeyName=B8-POLICY;SharedAccessKey=B8-SYNTHETIC-KEY` | `missingEndpoint` |
  | R8 | `Endpoint=sb://other.example.com/;SharedAccessKeyName=B8-POLICY;SharedAccessKey=B8-SYNTHETIC-KEY` | `invalidEndpoint` |
  | R9 | `Endpoint=sb://b8-synthetic.servicebus.windows.net/;SharedAccessKeyName=B8-POLICY;SharedAccessKeyName=B8-POLICY-DUP;SharedAccessKey=B8-SYNTHETIC-KEY` | `duplicateField` |

- PUB5 full connection string:
  `Endpoint=sb://b8-synthetic.servicebus.windows.net/;SharedAccessKeyName=B8-POLICY;SharedAccessKey=B8-SENTINEL-KEY-7E4A`.
  Negative rows: N1 unsupported field carrying the sentinel
  (`...;SharedAccessSignature=B8-SENTINEL-KEY-7E4A`) → `unsupportedField`;
  N2 missing key name with sentinel key → `missingSharedAccessKeyName`;
  N3 empty key name with sentinel key → `emptySharedAccessKeyName`;
  N4 duplicate key name carrying the sentinel →
  `duplicateField`. Expected PLAIN bytes:
  `[0] ++ utf8("B8-POLICY") ++ [0] ++ utf8("B8-SENTINEL-KEY-7E4A")`.

## Peer mock (`peer.py pub`)

`peer.py` is an independent Python standard-library loopback TLS server. It
binds `127.0.0.1` port `0`, prints `READY <port>`, serves the fixed
certificate and key fixtures `../channel/fixtures/trusted-leaf.pem` and
`../channel/fixtures/trusted-leaf-key.pem`, and reads the CA fixture
`../channel/fixtures/trusted-ca.pem` read-only. It loads the AMQP value and
frame codec read-only from `../client/peer.py` with bytecode writing disabled
and the sender peer's map item-count handling. It makes no assertions; socket
timeouts bound setup and liveness only, and nothing reaches a non-loopback
address.

One mode, `pub` (`python3 peer.py pub`), is used by PUB2, PUB3, and PUB4.
Every connection is a sender-only Service Bus-profile client connection: the
peer offers the Service Bus mechanism list
`MSSBCBS,PLAIN,ANONYMOUS,EXTERNAL`, completes the SASL PLAIN exchange (refusing
a non-PLAIN mechanism or empty response as `AUTH_REFUSED`), reads the AMQP
protocol header, exchanges OPEN and BEGIN, reports every client ATTACH it
reads, sends its receiver ATTACH for `"send"` plus a credit Flow (receiver
handle 20, link-credit 8), reports `CREDIT_SENT` and `CONNECT`, then serves
frames until the client's CLOSE, parsing each client ATTACH/FLOW/TRANSFER/
DISPOSITION, sending an accepted disposition for each outbound transfer, and
reporting `CLOSED conn=<n>`. Standard input accepts `PROBE`, printing and
flushing `STATS attempts=<n> conns=<n> bytes=<n>`, where `attempts` is the
number of loopback TCP connections accepted, `conns` is the number of
completed server-side TLS handshakes, and `bytes` is the total post-TLS
application bytes received from clients across all connections. Unknown
standard-input commands report an `ERROR` line.

Report vocabulary (one flushed line per event; `<n>` is the connection number
starting at 1):

- `READY <port>`
- `MECHANISMS conn=<n> list=MSSBCBS,PLAIN,ANONYMOUS,EXTERNAL`
- `SASL_INIT conn=<n> mechanism=<name> response=<hex|->` (decoded
  initial-response bytes in lowercase hex, or `-` when not a binary field)
- `AUTH_ACCEPTED conn=<n>` / `AUTH_REFUSED conn=<n>`
- `OPEN conn=<n> container-id=<value> hostname=<value>`
- `ATTACH conn=<n> name=<value> handle=<int> role=<true|false>
  source=<value> target=<value>` (client Attach in arrival order; `false` =
  sender, `true` = receiver)
- `CREDIT_SENT conn=<n> handle=<int> link-credit=<int>` (peer handle 20,
  credit 8)
- `CONNECT conn=<n>`
- `CLIENT_FLOW conn=<n> handle=<int> delivery-count=<int> link-credit=<int>
  drain=<true|false|->`
- `OUTBOUND conn=<n> id=<int> tag=<hex> format=<int> sections=<int>
  section-types=<comma-list> message-id=<value> content-type=<value>
  app=<none|key:value|...> data-count=<int> data=<hex>`
- `DISPOSITION_SENT conn=<n> role=receiver first=<int> last=<int>
  settled=true state=described:36:list:0`
- `CLIENT_DISPOSITION conn=<n> role=<sender|receiver> first=<int> last=<int>
  settled=<true|false> state=<marker>`
- `FRAME conn=<n> <performative>`
- `CLOSED conn=<n>`
- `STATS attempts=<n> conns=<n> bytes=<n>` in reply to stdin `PROBE`

A `<value>` token follows the sender peer grammar: `absent` when the field
list stops before that index, `null`, `bool.true`/`bool.false`, `int.<n>`,
`str.<hex>`, `sym.<hex>`, `bin.<hex>`, `list.<n>[...]`, `map.<n>{...}`, or
`described.<descriptor>(<body>)`. `section-types` maps descriptor codes
0x73/0x74/0x75 to `properties`/`application-properties`/`data`; another code
appears as `code:<n>`. The `app` token is ordered `key:value` pairs joined by
`|` (`none` for an empty or absent map), with each key/value token preserving
its wire constructor: `str.<hex>`, `sym.<hex>`, `bin.<hex>`, ulong family
`ulong.<n>` (wire codes 0x44/0x53/0x80), uint family `uint.<n>` (wire codes
0x43/0x52/0x70), other integer types `int`, `long`, `ubyte`, `ushort`,
`byte`, `short`, booleans `bool.true`/`bool.false`, and `null`. The synthetic
SASL initial-response hex is the only credential-shaped peer output; the
driver never embeds peer lines or hex in its failure output.

### PUB1

**Message shape, descriptor bindings, omission of empty application properties, and freeform round trip.**

**Actor:** a compiled `PublishDriver` caller (`amqp-leanin-publish-contract PUB1`), in-process.

**Boundary:** public `AmqpLeanIn.Publish` `PublishMessage`,
`ApplicationPropertyValue`, and `buildMessage`; `SpecAMQP.Client`
`encodeMessage` / `decodeMessage` and `Message` `BEq`;
`SpecAMQP.Generated.Oasis.descriptorOf`; `SpecAMQP.Spec.Codec.Value` equality.

**Given:** the fixed synthetic Input A and Input B above, the hard-coded
28-octet expected body list, the eight-field expected properties list, the
ordered expected application-properties pair list, and the near-miss controls.

**When:** the caller calls `buildMessage` on Input A and Input B, inspects the
returned `SpecAMQP.Client.Message.sections` structurally (described wrapper,
descriptor constructor and code, properties field list, application-properties
pair list and order, data body octets), encodes Input A with `encodeMessage`,
decodes the returned octets with `decodeMessage`, and compares the decoded
`Message` with the built Input A message by `SpecAMQP.Client.Message` `BEq`.

**Then:**

1. Input A has exactly three sections in order: section 1 describes
   `properties`, section 2 describes `application-properties`, and section 3
   describes `data`.
2. Each section is `.described descriptor body` where `descriptor` is
   `.ulong n` (not `.symbol`); `descriptorOf` yields `some` for all three
   names; `n = 115` and `n = d.domain * 2^32 + d.code` for `d` from
   `descriptorOf "properties"`, and likewise `n = 116` for
   `application-properties` and `n = 117` for `data`.
3. Section 1's body is `.list items` with `items.length = 8`: `items[0]` is
   `.string` bound to the Input A `messageId` operand, `items[1]` through
   `items[5]` are `.null`, `items[6]` is `.symbol "application/json"`, and
   `items[7]` is `.null`; the string content-type near-miss field list
   compares unequal to `items`.
4. Section 2's body is `.map pairs` equal to the ordered expected pair list;
   each of the four near-miss pair lists compares unequal to `pairs`.
5. Section 3's body is `.binary bytes` with `bytes.size = 28`, equal to the
   hard-coded expected octet list; the single-`233` octet near-miss list
   compares unequal to `bytes`.
6. Input B has exactly two sections: `properties` (descriptor `.ulong 115`)
   with the same eight-field expected list, then `data` (descriptor `.ulong
   117`) with `.binary` bytes equal to the same 28-octet expected list; no
   section carries descriptor 116 and no `application-properties` section is
   emitted.
7. `encodeMessage` on Input A returns `.ok octets`; `decodeMessage octets`
   returns `.ok decoded`; `decoded == messageA` by `Message` `BEq`;
   `decoded.sections.length = 3`; each decoded section's descriptor equals the
   original `.ulong` descriptor value and its body equals the original body;
   the bodies remain freeform `.list`, `.map`, and `.binary` values.

**Why:** the publish-only message shape — string `message-id` and symbol
`content-type` `application/json` in the described properties section,
optional string/ulong application-properties in caller order, and one UTF-8
data body — and the freeform round trip are the wire contract the publish
caller sends.

**Peer mode:** none; in-process only.

**Reachability:** `new surface` at base revision
`3ca4e26e5f08f6bd236c23d2b599ae2162d97a3b`; see the base observation below.

### PUB2

**Connection string without EntityPath parses to credentials, runs the Service Bus PLAIN exchange on a sender-only loopback connection, and publishes `.sent`.**

**Actor:** a compiled `PublishDriver` caller (`amqp-leanin-publish-contract PUB2`) on an owner-lane executor, driving public `AmqpLeanIn` operations against the independent loopback peer `peer.py pub`.

**Boundary:** `AmqpLeanIn.Auth.parseConnectionString`, `plainResponse`,
`plainHandlerWith SpecAMQP.Client.Profile.ServiceBus.serviceBus`,
`AmqpLeanIn.Publish.buildMessage`, and `AmqpLeanIn.Client.connect`,
`sendOutcome`, `close` with `senderOnly := true`; peer-parsed
SASL/OPEN/ATTACH/CREDIT/OUTBOUND/DISPOSITION/CLOSE wire events.

**Given:** the fixed PUB2 connection string above; independently declared
`policyName := "B8-POLICY"` and `policyKey := "B8-SYNTHETIC-KEY"` used to
compute the expected 27-byte PLAIN sequence and four near-miss sequences
(non-empty authorization identity, base64-decoded key, swapped name/key,
name only) with the expected and near-miss sequences pairwise distinct; the
fixed publish message, options, and `peer.py pub` with the fixed channel
fixtures.

**When:** the caller calls `parseConnectionString` on the connection string;
on `.ok creds` it compares `plainResponse creds` to the derived expected
bytes, connects sender-only to the peer with the Service Bus PLAIN handler,
calls `sendOutcome` with the built message, awaits the outcome, and closes.

**Then:**

1. `parseConnectionString connStr` returns `.ok creds` (pattern match).
2. `plainResponse creds` equals `[0] ++ utf8(policyName) ++ [0] ++
   utf8(policyKey)`; it differs from every near-miss sequence; the expected
   and near-miss sequences are pairwise distinct.
3. The peer reports `MECHANISMS conn=1 list=MSSBCBS,PLAIN,ANONYMOUS,EXTERNAL`
   and `SASL_INIT conn=1 mechanism=PLAIN response=<hex>` whose decoded bytes
   equal the expected sequence and equal `plainResponse creds`, differ from
   all four near-miss sequences, and are followed by `AUTH_ACCEPTED conn=1`.
4. The peer reports `OPEN conn=1` with container-id token
   `str.<hex("amqp-leanin-client")>` and hostname token
   `str.<hex("b8-synthetic-host.example")>` (not `null`/`absent`); exactly
   one client `ATTACH conn=1` appears before close with name
   `str.<hex("send")>`, sender role `false`, and target token equal to the
   described target composite over `str.<hex("b8-entity")>`
   (`descriptorOf "target"` code 41:
   `described.int.41(list.1[str.<hex("b8-entity")>])`). No receiver-role
   ATTACH and no client `CLIENT_FLOW` appears; `CREDIT_SENT conn=1` reports
   handle 20 and link-credit 8; `CONNECT conn=1` follows.
5. `OUTBOUND conn=1` reports tag equal to the big-endian 32-bit encoding of
   its delivery id, format 0, sections 3 with section-types exactly
   `properties,application-properties,data` (descriptors 115/116/117),
   message-id token `str.<hex("b8-pub-0001")>`, content-type token
   `sym.<hex("application/json")>`, application-properties token exactly the
   ordered string/string and string/ulong pairs for `trace`=`b8-value` and
   `attempt`=ulong 42, and data-count 1 with data bytes equal to the fixed
   28-octet body list. Near-miss controls: string content-type, uint 42,
   string `42`, and swapped key/value pairs compare unequal; the body octet
   list with `233` in place of `195, 169` compares unequal.
6. `DISPOSITION_SENT conn=1 role=receiver first=<id> last=<id> settled=true
   state=described:36:list:0` binds first and last to the outbound delivery id
   and state to `descriptorOf "accepted"` code 36; `sendOutcome` returns
   `.ok .sent`.
7. `close` completes; the peer reports `CLOSED conn=1` as the next line, so no
   extra ATTACH/FLOW/frame line was observed.
8. Failure output carries fixed relation labels and structural counts only and
   never the connection string, credentials, initial-response hex, or peer
   hex lines.

**Why:** the connection-string parser's credentials must reach the Service Bus
profile PLAIN exchange on a sender-only loopback connection and the built
publish message must cross the wire with the exact sections and resolve
`sendOutcome` as `.sent`.

**Peer mode:** `pub` (one connection, connection 1).

**Reachability:** `new surface` at base revision
`3ca4e26e5f08f6bd236c23d2b599ae2162d97a3b`; see the base observation below.

### PUB3

**Connection string with optional EntityPath is tolerated and ignored; authentication, addressing, and message bytes are unchanged.**

**Actor:** a compiled `PublishDriver` caller (`amqp-leanin-publish-contract PUB3`) on an owner-lane executor.

**Boundary:** same as PUB2, with the connection string carrying an `EntityPath`
segment.

**Given:** the fixed PUB3 connection string above with `entityPath :=
"b8-path-ignored"` distinct from the AMQP sender target `b8-entity`; the same
policy name/key, expected PLAIN bytes, four PUB2 near-miss sequences, and two
EntityPath near-miss sequences (EntityPath appended as a third PLAIN field,
and appended to the key value) with the expected and near-miss sequences
pairwise distinct; the fixed publish message, options, and `peer.py pub`. An
affirmative byte-subsequence control on `entityPath` UTF-8 bytes succeeds on
the raw connection string and on both EntityPath near-miss sequences.

**When:** the caller parses the connection string, verifies `plainResponse
creds` equals the expected name/key sequence, connects sender-only with the
Service Bus PLAIN handler, sends the same built message via `sendOutcome`,
awaits the outcome, and closes.

**Then:**

1. `parseConnectionString connStr` returns `.ok creds`; the `EntityPath`
   segment is accepted and ignored.
2. `plainResponse creds` equals `[0] ++ utf8(policyName) ++ [0] ++
   utf8(policyKey)`; it differs from all four PUB2 near-miss sequences and
   both EntityPath near-miss sequences, and the EntityPath UTF-8 bytes do not
   occur in the response byte sequence.
3. `SASL_INIT conn=1 mechanism=PLAIN response=<hex>` decodes to the same
   expected bytes and equals `plainResponse creds`, differs from the four
   PUB2 and both EntityPath near-miss sequences, and lacks the EntityPath
   UTF-8 bytes; `AUTH_ACCEPTED conn=1` follows and the peer offered the
   Service Bus mechanism list.
4. Sender-only wire events match PUB2: `OPEN conn=1` hostname
   `str.<hex("b8-synthetic-host.example")>`; exactly one `ATTACH conn=1`
   with `"send"`/sender role and target composite address
   `str.<hex("b8-entity")>`; no receiver ATTACH or `CLIENT_FLOW`;
   `CREDIT_SENT` handle 20 link-credit 8; `CONNECT conn=1`.
5. `OUTBOUND conn=1` matches PUB2 Then item 5 — three sections
   `properties,application-properties,data`, string message-id
   `b8-pub-0001`, symbol content-type `application/json`, ordered
   string/string and string/ulong application-properties pairs, one data
   section with the fixed 28-octet body bytes, tag bound to delivery id and
   format 0 — and the EntityPath value does not appear in any outbound token
   or data.
6. `DISPOSITION_SENT conn=1` binds first and last to the outbound delivery id
   and state to the accepted marker (`described:36:list:0`); `sendOutcome`
   returns `.ok .sent`.
7. `close` completes with `CLOSED conn=1` as the next line; failure output
   labels and structural counts only, never the connection string,
   credentials, initial-response hex, peer hex lines, or the EntityPath
   value.

**Why:** a Service Bus connection string may carry an `EntityPath` segment; it
must be tolerated and ignored without altering authentication bytes,
addressing, or message bytes.

**Peer mode:** `pub` (one connection, connection 1).

**Reachability:** `new surface` at base revision
`3ca4e26e5f08f6bd236c23d2b599ae2162d97a3b`; see the base observation below.

### PUB4

**Incomplete, malformed, and unsupported connection strings are refused typed before any byte, with the valid control observed by the same peer counters.**

**Actor:** a compiled `PublishDriver` caller (`amqp-leanin-publish-contract PUB4`) with one loopback peer server (`peer.py pub`) for the whole scenario; `Client.connect` is called only on the valid control.

**Boundary:** `AmqpLeanIn.Auth.parseConnectionString` returning `Except
ConnectionStringError Credentials`, `plainResponse`, `plainHandlerWith
SpecAMQP.Client.Profile.ServiceBus.serviceBus`, `AmqpLeanIn.Publish.buildMessage`,
and `AmqpLeanIn.Client.connect` / `sendOutcome` / `close` on the valid
control only; peer connection/byte observation through stdin `PROBE` and
`STATS`.

**Given:** one `peer.py pub` process; the fixed negative rows R1–R9 above,
each a separate connection string with one defect, and PUB2's valid control
connection string with the fixed publish message, options, and expected PLAIN
bytes.

**When:** the caller starts the peer once and reads `READY <port>`. For each
row R1–R9 in order it calls `parseConnectionString` on the row operand,
inspects the result, sends `PROBE` to the peer, and reads and parses the next
`STATS` line. It never calls `connect` on an error row. After all nine rows it
parses the valid control and on `.ok creds` connects sender-only with the
Service Bus PLAIN handler, calls `sendOutcome` with the built message, awaits
`.sent`, calls `close`, and finally sends `PROBE` and reads the last `STATS`
line.

**Then:**

1. Each row structurally returns `.error <constructor>` matching the table
   exactly (pattern match plus `BEq` against the expected constructor; no
   `.ok`). The nine rows distinguish all nine constructors: each parsed error
   equals its table constructor and differs from the other eight by `BEq`.
2. For each row, `toString err` equals the exact fixed label literal
   (`missingSharedAccessKeyName`, `emptySharedAccessKeyName`,
   `missingSharedAccessKey`, `emptySharedAccessKey`, `unsupportedField`,
   `malformedSegment`, `missingEndpoint`, `invalidEndpoint`, `duplicateField`),
   and the derived `Repr` rendering contains that constructor label as its
   final component with no input text. The row's chosen operand marker
   (`B8-SYNTHETIC-KEY`, `B8-POLICY`, `B8-TOKEN`, `other.example.com`,
   `B8-POLICY-DUP`, etc.) is absent from both renderings; the same
   `containsSub` detector finds that marker in the raw row operand first.
3. After each row's parse and before any connect call, `PROBE` yields
   `STATS attempts=0 conns=0 bytes=0` with all three fields parsed as 0: the
   peer has observed no TCP accept, no TLS handshake, and no post-TLS
   application byte.
4. Valid control affirmative detector on the same peer process and counters:
   `parseConnectionString` returns `.ok creds`; `plainResponse creds` equals
   the expected name/key bytes; `connect` sender-only with the Service Bus
   PLAIN handler succeeds; the peer reports connection 1's Service Bus
   mechanism list, `SASL_INIT conn=1 mechanism=PLAIN` decoding to the expected
   bytes, `AUTH_ACCEPTED`, `OPEN`, one sender `ATTACH`
   (`"send"`/sender/`b8-entity`), `CREDIT_SENT`, `CONNECT`, `OUTBOUND` with
   the exact PUB2 message sections/tokens/body bytes, `DISPOSITION_SENT`
   bound to the outbound delivery id with the accepted marker, and
   `CLOSED conn=1`; `sendOutcome` returns `.ok .sent`; `close` completes.
   After close, `PROBE` yields `STATS attempts=1 conns=1 bytes=<n>` with
   `n > 0`.
5. Failure output names only row labels, constructors, and structural counts;
   it never embeds any row's connection string, credential value,
   initial-response hex, or peer hex line.

**Why:** incomplete, malformed, or unsupported authentication material must
fail closed with a typed, payload-free error before the client opens a
connection or writes any byte; the same peer counters show no traffic for
negative rows and affirmative traffic for the valid control.

**Peer mode:** one `pub` server for the whole scenario with stdin `PROBE`
returning `STATS attempts=<n> conns=<n> bytes=<n>`.

**Reachability:** `new surface` at base revision
`3ca4e26e5f08f6bd236c23d2b599ae2162d97a3b`; see the base observation below.

### PUB5

**Key and full connection string are redacted from every rendering and error text while the credentials still carry the key for the wire, with an affirmative detector control.**

**Actor:** a compiled `PublishDriver` caller (`amqp-leanin-publish-contract PUB5`), in-process; no peer process, socket, TLS, clock, random source, or external service is used.

**Boundary:** `AmqpLeanIn.Auth.parseConnectionString`, opaque `Auth.Credentials`
`Repr`, `ConnectionStringError` `Repr` and `ToString`, and
`AmqpLeanIn.Auth.plainResponse`.

**Given:** sentinel key `B8-SENTINEL-KEY-7E4A`; the full connection string
above; negative rows N1–N4 above; leaking local control renderings holding
the raw operands (`toString (repr (fullConnStr, sentinelKey))` and
`fullConnStr ++ " " ++ sentinelKey`); detector `hitSecret(text)` that returns
true when the text contains the raw sentinel key, the raw full connection
string, or the lowercase/uppercase hex encoding of either UTF-8 byte
sequence; expected PLAIN bytes for the sentinel credentials.

**When:** the caller first runs `hitSecret` on the raw operands and the
leaking local controls; parses the valid connection string and each negative
row N1–N4; renders each parse result, credentials value, and error value
(`repr`, `ToString`, `repr` of `Option`/`Except` wrappers); and calls
`plainResponse` on the parsed credentials.

**Then:**

1. `hitSecret` returns true for the sentinel key, the full connection string,
   the combined raw operands, the leaking local `Repr` rendering, and the
   lowercase/uppercase hex encoding of the sentinel key and full connection
   string; each negative row operand also hits the detector. The driver's
   fixed failure-label strings do not hit it.
2. `parseConnectionString fullConnStr` returns `.ok creds`; `repr creds` is
   exactly `AmqpLeanIn.Auth.Credentials <redacted>`; `hitSecret` returns
   false for `repr creds`, `toString (repr creds)`, `repr (some creds)`, and
   the `repr` of the `.ok creds` parse result.
3. Each row N1–N4 returns `.error <constructor>` matching the expected
   constructor exactly (pattern match plus `BEq`; no `.ok`), `toString err`
   equals the fixed label (`unsupportedField`, `missingSharedAccessKeyName`,
   `emptySharedAccessKeyName`, `duplicateField`), the derived `Repr` contains
   that constructor label and no sentinel key, and `hitSecret` returns false
   for `repr err`, `toString err`, `toString (repr err)`, and the `repr` of
   the `Except.error` wrapper.
4. `plainResponse creds` equals `[0] ++ utf8("B8-POLICY") ++ [0] ++
   utf8("B8-SENTINEL-KEY-7E4A")`, contains the sentinel key's UTF-8 bytes
   (affirmative control that the credentials still carry the key for the
   wire), and differs from the near-miss without the sentinel key
   (`[0] ++ utf8("B8-POLICY") ++ [0]`).
5. Failure output carries fixed relation labels and lengths only and never the
   sentinel key, full connection string, key bytes, or their hex forms.

**Why:** withholding the key and full connection string from every `Repr`,
error value, error message, and thrown text is the security promise of the
parser; an absence claim requires an affirmative control for the same
detector in the same run.

**Peer mode:** none; in-process only.

**Reachability:** `new surface` at base revision
`3ca4e26e5f08f6bd236c23d2b599ae2162d97a3b`; see the base observation below.

## Base observation at 3ca4e26e5f08f6bd236c23d2b599ae2162d97a3b

All five scenarios are `new surface` at base revision
`3ca4e26e5f08f6bd236c23d2b599ae2162d97a3b`: the intended external boundaries
(`AmqpLeanIn.Publish` and `AmqpLeanIn.Auth.parseConnectionString` /
`ConnectionStringError`) are genuinely absent at base under any name. No
pre-fix assertion red is fabricated and no staged cut is used. The observation
was made on a fresh extracted copy of the base revision outside the
repository (`git archive 3ca4e26e5f08f6bd236c23d2b599ae2162d97a3b |
tar -x -C <fresh-dir>`, archive extraction exit status 0). Three roles are
recorded separately:

- **Absence evidence.**
  - `git ls-tree -r --name-only 3ca4e26e5f08f6bd236c23d2b599ae2162d97a3b:packages/amqp-leanin/AmqpLeanIn`
    exits 0 and lists only `Auth.lean`, `Channel.lean`, `Client.lean`,
    `Driver.lean`, `Error.lean`, `Host.lean`, `Service.lean`, and
    `Supervisor.lean`; no `Publish.lean`.
  - `git grep -n -E 'Publish|buildMessage|PublishMessage|application-properties' 3ca4e26e5f08f6bd236c23d2b599ae2162d97a3b -- packages/amqp-leanin/AmqpLeanIn packages/amqp-leanin/lakefile.lean`
    exits 1 with no output.
  - `git ls-tree -r --name-only 3ca4e26e5f08f6bd236c23d2b599ae2162d97a3b:packages/amqp-leanin/tests`
    exits 0 and lists no `publish/` entry.
  - `git grep -n -E 'amqp-leanin-publish-contract|PublishDriver' 3ca4e26e5f08f6bd236c23d2b599ae2162d97a3b -- packages/amqp-leanin/lakefile.lean`
    exits 1 with no output.
  - `git grep -n -E 'parseConnectionString|ConnectionStringError|SharedAccessKeyName|SharedAccessKey|EntityPath' 3ca4e26e5f08f6bd236c23d2b599ae2162d97a3b -- packages/amqp-leanin`
    exits 1 with no output: no parser, error type, or connection-string field
    code exists anywhere in the package.
  - `git grep -n -E 'parseConnectionString|ConnectionStringError|SharedAccessKeyName|SharedAccessKey|EntityPath|connectionString|connection-string' 3ca4e26e5f08f6bd236c23d2b599ae2162d97a3b -- packages/amqp-leanin`
    exits 0 with only the prose sentence at
    `packages/amqp-leanin/README.md:1231` ("builder or connection-string
    parser. The sender-only connection still refuses"); no code match.
  - `git grep -n -E 'SharedAccessSignature|SharedAccessKey|Endpoint=|servicebus\.windows\.net' 3ca4e26e5f08f6bd236c23d2b599ae2162d97a3b -- packages/amqp-leanin`
    exits 1 with no output.
  - Base `Auth.lean` (`git show
    3ca4e26e5f08f6bd236c23d2b599ae2162d97a3b:packages/amqp-leanin/AmqpLeanIn/Auth.lean`)
    has no `parseConnectionString`, `ConnectionStringError`,
    `SharedAccessKeyName`, `SharedAccessKey`, or `EntityPath` token (each
    `grep -c` returns 0).
- **Equivalent-exposure check under any other name.**
  - On the extracted base `packages/amqp-leanin/AmqpLeanIn`,
    `grep -R -n -E 'descriptorOf|application-properties|content-type|ContentType'`
    exits 0 and shows only the file-private flow helper in `Driver.lean`
    (lines 726–727 define `descriptorOfValue`, line 735 calls it for
    `"flow"`). There is no exported publish message builder, no
    `application-properties` emission, and no `content-type` emission in the
    library.
  - The extracted base `packages/amqp-leanin/tests/sender/SenderDriver.lean`
    constructs its SE1 message with a file-private test-local `se1Message`
    value (lines 145–155) from fixed fixture values, including a test-local
    `application-properties` map (`str-key` string `synthetic-string`,
    `u32-key` uint `7`, `bool-key` boolean `true`). It is not an exported
    `AmqpLeanIn` builder and has no `Publish` module.
  - No connection-string parser exists under another name: `Auth.load` reads
    only the two policy environment variables; `plainResponse` builds the
    PLAIN message from an existing `Credentials` and never parses a
    connection string. The base Service Bus smoke constructs
    `Options.sasl` through `AmqpLeanIn.Auth.handlerWith` at
    `packages/amqp-leanin/tests/servicebus/ServiceBusSmoke.lean:381`, and
    `SB_POLICY` appears only in the smoke script
    (`packages/amqp-leanin/scripts/servicebus-smoke.sh` lines 7, 27, 116,
    182) and `servicebus-contract.md` lines 8, 19, 414, 519, 526; none parses
    a connection string or handles `Endpoint=`, `SharedAccessKeyName`,
    `SharedAccessKey`, or `EntityPath`.
- **Detector-validity control (separate role; the same search detector on
  byte-pinned base files).**
  - `git rev-parse
    3ca4e26e5f08f6bd236c23d2b599ae2162d97a3b:packages/amqp-leanin/AmqpLeanIn/Auth.lean`
    is `5441f7983bb7a9bf6fad61da5453707279a12983`; `git show` of that path and
    the extracted file both have SHA-256
    `262077f9dfd26c1039491eb7d0ca76b661ab35c257f4821426e3ea8af6f9f5a3`.
    The detector `grep -n -E 'nameVariable|keyVariable|structure Credentials|def load|def plainResponse|def plainHandlerWith|def handlerWith'`
    exits 0 and finds lines 20, 63, 66, 70, 84, 86, 97, 268, 289, 294, 297,
    300, 301.
  - `git rev-parse
    3ca4e26e5f08f6bd236c23d2b599ae2162d97a3b:packages/amqp-leanin/lakefile.lean`
    is `f99dc8fe5d013b5f161caf0f88b79ad0d67be779`; `git show` of that path and
    the extracted file both have SHA-256
    `50fa9abe46a39d77ee95b3efb32d8c9932874e4859b7efb135c81bf20f9488a6`.
    The detector `grep -n 'lean_exe'` exits 0 and finds the 12 existing
    targets at lines 101, 111, 122, 133, 144, 155, 166, 177, 188, 199, 210,
    221.
  - The same search detector finds existing Service Bus auth plumbing while
    the absent parser/error names and `SharedAccessKeyName`/`SharedAccessKey`
    field names find nothing. The existing loopback TLS peer and driver
    files (`tests/auth/auth-contract.md`, `tests/auth/peer.py`,
    `tests/sender/sender-contract.md`, `tests/sender/peer.py`) are present at
    base in the tests tree listing; the publish `peer.py pub` mode reuses
    that idiom while the absent parser/publish boundaries find nothing.

## Building and running

From the repository root, in the `leanin` shell under the machine heavy-build
lock:

```sh
/run/current-system/sw/bin/flock /tmp/maren-heavy-build.lock \
  nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#leanin --command bash -euc '
cd packages/amqp-leanin
LAKE_NO_CACHE=1 lake build
LAKE_NO_CACHE=1 lake build amqp-leanin-publish-contract
'
```

Build result on the working tree at HEAD `3ca4e26e5f08f6bd236c23d2b599ae2162d97a3b`
(dirty: modified `packages/amqp-leanin/AmqpLeanIn/Auth.lean` and
`packages/amqp-leanin/lakefile.lean`; untracked
`packages/amqp-leanin/AmqpLeanIn/Publish.lean` and
`packages/amqp-leanin/tests/publish/peer.py`; edited
`packages/amqp-leanin/tests/publish/PublishDriver.lean` and
`packages/amqp-leanin/tests/publish/publish-contract.md`): exit status 0, with
`AmqpLeanIn.Publish`, `AmqpLeanIn.Auth`, and
`«amqp-leanin-publish-contract»:exe` built
(`Build completed successfully (338 jobs).`).

Run each scenario from `packages/amqp-leanin/tests/publish` with the policy
variables unset:

```sh
env -u LD_LIBRARY_PATH -u AMQP_LEANIN_POLICY_NAME -u AMQP_LEANIN_POLICY_KEY \
  ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-publish-contract PUB1
env -u LD_LIBRARY_PATH -u AMQP_LEANIN_POLICY_NAME -u AMQP_LEANIN_POLICY_KEY \
  ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-publish-contract PUB2
env -u LD_LIBRARY_PATH -u AMQP_LEANIN_POLICY_NAME -u AMQP_LEANIN_POLICY_KEY \
  ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-publish-contract PUB3
env -u LD_LIBRARY_PATH -u AMQP_LEANIN_POLICY_NAME -u AMQP_LEANIN_POLICY_KEY \
  ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-publish-contract PUB4
env -u LD_LIBRARY_PATH -u AMQP_LEANIN_POLICY_NAME -u AMQP_LEANIN_POLICY_KEY \
  ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-publish-contract PUB5
```

Run results: each scenario exited 0 with its own assertions holding and
printed `<ID>: pass` on stdout (`PUB1: pass`, `PUB2: pass`, `PUB3: pass`,
`PUB4: pass`, `PUB5: pass`). An own-assertion failure exits 1 with
`<ID>: ASSERT: <relation label>` on stderr; a setup failure before the
assertion exits 2 with `<ID>: SETUP: <detail>` on stderr.
