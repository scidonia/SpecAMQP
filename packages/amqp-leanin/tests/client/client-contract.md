# Client contract

`AmqpLeanIn.Client` is one connected peer behind an opaque handle: `connect`
completes the AMQP handshake over a verified TLS channel, `send` writes one
format-0 message on the client's sender link, `receive` returns one message the
peer delivered on the client's receiver link, and `accounting`, `drain`, and
`close` report the unsettled-delivery ledger. Every failure is a typed
`AmqpLeanIn.Client.Error`.

These scenarios drive that public boundary only. The actor is the Lean caller in
`driver.lean`, interpreted over the built package modules with `lean --run` and
importing only `AmqpLeanIn.Client`; it is not a separately compiled executable.
The peer is the independent Python standard-library listener `peer.py`;
certificate and key material is the fixed PEM set under `../channel/fixtures/`,
read-only. Nothing here reaches a non-loopback address, generates a certificate,
or asserts on elapsed time.

The peer's accept and socket timeouts bound accept, read, and teardown liveness:
a peer that cannot complete a setup reports the failure, and that failure is a
setup failure because the scenario's relations were never reached. No timeout is
an outcome assertion. C1a and C1d supply `connect` an injected `HarnessClock`; no
scenario reads elapsed time, and the OS-selected ephemeral loopback port is not
a contract value.

## Wire shape

The peer parses and writes actual AMQP 1.0 frames rather than byte patterns: the
protocol header, then framed Open, Begin, Attach, Flow, Transfer, and
Disposition performatives on channel 0. It attaches a sender endpoint named
`receive` on handle 30 for the caller's receiver link, and a receiver endpoint
named `send` on handle 20 for the caller's sender link. Its begin announces
`next-outgoing-id=0`, `incoming-window=64`, and `outgoing-window=64` unless a
scenario names another `next-outgoing-id`; every flow it writes carries the
mandatory session fields.

The peer reports parsed values, not verdicts: `OUTBOUND` carries the
delivery-number, delivery-tag, message-format, the octets of every Data section,
and the count of non-Data sections it parsed from the caller's Transfer;
`INBOUND` carries the payload it sent; `RECEIVER_FLOW` and `BEGIN_SENT` carry
the parsed fields the caller binds; an unreadable message is reported as
`OUTBOUND parse-fail` rather than guessed at. The caller compares parsed numbers
and decoded byte sequences, so a token-preserving near miss cannot satisfy a
relation.

A message is the AMQP 1.0 format-0 section sequence. C1's request and response
differ, so the response relation cannot be satisfied by an echo of the request.
C2's two messages differ in both length and pattern: A is 4096 bytes of
`(i*29+7) mod 256`, B is 6144 bytes of `(i*37+19) mod 256`.

## Running one scenario

The caller is interpreted against the built `AmqpLeanIn` modules. The package's
default build compiles those modules; the `lean` interpreter then needs the
native dependency libraries loaded for LeanIn's socket shim and for the TLS
stack. The dependency copies the shell provisions carry sources but no build
output, so the command builds each dependency's shared library before the
caller runs. The command below runs C1; set `A1_CASE` to another scenario
identifier to select it.

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#leanin --command bash -euc '
cd packages/amqp-leanin
LAKE_NO_CACHE=1 lake build
D=../../lean/.lake/amqp-leanin/packages
(cd "$D/LeanIn" && LAKE_NO_CACHE=1 lake build LeanIn:shared)
(cd "$D/sc_tls" && LAKE_NO_CACHE=1 lake build Tls:shared && \
  LAKE_NO_CACHE=1 lake build openssl:shared)
cd tests/client
L=$PWD/../../../../lean/.lake/amqp-leanin/packages/LeanIn/.lake/build/lib
S=$PWD/../../../../lean/.lake/amqp-leanin/packages/sc_tls/.lake/build/lib
A1_CASE=C1 LAKE_NO_CACHE=1 lake --dir ../.. env lean \
  --load-dynlib="$S/libopenssl.so" --load-dynlib="$S/libtls_Tls.so" \
  --load-dynlib="$L/libnetuv.so" --load-dynlib="$L/libleanin_LeanIn.so" \
  --run driver.lean
'
```

Neither `AmqpLeanIn:shared` nor the root `Client:shared` target is used: the root
`Client` library's `Client/Test/*` consumers each define `main`, so those shared
links fail with duplicate symbols. The interpreter reads the package's own
modules from its build output and needs no package shared library, only the
native dependency libraries above.

Exit status 0 means the scenario's `Then` holds, 1 means its own assertion
failed, and 2 means a setup failure that never reached the assertion.

### C1

**A loopback exchange carries the caller's message to the peer and the peer's
distinct message back unchanged.**

**Actor:** a Lean caller of `AmqpLeanIn.Client`.

**Given:** `peer.py amqp-exchange` is ready on `127.0.0.1`, presenting
`../channel/fixtures/trusted-leaf.pem` and
`../channel/fixtures/trusted-leaf-key.pem` signed by
`../channel/fixtures/trusted-ca.pem`, and the caller trusts that CA file. The
caller holds a message with one Data section carrying the fixed bytes
`A1:C1:request`; the peer holds a distinct Data message carrying
`A1:C1:response`.

**When:** the caller invokes `connect("127.0.0.1", port, { caFile := ... })`,
`sends` that message, then calls `receive` once.

**Then:** the peer's parsed report of the Transfer binds to the caller on every
field: the delivery-number equals the id `send` returned, the message-format is
`0`, the parsed Data payload equals `A1:C1:request`, and no non-Data section
was carried. The message `receive` returns is exactly one section whose
descriptor is the declared Data descriptor and whose payload equals the
same-run `INBOUND` payload the peer reported after sending it — not a
caller-side copy of the expected response. A different payload, an additional
non-Data section, or an empty message fails the assertion; a different Data
payload or a missing section fails it too. If connect, send, or receive fails, or
the peer cannot parse the outbound message, that is a setup failure because the
relations were never reached.

### C1a

**A connection whose peer grants no sender-link credit ends under the caller's
budget as the typed deadline.**

**Actor:** a Lean caller of `AmqpLeanIn.Client`.

**Given:** `peer.py amqp-zero-credit` is ready on `127.0.0.1` with the same TLS
fixtures. It completes Open, Begin, and both attaches, and waits until it sees
the caller's receiver-link flow before reporting `READY_ZERO`. The caller
supplies a `HarnessClock` through `connect`'s `Options.clock` and a 1000 ms
connection budget through `Options.timeout`.

**When:** the caller starts `connect` behind a `Task.Join` gate, waits for
`READY_ZERO`, drains the already-queued setup, releases the peer over its piped
standard input, and waits for `ZERO_FLOW_PROCESSED`. Then the peer has sent a
receiver flow on its handle 20 — `next-incoming-id=0`, `incoming-window=64`,
`next-outgoing-id=0`, `outgoing-window=64`, `delivery-count=0`,
`link-credit=0` — followed by one inbound delivery on handle 30, and its
`ZERO_FLOW_PROCESSED` report follows the caller's settled `.receiver`
Disposition for that delivery. Because both frames share one stream, that
disposition is the boundary-visible proof that the preceding zero-credit flow
was processed. The caller then advances the injected clock past the connection
budget and inspects the stored `connect` result.

**Then:** `connect` returns exactly `.error (.transport (.net .deadline))`,
matched by constructor. A returned client is the assertion's failure even though
the peer completed the handshake; no elapsed time is read and the budget is
advanced explicitly. A missing `READY_ZERO`, a rejected release, or a missing
settlement report is a setup failure that never reached the assertion.

### C1b

**A Transfer on a channel the session did not map is refused, not delivered.**

**Actor:** a Lean caller of `AmqpLeanIn.Client`.

**Given:** `peer.py amqp-foreign-channel` completes positive-credit setup and
then sends one valid Transfer on channel 1 using its sender handle 30, carrying
the distinct Data payload `A1:C1b:foreign-item`.

**When:** the caller calls `receive` on the connected client.

**Then:** `receive` returns exactly the typed protocol refusal
`protocol(framing-error, illegalState)`. A message carrying the foreign payload
is the assertion's failure. A connect failure is a setup failure.

### C1c

**The peer's Begin initializes the receiver Flow this client emits in answer.**

**Actor:** a Lean caller of `AmqpLeanIn.Client`.

**Given:** `peer.py amqp-begin-seven` sends Begin with `next-outgoing-id=7`,
`incoming-window=64`, and `outgoing-window=64`, attaches sender handle 30 with
`initial-delivery-count=0`, and reports the caller's receiver Flow before it
grants positive sender credit.

**When:** the caller connects, then reads the peer's parsed `BEGIN_SENT` and
`RECEIVER_FLOW` reports.

**Then:** the receiver Flow's parsed `next-incoming-id` equals the peer Begin's
parsed `next-outgoing-id`. Both operands are the peer's parsed fields, so a
hardcoded or stale value fails the relation rather than a token check. A connect
failure or a peer that does not report both parsed frames is a setup failure.

### C1d

**A stop resolved during the credit wait cancels the connection.**

**Actor:** a Lean caller of `AmqpLeanIn.Client`.

**Given:** `peer.py amqp-zero-credit-stop` completes the zero-credit setup and
the settled-disposition barrier used by C1a, reporting `READY_ZERO` and
`ZERO_FLOW_PROCESSED`. The caller supplies an injected `HarnessClock`, a 1000 ms
budget, and an unresolved `Options.stop`.

**When:** after `ZERO_FLOW_PROCESSED`, the caller resolves the stop handle over
its piped control, and the peer then grants positive sender credit on handle 20.

**Then:** `connect` returns exactly `.error (.transport (.net .cancelled))`,
matched by constructor, never a client. The positive credit is what ends the
credit wait, so the cancellation must be observed after that wait; no elapsed
time is asserted. A missing barrier or a rejected release is a setup failure.

### C2

**Concurrent public senders produce complete, parseable messages at the peer,
each equal to one distinct caller input.**

**Actor:** a Lean caller of `AmqpLeanIn.Client`.

**Given:** `peer.py amqp-concurrent` completes positive-credit setup. The caller
holds two single-frame messages: A is 4096 bytes of `(i*29+7) mod 256` and B is
6144 bytes of `(i*37+19) mod 256`.

**When:** two public `send` computations are started behind separate `Task.Join`
gates and released together, and the caller then reads the peer's parsed
`OUTBOUND` reports.

**Then:** each returned delivery-id binds to the peer-parsed message carrying
that exact id, each parsed payload equals its own caller input, and each message
has message-format `0` with no non-Data section. The two ids are distinct, so
the binding is order-independent. A peer report whose message equals neither
input, an unparseable message, or fewer than two complete messages is the
assertion's failure: the promise is complete messages at the loopback boundary,
not merely two writes.

### C2a

**An exhausted peer session window refuses a send before any Transfer, and a
reopened window lets the next send through unchanged.**

**Actor:** a Lean caller of `AmqpLeanIn.Client`.

**Given:** `peer.py amqp-window` completes Begin `0/64/64` and sends a handle-20
Flow with `next-incoming-id=0`, `incoming-window=0`, `next-outgoing-id=0`,
`outgoing-window=64`, `delivery-count=0`, and `link-credit=8`, so link credit is
positive while the session window is exhausted.

**When:** the caller connects, captures a first `send` of message A, releases the
peer over its piped control, waits for a public `receive` of the peer's inbound
barrier delivery, then sends distinct message B. The peer replies to the release
with a valid flow whose only changed session field is `incoming-window=1`, then
parses exactly one outbound Transfer.

**Then:** the first `send` returns exactly
`protocol(illegal-state, limit)` and wrote no Transfer; the second `send` returns
a delivery-id that equals the peer-parsed id, whose message-format is `0`, whose
payload equals B, and which carries no non-Data section. Both send results are
retained so the assertion is reached even when the first call incorrectly
succeeds. A connect failure, a failed barrier `receive`, or a missing peer report
is a setup failure.

### C2b

**A Flow without a numeric next-incoming-id after the peer's Begin is refused.**

**Actor:** a Lean caller of `AmqpLeanIn.Client`.

**Given:** `peer.py amqp-flow-missing-next-incoming` completes valid
Open/Begin/Attach setup and sends a handle-20 Flow whose `next-incoming-id` is
unset, with `incoming-window=64`, `next-outgoing-id=0`, `outgoing-window=64`,
`delivery-count=0`, and `link-credit=8`.

**When:** the caller calls `connect`.

**Then:** `connect` returns exactly `protocol(invalid-field, malformed)` and no
client, so the invalid field is refused before the session window or link credit
is applied. A returned client, or a refusal of another condition, is the
assertion's failure.

### C2c

**A Flow naming the peer's receiver endpoint requires a numeric
delivery-count.**

**Actor:** a Lean caller of `AmqpLeanIn.Client`.

**Given:** `peer.py amqp-flow-missing-delivery-count` completes valid setup and
sends a handle-20 Flow with all four mandatory session fields
(`next-incoming-id=0`, `incoming-window=64`, `next-outgoing-id=0`,
`outgoing-window=64`), `link-credit=8`, and `delivery-count` unset.

**When:** the caller calls `connect`.

**Then:** `connect` returns exactly `protocol(invalid-field, malformed)` and no
client. A returned client is the assertion's failure: the peer's count is
required, not substituted from the client's local delivery count.

### C2d

**A present peer link-credit value must be numeric.**

**Actor:** a Lean caller of `AmqpLeanIn.Client`.

**Given:** `peer.py amqp-flow-string-credit` completes valid setup and sends a
handle-20 Flow with all four mandatory session fields, `delivery-count=0`, and a
present `link-credit` encoded as the AMQP string `"8"`.

**When:** the caller calls `connect`.

**Then:** `connect` returns exactly `protocol(invalid-field, malformed)` and no
client. A framing-level malformed refusal or a returned client is the
assertion's failure. An absent or null `link-credit` is a different case — no
credit update — and is not this scenario.

### C2e

**A missing or nonnumeric mandatory session-window field on the peer's Begin or
Flow is refused as an invalid field, and every variant is asserted separately.**

**Actor:** a Lean caller of `AmqpLeanIn.Client`.

**Given:** `peer.py amqp-session-field-matrix` listens once and serves seven
consecutive TLS exchanges on that port. In the first six it completes valid
Open/Begin/Attach setup and sends a handle-20 receiver Flow with
`next-incoming-id=0`, `delivery-count=0`, `link-credit=8`, and numeric session
windows, except that exactly one of `next-outgoing-id`, `incoming-window`, and
`outgoing-window` is wrong: each is left unset in one exchange and encoded as
the AMQP string `"64"` in another. In the seventh it answers the caller's Begin
with an otherwise valid Begin whose `next-outgoing-id` is unset and whose
windows are numeric.

**When:** the caller invokes `connect("127.0.0.1", port, { caFile := ... })`
seven times, once per exchange, each against the same peer port.

**Then:** every call returns exactly `protocol(invalid-field, malformed)` and no
client. The caller first requires that exchange's exact peer report line — its
performative, the one wrong field, and whether it was unset or the string
`"64"` — then checks that exchange's `connect` result, so each of the seven
assertions is reached and reported on its own line. A report naming a different
field or marker is that exchange's setup failure, not its assertion. A returned
client, a framing-error refusal, or any other condition is that exchange's
assertion failure. If the peer does not report an exchange, that exchange is a
setup failure on its own line; the remaining exchanges still run.

Run it with `A1_CASE=C2e` through the focused command above.

### C2f

**A Flow whose handle does not name a retained peer route is refused with the
route's own typed error, and a valid handle-less session Flow updates the
session window a later send obeys.**

**Actor:** a Lean caller of `AmqpLeanIn.Client`.

**Given:** `peer.py amqp-flow-handle-routing` listens once and serves four
consecutive TLS exchanges. In each of the first three it completes otherwise
valid Open/Begin/Attach setup and sends one Flow whose mandatory session fields
are valid (`next-incoming-id=0`, `incoming-window=64`, `next-outgoing-id=0`,
`outgoing-window=64`) and which differs only in its handle: an unknown numeric
handle `99`, an AMQP string `"20"`, or no handle at all with `delivery-count=0`
and `link-credit=8` set. Each such Flow is followed by a valid handle-20 Flow
with `delivery-count=0` and `link-credit=8`. In the fourth it grants positive
sender credit, parses the caller's control Transfer, and then sends a handle-less
Flow with `next-incoming-id=1`, `incoming-window=0`, `next-outgoing-id=0`,
`outgoing-window=64`, and every link field unset, followed by a distinct inbound
barrier; after the caller's `REOPEN` line it sends a valid handle-20 Flow with
`next-incoming-id=1`, `incoming-window=64`, `next-outgoing-id=1`,
`outgoing-window=64`, `delivery-count=1`, and `link-credit=8`, followed by a
second barrier.

**When:** the caller connects once per routing exchange, requires that
exchange's exact `FLOW_SENT` report for the malformed Flow and then its exact
`CREDIT_FLOW_SENT` report for the following valid Flow before inspecting the
`connect` result. In the fourth it connects, sends `A1:C2f:control` and requires
the peer's parsed Transfer, receives the first barrier, calls public `send` with
`A1:C2f:blocked`, releases the peer, receives the second barrier, and sends
`A1:C2f:after-reopen`.

**Then:** the first `connect` returns exactly
`protocol(amqp:session:unattached-handle, illegalState)`, the second and third
exactly `protocol(invalid-field, malformed)`, and none returns a client. Each
routing exchange is asserted and reported on its own line; a peer report naming
a different handle, value, or type is that exchange's setup failure, and the
remaining exchanges still run. In the positive control the refused `send`
returns exactly `protocol(illegal-state, limit)` and the peer's report of
exactly the next Transfer carries `A1:C2f:after-reopen` and that send's returned
delivery-number. The observed control-then-after-reopen Transfer sequence is
the same-detector affirmative control showing the refused send wrote no
Transfer; no elapsed time is read. A missing or unparseable peer report is a
setup failure that never reached the assertion. Run it with `A1_CASE=C2f`.

### C3

**Two sequential sends are accounted exactly, an unsettled accepted disposition
records ID 0's outcome without settling it, and a later settled disposition moves
ID 0 to settled while retaining that outcome.**

**Actor:** a Lean caller of `AmqpLeanIn.Client`.

**Given:** `peer.py amqp-outcome-settlement` completes positive-credit setup,
reads the two Transfers the caller sends, and reports each parsed `OUTBOUND`
line with its delivery-number and four-octet tag. The caller's first message
carries `A1:C3:first` and the second `A1:C3:second`. The peer holds two distinct
barrier deliveries, `A1:C3:barrier-1` and `A1:C3:barrier-2`.

**When:** the caller sends both messages, binds each peer-parsed delivery-number
and tag to the id `send` returned and to the big-endian four-octet tag derived
from that id, then calls public `drain`. It tells the peer to continue over the
piped control line; the peer sends a receiver-role disposition with
`first=last=0`, `settled=false`, and the declared `accepted` state — descriptor
36 wrapping an empty list — followed by barrier 1. The caller calls `receive` and
then `accounting`. It then tells the peer to settle; the peer sends a
receiver-role disposition `first=last=0`, `settled=true`, with no state, followed
by barrier 2. The caller calls `receive` and finally `close`.

**Then:** `drain` reports exactly two outstanding records — ID 0 with tag
`00000000` and no outcome, ID 1 with tag `00000001` and no outcome — and no
settled record. The peer's first `DISPOSITION_SENT` line reports role
`receiver`, range `0..0`, `settled=False`, and the accepted-state marker; the
caller binds that range to its returned ID 0 and that marker to the value it
decoded from the wire. After `receive`, `accounting` reports both deliveries
outstanding, ID 0 with exactly
`some (.described (.ulong 36) (.list []))` and ID 1 with no outcome. The peer's
second `DISPOSITION_SENT` line reports role `receiver`, range `0..0`,
`settled=True`, and no state. The `Accounting` that `close` returns has ID 0
settled and retaining the accepted state, and ID 1 outstanding without one; each
entry's delivery-number, exact tag, and outcome are compared as a structure, not
by token presence. A peer that reports a different id, tag, role, range, or
state is the assertion's failure; a connect, send, or barrier failure is a setup
failure. Run it with `A1_CASE=C3`.

### C3a

**A disposition whose inclusive range runs from 1 to 0 is refused as an invalid
field, so the barrier delivery behind it is never returned.**

**Actor:** a Lean caller of `AmqpLeanIn.Client`.

**Given:** `peer.py amqp-reverse-range` completes positive-credit setup and reads
two Transfers. After the caller's control line it sends a receiver-role
disposition with `first=1`, `last=0`, `settled=true`, and no state, then one
valid barrier Transfer carrying `A1:C3a:barrier`.

**When:** the caller sends two messages, releases the peer, requires its
`DISPOSITION_SENT` line to report `receiver 1..0 True` with no state, then calls
public `receive`.

**Then:** `receive` returns exactly `protocol(invalid-field, malformed)` before
any range is applied. A returned message — the barrier — is the assertion's
failure, as is any other typed condition. A connect failure, a send failure, or a
peer report of a different disposition is a setup failure. Run it with
`A1_CASE=C3a`.

### C4

**After a fatal inbound frame, public close tears the channel down so the peer
sees EOF, reports the original typed failure, and a later accounting reports the
terminal close.**

**Actor:** a Lean caller of `AmqpLeanIn.Client`.

**Given:** `peer.py amqp-fatal-handle` completes positive-credit setup. After the
caller's control line it sends one channel-0 Transfer naming the peer handle
`99`, which no attached sender endpoint holds, and then reads the connection to
its end.

**When:** the caller requires the peer's `FATAL_SENT handle=99` report, calls
public `receive`, then public `close`, then public `accounting`.

**Then:** `receive` returns exactly
`protocol(amqp:session:unattached-handle, illegalState)` — the
`unattached-handle` session error the driver's inbound route reports with reason
class `illegalState`. `close` returns the complete stored error — the same
condition, reason class, and diagnostic message — the original stored failure
rather than a cleanup failure. The peer's bounded read reports exactly
`TEARDOWN eof`, observed only after the channel is closed through the writer; a
`TEARDOWN closed` or a missing report is the assertion's failure, not a setup
failure. `accounting` then returns exactly `Error.closed`. A delivered message,
another typed condition, or a client returned by `receive` is the assertion's
failure; a connect failure is a setup failure. Run it with `A1_CASE=C4`.
