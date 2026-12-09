# Channel contract

`AmqpLeanIn.Channel` is one connected peer behind an opaque handle: `connect`
by host and port, `write` a complete buffer, `readExact` a requested byte
count, and `close`. Every failure is a typed `AmqpLeanIn.Error`, so a caller
branches on the constructor instead of reading a diagnostic string.

These scenarios drive that public boundary only. The actor is a compiled Lean
caller, `driver.lean`, started with `F2_CASE` naming one scenario. The peer is
the independent Python standard-library listener `peer.py`; certificate and key
material is the fixed PEM set under `fixtures/`. Nothing here reaches a
non-loopback address, generates a certificate, or asserts on elapsed time. A
peer socket timeout only bounds teardown.

## Framing and fixed buffers

A request and a response are a big-endian 32-bit byte count followed by exactly
that many payload bytes. F21's request payload is the fixed 37 bytes
`(11 * i + 5) mod 256`; its response payload is the fixed 32 bytes
`(7 * i + 3) mod 256`. The two sequences differ, so the response relation
cannot be satisfied by an echo of the request. The caller renders bytes as
lowercase hex only to carry them through a text line; both sides of each
relation are byte sequences, and the comparison is equality of the whole
sequence.

F26 and F27 reuse F21's request payload as the framed control payload. F27
also writes a distinct fixed sentinel payload before close; the peer counts
those bytes in the same post-request `extra` counter, acknowledges their
contents and counted size, and later reports the final counter. F27's
post-close probe payload is fixed at 23 bytes `(13 * i + 9) mod 256`, distinct
from both the control and sentinel buffers.

F34 and F35 use the same fixed F21 control payload for the Given exchange.
Only F35 uses the fixed 23-byte probe, distinct from that control, for its
post-release operation; F34 calls `Channel.close` and has no probe.

F37's payload is not a constant: its length is derived from the two capacities
its own scenario validates — the peer-reported send cap and the reported
receive buffer — and its content is the fixed 256-byte cycle
`(41 * i + 11) mod 256` repeated. Its short prefix is the first 1024 bytes of
that payload, fixed here and in `peer.py`.

## Running one scenario

The caller elaborates against the built `AmqpLeanIn` modules. The `lean`
interpreter needs each dependency's shared library loaded for LeanIn's native
socket shim; the module build precedes the caller, and the package is addressed
explicitly because the caller runs from `tests/channel`. The package's own
shared library is not used: its link would pull the root `Client:shared`
target, whose `Client/Test/*` consumers each define `main` and therefore fail
with duplicate symbols, as `../client/client-contract.md` records. The
dependency copies the shell provisions carry sources but no build output, so
the command builds their shared libraries before the caller runs.
The command below runs F28; use another scenario identifier with the same
command to select a different case.

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#leanin --command bash -euc '
cd packages/amqp-leanin
LAKE_NO_CACHE=1 lake build
LAKE_NO_CACHE=1 lake build AmqpLeanIn.Error AmqpLeanIn.Channel
D=../../lean/.lake/amqp-leanin/packages
(cd "$D/LeanIn" && LAKE_NO_CACHE=1 lake build LeanIn:shared)
(cd "$D/sc_tls" && LAKE_NO_CACHE=1 lake build Tls:shared && \
  LAKE_NO_CACHE=1 lake build openssl:shared)
cd tests/channel
L=$PWD/../../../../lean/.lake/amqp-leanin/packages/LeanIn/.lake/build/lib
S=$PWD/../../../../lean/.lake/amqp-leanin/packages/sc_tls/.lake/build/lib
F2_CASE=F28 LAKE_NO_CACHE=1 lake --dir ../.. env lean \
  --load-dynlib="$S/libopenssl.so" --load-dynlib="$S/libtls_Tls.so" \
  --load-dynlib="$L/libnetuv.so" --load-dynlib="$L/libleanin_LeanIn.so" \
  --run driver.lean
'
```

Exit status 0 means the scenario's `Then` holds, 1 means its own assertion
failed, and 2 means a setup failure that never reached the assertion.

### F21

**A verified trusted exchange carries both buffers unchanged.**

**Actor:** a compiled caller of `AmqpLeanIn.Channel`.

**Given:** `peer.py tls-exchange` is ready on `127.0.0.1`, presenting
`fixtures/trusted-leaf.pem` and `fixtures/trusted-leaf-key.pem` signed by
`fixtures/trusted-ca.pem`, and the caller trusts that CA file.

**When:** the caller invokes
`connect("127.0.0.1", port, { caFile := some "fixtures/trusted-ca.pem" })`,
`write`s the framed request, then `readExact`s the framed response length.

**Then:** connect, write and read all succeed; the peer's parsed request
payload equals the caller's request payload; the caller's returned response
payload equals the peer's sent response payload; and the response's length
prefix names the response payload's size. The peer reports what it parsed from
the TLS stream, so the request relation is not an echo of what the caller says
it sent.


### F22

**A chain outside the configured trust root is refused.**

**Actor:** a compiled caller of `AmqpLeanIn.Channel`.

**Given:** `peer.py tls-handshake` is ready on `127.0.0.1`, presenting
`fixtures/untrusted-leaf.pem` and its key, signed by `fixtures/untrusted-ca.pem`,
while the caller trusts only `fixtures/trusted-ca.pem`.

**When:** the caller invokes
`connect("127.0.0.1", port, { caFile := some "fixtures/trusted-ca.pem" })` once.

**Then:** the result is `.error (.tls (.connect _))`, asserted structurally
without inspecting the diagnostic. If a Channel is returned unexpectedly, the
caller closes it before evaluating the assertion.


### F23

**A trusted chain without the requested host identity is refused.**

**Actor:** a compiled caller of `AmqpLeanIn.Channel`.

**Given:** `peer.py tls-handshake-localhost` binds every loopback address the
system resolver returns for `localhost` and presents
`fixtures/mismatch-leaf.pem` and its key, signed by `fixtures/trusted-ca.pem`
but carrying no DNS identity for `localhost`. The caller trusts that CA file.

**When:** the caller invokes
`connect("localhost", port, { caFile := some "fixtures/trusted-ca.pem" })` once.

**Then:** the result is `.error (.tls (.connect _))`, asserted structurally. If
a Channel is returned unexpectedly, the caller closes it before evaluating the
assertion.


### F24

**A read that exhausts its budget fails as a net deadline and leaves the
channel closed.**

**Actor:** a compiled caller of `AmqpLeanIn.Channel`.

**Given:** `peer.py tls-withhold` is ready on `127.0.0.1`, presenting
`fixtures/trusted-leaf.pem` and `fixtures/trusted-leaf-key.pem` signed by
`fixtures/trusted-ca.pem`, and the caller trusts that CA file. The peer
completes the TLS handshake and then sends no application byte until it is
told to release. The caller supplies a `HarnessClock` through
`connect("127.0.0.1", port, { caFile := some ..., clock := some ... })` and a
1000 ms budget through `readExact`'s `OperationOptions.timeout`.

**When:** the caller connects, starts `readExact` for the framed response
length as a task over the open channel, and waits until that task has yielded
with the peer still withholding bytes. Then the caller advances the
`HarnessClock` past the 1000 ms budget, releases the peer's fixed framed
response, and issues a second public `readExact` for one byte on the same
handle. A test-owned timer is scheduled on the same clock immediately before
the advance, so an implementation that ignores the option still has an instant
to advance to.

**Then:** the first `readExact` returns exactly `.error (.net .deadline)`, and
the later `readExact` returns exactly `.error (.net .closed)`; both
constructors are matched structurally and no diagnostic string is inspected. A
successful read, a short buffer, a closed-but-different constructor, or any
other error fails the assertion. The peer must report its release and
teardown; a missing handshake, a missing or rejected release, or a missing
teardown line is a setup failure that never reached the assertion. The
scenario asserts the typed timeout and the terminal close; it does not
establish the internal partial-accumulation branch, because no public reading
distinguishes bytes the peer has sent from bytes the accumulator has consumed.
The 1000 ms budget is one budget for the whole `readExact`, not one per
accumulated chunk. No assertion reads elapsed time; the peer's socket timeout
only bounds setup and teardown.


### F25

**A stop that resolves during a read fails as a net cancellation and leaves
the channel closed.**

**Actor:** a compiled caller of `AmqpLeanIn.Channel`.

**Given:** `peer.py tls-withhold` is ready on `127.0.0.1`, presenting
`fixtures/trusted-leaf.pem` and `fixtures/trusted-leaf-key.pem` signed by
`fixtures/trusted-ca.pem`, and the caller trusts that CA file. The peer
completes the TLS handshake and then sends no application byte until it is
told to release. The caller holds an unresolved `Task.Task Unit` and supplies
it through `readExact`'s `OperationOptions.stop`; no `HarnessClock` is
supplied and no budget is asserted.

**When:** the caller connects, starts `readExact` for the framed response
length as a task over the open channel, and waits until that task has yielded
with the peer still withholding bytes. Then the caller resolves that same stop
handle, releases the peer's fixed framed response, and issues a second public
`readExact` for one byte on the same handle.

**Then:** the first `readExact` returns exactly `.error (.net .cancelled)`,
and the later `readExact` returns exactly `.error (.net .closed)`; both
constructors are matched structurally and no diagnostic string is inspected. A
successful read, a short buffer, a closed-but-different constructor, or any
other error fails the assertion. The peer must report its release and
teardown; a missing handshake, a missing or rejected release, or a missing
teardown line is a setup failure that never reached the assertion. The
scenario asserts the typed cancellation and the terminal close; it does not
establish the internal partial-accumulation branch, because no public reading
distinguishes bytes the peer has sent from bytes the accumulator has consumed,
and it makes no elapsed-time assertion.


### F26

**An orderly close sends TLS close-notify and the peer observes clean TLS EOF.**

**Actor:** a compiled caller of `AmqpLeanIn.Channel`.

**Given:** `peer.py tls-close` is ready on `127.0.0.1`, presenting
`fixtures/trusted-leaf.pem` and `fixtures/trusted-leaf-key.pem` signed by
`fixtures/trusted-ca.pem`, and the caller trusts that CA file. The peer
completes the TLS handshake, parses the caller's fixed framed request, returns
its fixed framed response, and then reads the caller's application data with
ragged-EOF suppression disabled.

**When:** after that exchange has succeeded, the caller invokes public
`Channel.close` once and waits for the peer's terminal close report.

**Then:** the captured close result is `.ok ()`, checked structurally, and the
peer reports a `CLOSE clean` terminal report only after its TLS `recv()`
returns `b''`. The report's trailing `extra=<n>` count is carried as diagnostic
text and is not asserted: the same counter is affirmatively controlled by F27,
so this scenario asserts only that the connection ended cleanly. A close that
returns any error is an assertion failure even if the peer's terminal report is
missing; if close succeeds but the terminal report is missing, that is a setup
failure because the peer outcome could not be observed. A peer report of
abrupt EOF or a socket error fails the assertion.
The observation binds the peer's clean TLS EOF to this caller's connection; it
does not claim that the peer acknowledged the close, that shutdown was
mutual, or that any session or resource was reclaimed. No assertion reads
elapsed time, and the peer's socket timeout only bounds setup and teardown.


### F27

**A post-close write returns `.net.closed`; the peer receives no additional application bytes before clean TLS EOF.**

**Actor:** a compiled caller of `AmqpLeanIn.Channel`.

**Given:** `peer.py tls-close` is ready on `127.0.0.1`, presenting
`fixtures/trusted-leaf.pem` and `fixtures/trusted-leaf-key.pem` signed by
`fixtures/trusted-ca.pem`, and the caller trusts that CA file. The caller holds
a fixed control payload and distinct fixed sentinel and probe payloads. After
parsing the framed control request and returning its fixed framed response,
the peer counts every later application byte in `extra`. It first reads the
known sentinel size, adds those bytes to `extra`, and acknowledges the parsed
sentinel and resulting count; it then continues counting application bytes
until the connection terminates.

**When:** the caller writes the framed control payload, reads the peer's fixed
framed response, writes the sentinel and waits for its acknowledgement, invokes
public `Channel.close` and waits for it to complete, then attempts one
sequential public `Channel.write` of the probe payload on the same handle.

**Then:** the peer's parsed control payload equals the caller's control buffer;
the peer's sentinel acknowledgement equals the caller's sentinel and reports
`extra` equal to the sentinel's size, affirmatively exercising the same counter
used for the terminal report; the close result is `.ok ()`; the second write
is exactly `.error (.net .closed)`; and the peer reports `CLOSE clean
extra=<sentinel size>`. A different post-close result, a final count other than
the sentinel size, or a peer terminal report of abrupt EOF or a socket error
fails the assertion. If close or the post-close write already mismatches this
outcome, that is an assertion failure even when the terminal peer report is
missing; otherwise a missing terminal report is a setup failure. A missing or
incorrect sentinel acknowledgement is also a setup failure because the
affirmative counter control was not established. The caller-side closed result
is the post-close refusal evidence: this does not claim that the peer can
observe application bytes after its close-notify boundary, and covers only a
write begun after `close` has returned, not one racing close.


### F28

**An incomplete TLS read after an abrupt transport close is a typed TLS I/O error.**

**Actor:** a compiled caller of `AmqpLeanIn.Channel`.

**Given:** `peer.py tls-truncate` is ready on `127.0.0.1`, presenting
`fixtures/trusted-leaf.pem` and `fixtures/trusted-leaf-key.pem` signed by
`fixtures/trusted-ca.pem`, and the caller trusts that CA file. After the TLS
handshake, the peer sends the fixed seven-byte plaintext `short!!`, detaches
the TLS socket without sending `close_notify`, closes the underlying TCP socket,
and reports `ABRUPT 7`. The caller requests 16 bytes.

**When:** the caller invokes
`connect("127.0.0.1", port, { caFile := some "fixtures/trusted-ca.pem" })`,
then calls `readExact` for 16 bytes.

**Then:** `readExact` returns `.error (.tls (.io _))`, checked by matching both
constructors; a successful short buffer or any other error fails the assertion.
The caller waits for the peer's `ABRUPT 7` report before evaluating the result,
so the peer's completion signal is a setup barrier, not the verdict. The
30-second peer socket timeout is only a setup/teardown watchdog; the assertion
uses neither elapsed time nor random input.


### F29

**A write deadline that fires during a pending write fails as a net deadline,
closes the channel, and tears the connection down.**

**Actor:** a compiled caller of `AmqpLeanIn.Channel`.

**Given:** `peer.py tls-backpressure` is ready on `127.0.0.1`, presenting
`fixtures/trusted-leaf.pem` and `fixtures/trusted-leaf-key.pem` signed by
`fixtures/trusted-ca.pem`, and the caller trusts that CA file. Before
`listen`, the peer sets `SO_RCVBUF` to 2048 and Linux `TCP_MAXSEG` to 536 so
the accepted stream's receive capacity cannot absorb the caller's payload.
After the handshake it reads a fixed short prefix of 1024 application bytes,
stops reading, and reports `PREFIX <hex>` with exactly those parsed bytes. The
caller supplies a driver-authored `Runtime.Clock` through
`connect("127.0.0.1", port, { caFile := some ..., clock := some ... })`. That
clock's `schedule` records the requested fire together with its cancellation
token, and the driver's explicit trigger runs a recorded fire only while its
token is unset. The caller supplies a fixed nonzero 1000 ms budget through
`write`'s `OperationOptions.timeout`.

**When:** the caller connects, starts the public 64 KiB `write` as its own
task, and waits for the peer's `PREFIX`. It requires the parsed prefix to equal
the first 1024 bytes of its own payload and requires that the public write
task's `Join` cell is still unresolved. Only then does it invoke the stored
deadline fire, send `DRAIN` to the peer, and await the public write result. It
then attempts one sequential public `write` of a distinct fixed probe payload
on the same handle. No `HarnessClock` is used, and no deadline is fabricated
when the implementation armed none: the trigger does nothing in that case and
`DRAIN` still lets the write settle so its result is the assertion's verdict.

**Then:** the public write returns `.error (.net .deadline)` when the teardown
close succeeds, or `.net (.io message)` when that close fails. The aggregate is
accepted only when `message` is exactly a primary trigger text, the marker
`; closing the TLS stream also failed: `, and a nonempty cleanup failure text
in that order: the text before the marker contains `deadline` and not `cancel`,
and the text after it is nonempty. Any other first result, including a success,
a different constructor, or an `.net .io` message whose primary names
cancellation, whose marker does not occur exactly once, or whose cleanup suffix
is empty, fails the assertion. The later write returns exactly
`.error (.net .closed)`; and the peer reports connection teardown as either
`CLOSE clean ...` (TLS EOF) or `CLOSE abrupt ...` (abrupt transport end). The
scenario does not force the exceptional cleanup-failure branch; it observes
whichever teardown the close produces and accepts the aggregate only in the
relation above. A resolved write cell
before the trigger, a missing or mismatched `PREFIX`, a rejected `DRAIN`, or a
missing handshake is a setup failure that never reached the assertion. The
scenario does not claim the interrupted write sent zero bytes, does not require
`close_notify`, and makes no post-close-notify visibility claim; raw
cancellation of the public write task after its child was spawned is outside
this contract. It makes no elapsed-time assertion: the peer's socket timeout
and the pipe wait only bound setup and teardown. If the socket close fails and
the native send never settles, that rare unbounded child is accepted rather
than turned into a scenario outcome.


### F30

**A stop that resolves during a pending write fails as a net cancellation,
closes the channel, and tears the connection down.**

**Actor:** a compiled caller of `AmqpLeanIn.Channel`.

**Given:** the same `peer.py tls-backpressure`, constrained receive capacity,
trusted fixtures, fixed 64 KiB payload, prefix comparison, and unresolved
public-write cell gate as F29. The caller supplies an unresolved
`Task.Task Unit` through `write`'s `OperationOptions.stop`; no injected clock is
used and no budget is asserted.

**When:** the caller connects, starts the public 64 KiB `write` as its own
task, and waits for the peer's `PREFIX`. After the parsed prefix equals its own
payload's first bytes and the public write task's `Join` cell is still
unresolved, it resolves that same stop handle, sends `DRAIN` to the peer, and
awaits the public write result. It then attempts one sequential public `write`
of the distinct fixed probe payload on the same handle.

**Then:** the public write returns `.error (.net .cancelled)` when the teardown
close succeeds, or `.net (.io message)` when that close fails. The aggregate is
accepted only when `message` is exactly a primary trigger text, the marker
`; closing the TLS stream also failed: `, and a nonempty cleanup failure text
in that order: the text before the marker contains `cancel` and not `deadline`,
and the text after it is nonempty. Any other first result, including a success,
a different constructor, or an `.net .io` message whose primary names the
deadline, whose marker does not occur exactly once, or whose cleanup suffix is
empty, fails the assertion. The later write returns exactly
`.error (.net .closed)`; and the peer reports connection teardown as either
`CLOSE clean ...` or `CLOSE abrupt ...`. The scenario does not force the
exceptional cleanup-failure branch; it observes whichever teardown the close
produces and accepts the aggregate only in the relation above. A resolved write cell
before the trigger, a missing or mismatched `PREFIX`, a rejected `DRAIN`, or a
missing handshake is a setup failure that never reached the assertion. The
scenario does not claim the interrupted write sent zero bytes, does not require
`close_notify`, and makes no post-close-notify visibility claim; raw
cancellation of the public write task after its child was spawned is outside
this contract. It makes no elapsed-time assertion.


### F31

**An already-expired connection budget does not hand out a Channel.**

**Actor:** a compiled caller of `AmqpLeanIn.Channel`.

**Given:** `peer.py plain` has reported its listen port, so a TCP connect would
succeed immediately.

**When:** the caller invokes
`connect("127.0.0.1", port, { timeout := some 0 })` once.

**Then:** the result is `.error (.net .deadline)`, asserted structurally. If a
Channel is returned unexpectedly, the caller closes it before evaluating the
assertion.


### F32

**An already-resolved stop cancels the connection attempt.**

**Actor:** a compiled caller of `AmqpLeanIn.Channel`.

**Given:** `peer.py plain` has reported its listen port, and the caller holds a
`Task.Task Unit` whose cell is already resolved.

**When:** the caller invokes
`connect("127.0.0.1", port, { stop := some completedStop })` once.

**Then:** the result is `.error (.net .cancelled)`, asserted structurally. If a
Channel is returned unexpectedly, the caller closes it before evaluating the
assertion.


### F33

**A stop resolved during an in-flight TLS handshake cancels the attempt and
closes the late stream.**

**Actor:** a compiled caller of `AmqpLeanIn.Channel`.

**Given:** `peer.py tls-hello-gate` is ready on `127.0.0.1`, presenting
`fixtures/trusted-leaf.pem` and `fixtures/trusted-leaf-key.pem` signed by
`fixtures/trusted-ca.pem`, and the caller trusts that CA file. The peer accepts
the TCP connection and reports `CLIENT_HELLO` once it has observed the client's
complete TLS ClientHello record; it sends no server handshake bytes until it
receives `RELEASE` on its standard input. The caller holds an unresolved
`Task.Task Unit` and supplies it through
`connect("127.0.0.1", port, { caFile := some "fixtures/trusted-ca.pem",
stop := some task })`; no caller timeout is supplied.

**When:** the caller starts the public `connect` as its own task and waits for
the peer's `CLIENT_HELLO`. Only then does it resolve that same stop handle,
record whether the public connect task's `Join` cell has already resolved, and
send `RELEASE` regardless; the peer completes the TLS handshake on that same
connection. The caller awaits the public connect result and the peer's terminal
report.

**Then:** the public result is exactly `.error (.net .cancelled)`, checked
structurally without inspecting any diagnostic, and the peer reports
`CLOSE clean extra=0` only after its TLS `recv()` returns `b''`. Successful
late TLS establishment must be closed before `connect` returns cancellation. If
`connect` returns a Channel instead of a typed error, the caller uses public
`Channel.close` before evaluating the typed result, so no stream is left open;
the typed-result mismatch remains the scenario's own assertion failure. A
different typed result, including a Channel, fails the assertion. A connect
task that resolves before `RELEASE`, or a handshake aborted after the stop,
also fails the assertion: the peer is released and its terminal report is
collected regardless, so that failure is observed rather than mistaken for
setup. A peer report of abrupt EOF or a socket error fails the assertion; a
missing peer terminal report with an otherwise matching result is a setup
failure because the peer outcome could not be observed. A missing peer
readiness or `CLIENT_HELLO` before the stop is a setup failure that never
reached the assertion, and a rejected `RELEASE` is a setup failure because the
release never reached the peer. The scenario does not force the cleanup-failure
branch, does not supply a simultaneous deadline, and makes no elapsed-time
assertion; the peer's socket timeout only bounds teardown.


### F34

**A public close after the opening call's runtime loop has been released
reports `.net.closed`.**

**Actor:** a compiled caller of `AmqpLeanIn.Channel`.

**Given:** `peer.py tls-close` is ready on `127.0.0.1`, presenting
`fixtures/trusted-leaf.pem` and `fixtures/trusted-leaf-key.pem` signed by
`fixtures/trusted-ca.pem`, and the caller trusts that CA file. No
default-context `LeanIn.Runtime.Listener` is bound in the caller; the
independent `peer.py tls-close` listener remains active. Inside one public
`Runtime.run`, the caller connects with
`{ caFile := some "fixtures/trusted-ca.pem" }`, writes the framed control
payload, reads the peer's fixed framed response, and returns that same
Channel; the peer's parsed request must equal the caller's control payload.
That `Runtime.run` call creates and releases the runtime loop it drives, so the
returned handle outlives the loop that opened its connection.

**When:** the caller invokes public `Channel.close` on that same Channel inside
a later public `Runtime.run`.

**Then:** the close result is exactly `.error (.net .closed)`, checked
structurally without inspecting any diagnostic. `.ok ()`, `.tls.io`, any other
typed error, and a setup failure that never reached the close are not a pass.
A failed Given exchange, a Channel that was not returned, or a request
mismatch is a setup failure that never reached the assertion. The peer is only
needed to establish the trusted TLS channel and the fixed exchange: the peer's
terminal condition is cleanup rather than an assertion, and this scenario makes
no close-notify, peer byte-count, or resource-reclamation claim and asserts
nothing about elapsed time.

### F35

**A public write after the opening call's runtime loop has been released
reports `.net.closed`.**

**Actor:** a compiled caller of `AmqpLeanIn.Channel`.

**Given:** a fresh, independent execution of `peer.py tls-close` is ready on
`127.0.0.1`, presenting `fixtures/trusted-leaf.pem` and
`fixtures/trusted-leaf-key.pem` signed by `fixtures/trusted-ca.pem`, and the
caller trusts that CA file. No default-context `LeanIn.Runtime.Listener` is
bound in the caller; the independent `peer.py tls-close` listener remains
active. Inside one public `Runtime.run`, the caller connects with
`{ caFile := some "fixtures/trusted-ca.pem" }`, writes the framed control
payload, reads the peer's fixed framed response, and returns that same
Channel; the peer's parsed request must equal the caller's control payload.
That `Runtime.run` call creates and releases the runtime loop it drives, so the
returned handle outlives the loop that opened its connection. This execution
does not reuse another scenario's Channel or teardown state.

**When:** the caller invokes one public `Channel.write` with the fixed 23-byte
probe payload `(13 * i + 9) mod 256`, distinct from the control payload, on
that same Channel inside a later public `Runtime.run`.

**Then:** the write result is exactly `.error (.net .closed)`, checked
structurally without inspecting any diagnostic. `.ok ()`, `.tls.io`, any other
typed error, and a setup failure that never reached the write are not a pass.
A failed Given exchange, a Channel that was not returned, or a request
mismatch is a setup failure that never reached the assertion. The peer is only
needed to establish the trusted TLS channel and the fixed exchange: this
scenario makes no close-notify, peer byte-count, or resource-reclamation claim
and asserts nothing about elapsed time.

### F36

**A public close of a live channel with an in-flight write reports the stream's
own TLS I/O failure rather than `.net.closed`.**

**Actor:** a compiled caller of `AmqpLeanIn.Channel`.

**Given:** `peer.py tls-backpressure` is ready on `127.0.0.1`, presenting
`fixtures/trusted-leaf.pem` and `fixtures/trusted-leaf-key.pem` signed by
`fixtures/trusted-ca.pem`, and the caller trusts that CA file. Before `listen`,
the peer constrains the accepted stream's receive capacity exactly as F29 does,
with `SO_RCVBUF` 2048 and Linux `TCP_MAXSEG` 536. After the handshake it reads
a fixed short prefix of 1024 application bytes, reports `PREFIX <hex>` with
exactly those parsed bytes, and then stops reading until `DRAIN` arrives on its
standard input. The caller uses F29's fixed 64 KiB payload and supplies no
operation budget and no stop; it binds a loopback listener before the entry, so
the one `Runtime.run` it drives keeps that default-context loop live for the
whole scenario.

**When:** inside that one public `Runtime.run`, the caller connects with
`{ caFile := some "fixtures/trusted-ca.pem" }`, starts the public 64 KiB
`write` as its own task, and waits for the peer's `PREFIX`. It requires the
parsed prefix to equal the first 1024 bytes of its own payload and requires that
the public write task's `Join` cell is still unresolved. Only then does it
invoke public `Channel.close` once on that same live channel, and only after
that close returns does it send `DRAIN` to the peer.

**Then:** the close result is exactly `.error (.tls (.io _))`, checked by
matching both constructors without inspecting the diagnostic: a successful
close, `.error (.net .closed)`, or any other typed error fails the assertion.
The retained TCP client's typed close is the idempotent success a still-live
loop reports, so the stream's I/O failure is not reclassified as `.net.closed`.
The peer's terminal report is observed only after the close returns; it may
report a clean or abrupt transport end, and neither kind changes the assertion,
because a stream close that fails this way sends no `close_notify`. A missing
terminal report with an otherwise matching close is a setup failure because the
peer outcome could not be observed. A resolved write cell before the close, a
missing or mismatched `PREFIX`, or a missing handshake is a setup failure that
never reached the assertion. The scenario does not assert the in-flight write's
own result, does not claim the stream was reclaimed, and makes no elapsed-time
assertion: the peer's socket timeout and the close's own teardown bounds only
bound setup and teardown, and nothing here reads a clock or randomizes input.

### F37

**A TLS I/O failure of a pending public write leaves the channel terminal, so
the next zero-length read reports `.net.closed`.**

**Actor:** a compiled caller of `AmqpLeanIn.Channel`.

**Given:** `peer.py tls-reset` is ready on `127.0.0.1`, presenting
`fixtures/trusted-leaf.pem` and `fixtures/trusted-leaf-key.pem` signed by
`fixtures/trusted-ca.pem`, and the caller trusts that CA file. Before `listen`,
the peer sets the listening socket's `SO_RCVBUF` to the fixed constraint 2048,
which the accepted connection inherits. After the TLS handshake it reports that
accepted socket's actual `SO_RCVBUF` as `RCVBUF <n>`, reports the kernel's
send-buffer autotuning cap as `SNDCAP <n>`, reads exactly the caller's fixed
1024-byte prefix, and reports `PREFIX <hex>` with exactly those parsed bytes;
it then sends nothing until an `ABORT` line arrives on its standard input.

The caller validates that report against the configured constraint: a missing,
non-numeric, zero, or below-constraint `RCVBUF` is a setup failure. The peer
reads `/proc/sys/net/ipv4/tcp_wmem` exactly once per run and reports its third
whitespace-separated field as `SNDCAP <n>` when that field is a positive
integer, and as `SNDCAP invalid` otherwise; the caller consumes and validates
that report and never reads the filesystem itself. A missing, non-numeric,
zero, or otherwise non-positive `SNDCAP` is a setup failure. The caller
computes `recvCap = 2 * reported SO_RCVBUF`, the kernel's receive
budget for that user-visible value, and sizes a payload strictly greater than
`sndCap + recvCap + 1 MiB`. The payload is the fixed 256-byte cycle
`(41 * i + 11) mod 256` repeated: the caller doubles that cycle until the
whole buffer is strictly larger than the bound, so the length is a power of
two fixed by the two validated capacities rather than by a constant. The
caller binds a loopback `Runtime.Listener` before the entry, so the one
`Runtime.run` it drives keeps its default-context loop live for the whole
scenario.

**When:** inside that one public `Runtime.run`, the caller connects with
`{ caFile := some "fixtures/trusted-ca.pem" }`, starts the public `write` of
that capacity-sized payload as its own task, and waits for the peer's
`PREFIX`. It requires the parsed prefix to equal the first 1024 bytes of its
own payload and requires the public write task's `Join` cell to be still
unresolved. Only then does it send `ABORT` to the peer, wait for the peer's
terminal `ABORTED` report, and await the public write result. On `ABORT` the
peer detaches TLS without `close_notify`, applies abortive `SO_LINGER(1, 0)`
to the raw socket, and closes it, so the connection ends with a TCP reset. The
caller does not invoke `Channel.close` between the write and the zero-length
read.

**Then:** the public write returns exactly `.error (.tls (.io _))`, checked by
matching both constructors. Immediately afterwards, with no `Channel.close`
between them, the caller invokes public `Channel.readExact channel 0` on that
same Channel, and that result is exactly `.error (.net .closed)`, again
checked structurally: a successful empty read, any other typed error, or a
setup failure that never reached the assertion is not a pass. A resolved write
cell before `ABORT` is an assertion failure, not a setup skip: the validated
capacities and the exact prefix are what keep the write pending, so a write
that completes before the reset contradicts the scenario. A missing or
mismatched `PREFIX`, a missing handshake or capacity report, an invalid
capacity input, a rejected `ABORT`, or a missing terminal `ABORTED` report is
a setup failure because the scenario's precondition or the peer outcome could
not be observed. The scenario asserts the channel's terminal lifecycle, not
the reset transport: it makes no claim about how many bytes the failed write
sent, no `close_notify`, no byte-count, and no elapsed-time assertion; the
peer's socket timeout only bounds setup and teardown, and nothing here reads a
clock or randomizes input.

### F38

**A public close that wins the channel's terminal claim makes a pending
capacity-bound public write report `.net.closed` rather than its own later
`.tls.io`.**

**Actor:** a compiled caller of `AmqpLeanIn.Channel`.

**Given:** `peer.py tls-reset` is ready on `127.0.0.1`, presenting
`fixtures/trusted-leaf.pem` and `fixtures/trusted-leaf-key.pem` signed by
`fixtures/trusted-ca.pem`, the caller trusts that CA file, and before `listen`
the peer sets the listening socket's `SO_RCVBUF` to the fixed constraint 2048,
which the accepted connection inherits. After the TLS handshake the peer
reports that accepted socket's actual `SO_RCVBUF` as `RCVBUF <n>`, reports the
kernel's send-buffer autotuning cap as `SNDCAP <n>`, reads the caller's fixed
1024-byte prefix, and reports `PREFIX <hex>` with exactly those parsed bytes;
it then sends nothing until an `ABORT` line arrives on its standard input.

The caller validates `RCVBUF` against the configured constraint, a missing,
non-numeric, zero, or below-constraint value being a setup failure, and
consumes the peer's `SNDCAP` report without reading the filesystem itself: a
missing, non-numeric, zero, or otherwise non-positive value is a setup failure.
The peer reads the third whitespace-separated field of
`/proc/sys/net/ipv4/tcp_wmem` exactly once per run and reports it as
`SNDCAP <n>` only when it is a positive integer. The caller computes
`recvCap = 2 * reported SO_RCVBUF`, the kernel's receive budget for that
user-visible value, and sizes the same fixed-cycle payload strictly greater
than `sndCap + recvCap + 1 MiB`, doubling the 256-byte cycle, so the length is
fixed by the two validated capacities rather than by a constant. It binds a
loopback `Runtime.Listener` before the entry, so the one `Runtime.run` it drives
keeps its default-context loop live.

**When:** inside that one public `Runtime.run`, the caller connects with
`{ caFile := some "fixtures/trusted-ca.pem" }`, starts the public `write` of
that payload as its own task, waits for the peer's `PREFIX`, requires the parsed
prefix to equal the first 1024 bytes of its own payload, and requires the public
write task's `Join` cell to be still unresolved. It then invokes public
`Channel.close` on that same Channel and awaits it before sending `ABORT` to
the peer, so the close holds the channel's terminal claim before any send
failure is observed or handled. Only after the close returns does it send
`ABORT`,
wait for the peer's terminal `ABORTED` report, and then await the in-flight
public write's result. On `ABORT` the peer detaches TLS without `close_notify`,
applies abortive `SO_LINGER(1, 0)` to the raw socket, and closes it, so the
connection ends with a TCP reset. The close's own result is recorded in the
result line as setup/control and is not asserted.

**Then:** the in-flight public write returns exactly `.error (.net .closed)`,
checked structurally: `.tls (.io _)`, any other typed error, `.ok`, or a setup
failure that never reached the assertion is not a pass. The write failure is
delivered after the close already took the channel terminal, so the write joins
that teardown instead of reporting its own `.tls.io`. A missing or mismatched
`PREFIX`, a missing handshake or capacity report, an invalid capacity input, a
write cell already resolved before the close, a rejected `ABORT`, or a missing
terminal `ABORTED` report is a setup failure because the scenario's
precondition or the peer outcome could not be observed. The scenario asserts
this one non-owner write outcome: it makes no claim about the close's own
result, no byte-count, and no elapsed-time assertion; the peer's socket timeout
and the close's own teardown bound only bound setup and teardown, and nothing
here reads a clock or randomizes input.
