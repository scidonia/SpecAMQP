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

## Running one scenario

The caller elaborates against the built `AmqpLeanIn` modules. The `lean`
interpreter needs the package's shared library and each dependency's shared
library loaded for LeanIn's native socket shim; the module build precedes the
caller, and the package is addressed explicitly because the caller runs from
`tests/channel`.
The command below runs F28; use another scenario identifier with the same
command to select a different case.

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#leanin --command bash -euc '
cd packages/amqp-leanin
LAKE_NO_CACHE=1 lake build
LAKE_NO_CACHE=1 lake build AmqpLeanIn.Error AmqpLeanIn.Channel
LAKE_NO_CACHE=1 lake build AmqpLeanIn:shared
cd tests/channel
L=$PWD/../../../../lean/.lake/amqp-leanin/packages/LeanIn/.lake/build/lib
S=$PWD/../../../../lean/.lake/amqp-leanin/packages/sc_tls/.lake/build/lib
A=$PWD/../../../../lean/.lake/amqp-leanin/build/lib
F2_CASE=F28 LAKE_NO_CACHE=1 lake --dir ../.. env lean \
  --load-dynlib="$S/libopenssl.so" --load-dynlib="$S/libtls_Tls.so" \
  --load-dynlib="$L/libnetuv.so" --load-dynlib="$L/libleanin_LeanIn.so" \
  --load-dynlib="$A/libamqp_x2dleanin_AmqpLeanIn.so" --run driver.lean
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

