# Channel contract

`AmqpLeanIn.Channel` is one connected peer behind an opaque TLS carrier:
`Channel.client` and `Channel.server` run a sc_tls record session on a
`PinnedConn` owner lane, `read` and `write` move whole buffers of plaintext,
`shutdown` sends this side's `close_notify`, `close` terminates the handle, and
every failure is a typed `AmqpLeanIn.Error`, so a caller branches on the
constructor instead of reading a diagnostic string.

These scenarios drive that public boundary only. The actor is the compiled
Lean caller `Driver.lean`, built as `amqp-leanin-channel-contract` and started
with one scenario identifier `CH1`–`CH11` as its only argument. The independent
peer is the Python standard-library TLS process `peer.py` on loopback, or in
CH5 a Lean client and server channel over one loopback connection. Certificate
and key material is the fixed PEM set under `fixtures/`. Nothing here reaches a
non-loopback address, generates a certificate, uses randomness, or asserts on
elapsed time; `HarnessClock` supplies virtual time where a deadline is armed and
a peer socket timeout only bounds setup and teardown.

## Fixed buffers

`Driver.lean` and `peer.py` both define three fixed payloads:

* `PAYLOAD_A` — 70,000 bytes `(37*i + 11) mod 256`;
* `PAYLOAD_B` — 33,333 bytes `(53*i + 7) mod 256`;
* `TRUNC_PREFIX` — 64 bytes `(19*i + 5) mod 256`.

The two exchange payloads differ in length and content, so a response relation
cannot be satisfied by an echo of the request. The peer carries parsed or sent
bytes through a report line as lowercase hex; the caller decodes the line and
compares the whole byte sequence with its own fixed payload. A payload spans
multiple TLS records, so the caller accumulates `Channel.read` data outcomes
until the fixed length is reached.

## Running one scenario

The driver is the package's non-default `amqp-leanin-channel-contract`
executable. Build it and run one scenario from the repository root:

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

Use another `CHn` identifier with the same command to select a different
scenario. Exit status 0 means the scenario's `Then` holds, 1 means its own
assertion failed, and 2 means a setup failure that never reached the assertion.
The driver runs from `tests/channel`, so `peer.py` and the `fixtures/` paths are
relative to that directory.

## CH1

**A verified client exchange carries both fixed payloads unchanged through the owner-lane pump.**

**Actor:** a compiled `AmqpLeanIn.Channel` client caller on a `connectPinned`
owner-lane episode.

**Given:** `peer.py tls-exchange` listens on `127.0.0.1`, presenting
`fixtures/trusted-leaf.pem` and `fixtures/trusted-leaf-key.pem`; the caller
configures `Tls.Config.host := "localhost"` and trusts `fixtures/trusted-ca.pem`.
The peer reads exactly `PAYLOAD_A` and then sends `PAYLOAD_B`.

**When:** the caller invokes `Channel.client` with a `HarnessClock`, `write`s
`PAYLOAD_A` whole, reads until `PAYLOAD_B` is complete, and closes the channel.

**Then:** the handshake succeeds; the peer reports `REQUEST` bytes equal to
`PAYLOAD_A` and `RESPONSE` bytes equal to `PAYLOAD_B`; and the caller's
accumulated read bytes equal `PAYLOAD_B`. Each relation binds the independently
parsed bytes of both ends.

## CH2

**A verified server exchange carries both fixed payloads unchanged through the owner-lane pump.**

**Actor:** a compiled `AmqpLeanIn.Channel` server caller inside a loopback
`Runtime.serveGroupCarriers` listener.

**Given:** `Tls.Server.Context` is built from `fixtures/trusted-leaf.pem` and
`fixtures/trusted-leaf-key.pem` with no ALPN and `.allowNone`; `peer.py
tls-client-exchange` connects to the listener verifying with
`fixtures/trusted-ca.pem` and host `localhost`, sends `PAYLOAD_A`, and reads
`PAYLOAD_B`.

**When:** the caller accepts the connection, invokes `Channel.server` with a
`HarnessClock`, reads until `PAYLOAD_A` is complete, writes `PAYLOAD_B` whole,
and closes the channel.

**Then:** the handshake succeeds; the caller's accumulated read bytes equal
`PAYLOAD_A`; and the peer reports `SENT` bytes equal to `PAYLOAD_A` and
`RECEIVED` bytes equal to `PAYLOAD_B`.

## CH3

**A chain outside the configured trust root is refused as typed `Tls.Error.untrustedCa`.**

**Actor:** a compiled `Channel.client` caller on a `connectPinned` episode.

**Given:** `peer.py tls-handshake` presents `fixtures/untrusted-leaf.pem` and
`fixtures/untrusted-leaf-key.pem`; the caller trusts only
`fixtures/trusted-ca.pem`.

**When:** the caller invokes `Channel.client` once with host `localhost`.

**Then:** the constructor returns exactly `.error (.tls .untrustedCa)`, matched
structurally without diagnostic text, and no channel is returned. If a channel
is unexpectedly returned the caller closes it before evaluating the assertion.

## CH4

**A trusted chain without the configured host identity is refused as typed `Tls.Error.hostnameMismatch`.**

**Actor:** a compiled `Channel.client` caller on a `connectPinned` episode.

**Given:** `peer.py tls-handshake` presents `fixtures/mismatch-leaf.pem` and
`fixtures/mismatch-leaf-key.pem`, signed by the trusted CA but carrying no
identity for `localhost`; the caller configures host `localhost` and trusts
`fixtures/trusted-ca.pem`.

**When:** the caller invokes `Channel.client` once.

**Then:** the constructor returns exactly `.error (.tls .hostnameMismatch)`,
matched structurally without diagnostic text, and no channel is returned.

## CH5

**Clean `close_notify` yields `.eof` on both ends.**

**Actor:** a compiled client and a compiled server `Channel` caller joined over
one loopback connection.

**Given:** the server channel is opened from the fixed trusted server context
and the client channel from the fixed trusted CA with host `localhost`.

**When:** client and server both complete their handshake; the client writes
`PAYLOAD_A` and reads `PAYLOAD_B`; the server reads `PAYLOAD_A` and writes
`PAYLOAD_B`; both sides invoke `Channel.shutdown` and then `Channel.read`.

**Then:** both payload relations hold; both `shutdown` results are exactly
`.ok .queued`; and each side's read returns exactly `.ok .eof` with no data and
no error, each `.eof` bound to its own channel.

## CH6

**An abrupt transport close is typed `.refused .truncated` on the server and never `.eof`.**

**Actor:** a compiled `Channel.server` caller on an accepted loopback
`PinnedConn`.

**Given:** `peer.py tls-abrupt` connects as a TLS client verifying the fixed
trusted server certificate, completes the handshake, sends `TRUNC_PREFIX`, and
closes the raw TCP socket without `close_notify`.

**When:** the caller opens `Channel.server`, accumulates `Channel.read` data
until a non-data outcome, and closes the channel.

**Then:** the accumulated data equals `TRUNC_PREFIX`; the terminal outcome is
exactly `.error (.serverTls (.refused .truncated _))`, matched structurally with
the alert as an `Option UInt8`; and the outcome is not `.ok .eof`. The peer
reports the same `PREFIX` bytes and `ABRUPT 64`.

## CH7

**An abrupt transport close is typed `.truncated` on the client and never `.eof`.**

**Actor:** a compiled `Channel.client` caller on a `connectPinned` episode.

**Given:** `peer.py tls-truncate` serves the fixed trusted certificate, completes
the handshake, sends `TRUNC_PREFIX`, and closes the raw TCP socket without
`close_notify`.

**When:** the caller opens `Channel.client`, accumulates `Channel.read` data
until a non-data outcome, and closes the channel.

**Then:** the accumulated data equals `TRUNC_PREFIX`; the terminal outcome is
exactly `.error (.tls .truncated)`, matched structurally; and the outcome is not
`.ok .eof`. The peer reports the same `PREFIX` bytes and `ABRUPT 64`.

## CH8

**A read deadline settles `.deadline` without recalling the accepted native read.**

**Actor:** a compiled `Channel.client` caller on a `connectPinned` episode with
a `HarnessClock`.

**Given:** `peer.py tls-withhold` completes the handshake and withholds all
application data; the caller supplies a `HarnessClock` and a 1000 ms
`ReadOptions.deadline`; a harness driver advances the virtual clock once the
deadline is armed.

**When:** the caller invokes `Channel.read` with the deadline, then a further
`Channel.read` and a `Channel.write` on the same handle, then follows the peer's
`CHECK_OPEN` control with a post-deadline write, and finally calls
`Channel.close` and releases the peer.

**Then:** the first read returns exactly `.error .deadline`; the later read and
write return exactly `.error .closed`; the peer reports its post-deadline
`sendall` succeeded (`OPEN ok`) on the connection the deadline control did not
tear down; and after `Channel.close` the peer reports the connection ended
(`CLOSED …`, not a timeout). No assertion reads elapsed time, and no native-read
recall path is used.

## CH9

**A read stop control settles `.cancelled` without recalling the accepted native read.**

**Actor:** a compiled `Channel.client` caller on a `connectPinned` episode with
a harness-controlled stop task.

**Given:** `peer.py tls-withhold` completes the handshake and withholds all
application data; the caller holds an unresolved `Task.Task Unit` and passes it
as `ReadOptions.stop`; the harness resolves that task once the receive has
parked on its stop observer.

**When:** the caller invokes `Channel.read` with the stop control, then a
further `Channel.read` and a `Channel.write` on the same handle, then follows
the peer's `CHECK_OPEN` control with a post-cancel write, and finally calls
`Channel.close` and releases the peer.

**Then:** the first read returns exactly `.error .cancelled`; the later read and
write return exactly `.error .closed`; the peer reports its post-cancel
`sendall` succeeded (`OPEN ok`) on the connection the stop control did not tear
down; and after `Channel.close` the peer reports the connection ended
(`CLOSED …`, not a timeout). No assertion reads elapsed time, and no native-read
recall path is used.

## CH10

**Post-close operations return typed `.closed` and `Channel.close` is idempotent.**

**Actor:** a compiled `Channel.client` caller on a `connectPinned` episode.

**Given:** `peer.py tls-exchange` serves the fixed trusted certificate and the
caller completes the verified `PAYLOAD_A`/`PAYLOAD_B` exchange.

**When:** the caller invokes `Channel.close` twice, then `Channel.read` and
`Channel.write` on the same handle.

**Then:** both `Channel.close` invocations complete without error; `read`
returns exactly `.error .closed`; and `write` returns exactly `.error .closed`.
The peer's connection end is teardown only; no clean-close claim is made from
`Channel.close`.

## CH11

**Every session call drains its output: handshake, write, and shutdown barriers.**

**Actor:** a compiled `Channel.client` caller on a `connectPinned` episode
against a gated Python peer.

**Given:** `peer.py tls-hello-gate` accepts the loopback connection, reports
`CLIENT_HELLO` only after the complete ClientHello record has arrived, and
withholds its server flight until `RELEASE`; after the handshake it reads
`PAYLOAD_B` and reports it, then reports clean TLS EOF when it receives the
caller's `close_notify`.

**When:** the caller starts `Channel.client`; the harness releases the peer
only after `CLIENT_HELLO`; the caller writes `PAYLOAD_B` and waits for the
peer's `REQUEST` report before calling `Channel.shutdown`; it waits for the
peer's `CLOSE clean` report before calling `Channel.read`; it asserts `.eof` and
closes.

**Then:** the complete ClientHello reaches the peer before the server flight is
released; the peer's parsed `REQUEST` bytes equal `PAYLOAD_B` before any later
channel operation; `shutdown` returns exactly `.ok .queued`; the peer reports
`CLOSE clean` for the drained `close_notify`; and the subsequent read returns
exactly `.ok .eof`.
