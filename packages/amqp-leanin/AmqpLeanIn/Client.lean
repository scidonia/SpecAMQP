import AmqpLeanIn.Driver

/-!
# The LeanIn client

This module is the public boundary of the LeanIn-backed AMQP 1.0 client. It imports
`AmqpLeanIn.Driver`, which holds the implementation, and the names a caller uses are
`AmqpLeanIn.Client`'s:

* `Client` — an opaque connected client. It carries no readable state; every operation is
  a request to the connection's owner.
* `Options` — the channel's TLS, budget, stop, and clock settings. The AMQP shape is
  fixed: one session on channel 0, a sender link named `send`, a receiver link named
  `receive`, session windows of 64, and one receiver link-credit grant of 8.
* `Error` — a typed failure: `transport` carries the channel's own error, `closed` is the
  terminal client state, `authentication` carries only the SASL mechanism and outcome of
  a dialogue that did not establish, `config` reports an incomplete or empty environment
  policy pair without carrying any of its values, and `protocol` carries an engine or
  inbound-path refusal.
* `Received` — a decoded message and the delivery-number its transfer carried.
* `Accounting` — two ascending-by-delivery-number lists of `AccountingEntry`
  (`deliveryId`, the exact `deliveryTag`, and the peer's `outcome` state when one was
  supplied): those a settled peer disposition confirmed and those still outstanding.

The operations are `connect`, `send`, `receive`, `accounting`, `drain`, and `close`.
They are `Task.EAsync Error` computations: run them with `Runtime.runOn` against the
carrier loop and executor that also drive the connection's owner, reader, and writer.
`connect` completes the AMQP handshake and also waits, under the connection's own
timeout and stop, until the peer's receiver flow has granted the sender link positive
credit; a peer that never grants it ends the connect with the channel's deadline or
cancelled outcome, so no separate readiness call is needed.

`send` returns the delivery-number it assigned. The transfer is unsettled, so a peer
disposition is what later moves that delivery into `settled`; an unsettled disposition
may still update the recorded outcome. `drain` stops accepting sends and reports the
ledger. A successful `close` tears the connection down, terminates the owner, and
returns the same ledger. After a fatal protocol or transport failure, `close` still tears
down the writer and channel and terminates the owner, but returns the original stored
error unchanged; a later `accounting` call returns `Error.closed`. Neither invents a
settlement: a delivery the peer did not settle stays outstanding.

The client is unproved runtime code. Its evidence is behavior at the loopback boundary,
not a proof; its trust base is LeanIn, OpenSSL, and libuv.
-/
