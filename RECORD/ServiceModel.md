# The LeanIn service model (A1/A2/S1/S2)

LeanIn v0.9.1 (with sc_tls v0.6.0) carries the carrier-loop lifetime pair (`Runtime.withCarrierLoop`,
`Runtime.runOn`) and the dead-loop classification. The pinned, loop-local model
for the proper client/service runtime follows from them.

## The invariant

One owner OS thread owns one carrier loop and one single-worker executor. Every
step of every computation on that loop runs on that thread, so every mutable
field of that loop's connection and service state is touched only from those
steps. A plain `IO.Ref`/`Array` is then sufficient: no per-connection lock and
no lock per frame. The loop is created with `Runtime.withCarrierLoop`, its
long-lived root is driven by `Runtime.runOn`, and it is freed when the thread's
continuation ends.

A `Loop.run` guard checks the loop's owner tid before `runOn`: the runtime
refuses a foreign driver only lazily, so the guard is a convention that must
wrap every entry.

## The items

- **A1 (client driver).** Connect/attach run in the thread's
  `withCarrierLoop` continuation; the connection's driver is one long-lived
  `runOn` root. Outbound work is a command hand-off via `Runtime.Handle.spawn`
  (shared inject, wakes a parked owner), never a direct field touch; reader and
  writer children are spawned from owner steps only.
- **A2 (SASL PLAIN).** A phase inside the same `connectOnce` computation:
  connect, TLS, SASL exchange, attach, all on the owner loop; no separate loop
  or lock.
- **S1 (service host).** N sources, each with its owner thread, executor,
  handle, loop, inbound mailbox, and command mailbox; cross-loop delivery by
  shared inject; no cross-thread access to connection state.
- **S2 (supervisor).** Reconnect inside the same long-lived root: a failure
  closes (bounded TLS close), arms a backoff on the loop's clock, and retries on
  the same loop context.

`serveGroupCarriers`/`PinnedConn` are accept-shaped and are not used for
outbound AMQP.

## Residuals

- No atomics: cross-loop hand-off cannot be lock-free; the shared-inject cost is
  one task item, one step, and the executor's shared lock per hand-off.
- `Tcp.Client` keeps its internal transport mutexes; "mutex-free" applies to the
  AMQP-layer state this design owns.
- One worker and one loop per thread; `Runtime.spawn` is owner-only and does not
  wake, so foreign delivery must use the shared inject.
- `Runtime.run` nested inside a step silently changes the loop; ban it in loop
  programs.
- One time base per loop; harness-clock contracts need one clock per loop and an
  external advance thread.
- The pin bump itself is pin-only for the existing demo; the F2 package and its
  contracts are unchanged.

## TLS: sc-tls-lean versus LeanIn.Net.Tls

A Scidonia direction is to do TLS through sc-tls-lean directly. The v0.9.1
spike found no upstream deprecation marker on `LeanIn.Net.Tls` - it actively
tracks sc_tls v0.6.0 - and sc-tls-lean exposes only `Tls.Session` (no socket,
pump, or `start`). A direct-session client is therefore not a thin adapter: it
needs an owned pump, a non-consuming stop/deadline read slot, bounded quiet
close, socket-close-to-unblock, and shared single-close state - the load-bearing
pump half of `LeanIn.Net.Tls` - revalidated against F24/F25/F29/F30. Until that
is a contracted item, the working path stays `LeanIn.Net.Tls`; the v0.9.1 pin
keeps it source-compatible.
