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

## Handler work on the loop

A handler that runs on a carrier loop may itself call `runOn` on that same loop
for nested LeanIn work - for example an outbound HTTP request through a
LeanIn-capable client, or an AMQP sub-operation - and the work runs on the same
owner thread under the same executor. That is the required service shape: the
handler's loop-local state stays owner-only across the nested call, and no new
thread or lock is introduced. The supported nested entry is `runOn`; `Runtime.run`
is the blocking top-level driver and must not be nested inside a step.

The upstream 0.9.2 hotfix has landed and is pinned (leanin `10f532be...`):
`scidonia/leanin#71` retires a cancelled live timer so a later harness-clock arm
on the same `withCarrierLoop` loop works (the connected-then-harness path),
`scidonia/leanin#74` maps a write/close on a released loop to the typed `.closed`
cause that reads already report, and `scidonia/leanin#76` gives an explicit
fresh-loop entry instead of the pre-bound-listener default. Revalidate the client
contracts against it, including the F2 C6/C7 close contracts.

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
- `Runtime.run` (the blocking top-level driver) must not be nested inside a step;
  a handler's same-loop work uses `runOn`, which is the supported nested entry.
- One time base per loop; harness-clock contracts need one clock per loop and an
  external advance thread. The carrier loop's timer wheel retains its live time base
  for LeanIn/TLS transport timers; supervisor retry/liveness waits use one injected
  HarnessClock-derived `Runtime.Clock` per supervisor root, scheduled off-wheel and
  advanced externally, and that clock is never installed on the carrier wheel. So
  the carrier wheel still has one time base while tests deterministically advance
  the supervisor's off-wheel waits.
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
is a contracted item, the working path stays `LeanIn.Net.Tls`; the v0.9.2 pin
keeps it source-compatible, and the v0.9.x line remains supported.

### LeanIn 0.10 - runtime/transport only

The next LeanIn release (draft `scidonia/leanin#97`) turns LeanIn into the
runtime/transport package and removes TLS and the HTTP server: owner-loop
`PinnedConn`/`PinnedClient`, `Task.Sync.Channel` and one-shot `Join`/`Promise`,
cancellation/finalizer semantics, multiple connections per owner loop; the
0.9.x line stays for existing HTTP/TLS consumers. That makes two of our
assumptions mandatory:

- **TLS is ours.** The F2 channel must run over LeanIn TCP plus sc-tls-lean,
  and the F2 C7 blocker (the opaque `Tls.Stream` close erasing the loop-gone
  cause) becomes our own sc-tls-lean close-path contract rather than an
  upstream LeanIn fix.
- **The loops use the pinned handles.** A1/S1/S2/A2/A3 consume
  `PinnedClient`/`PinnedConn`, the mailbox/one-shot kit, and the cancellation
  model instead of raw runOn plumbing.

We stay on the pinned v0.9.2 while A1's wire contracts land - they are
transport-agnostic and re-satisfy on the 0.10 stack. The migration is a planned
F2/A1 slice once 0.10 is tagged: pin 0.10, move the channel to sc-tls-lean,
adopt the pinned handles, and re-run C1-C7 with C7's close semantics owned by
sc-tls-lean.
