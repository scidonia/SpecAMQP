import LeanIn
import LeanIn.Runtime.Clock
import AmqpLeanIn.Client
import AmqpLeanIn.Supervisor

/-!
# Service vocabulary

The configuration vocabulary a caller hands to `AmqpLeanIn.Host`. A service is a
list of `Source` values, each naming one AMQP 1.0 connection endpoint, the injected
harness clock its supervisor retry and drain deadlines run on, the inbound message
handler, and an optional preparation hook; one `Options` value configures the host
around the whole list.

* `FailureDisposition` is the owner's policy when a handler fails: `release` or
  `reject`, never accept. A handler that returns normally is accepted.
* `Handler` receives one decoded inbound message and returns an `EAsync` over
  `Client.Error`; a normal return settles the delivery accepted, a typed failure
  settles it by `FailureDisposition`, and a raw `IO.Error` escaping the handler is
  mapped to a typed `Client.Error.protocol` failure and handled the same way.
* `Source` carries the endpoint `host`/`port`, the source name (host accounting and
  errors report it), the `HarnessClock`, the handler, and `prepare`, which runs once
  on the source's owner lane with the connected `Supervisor` handle before the
  source starts serving. `prepare` defaults to a no-op.
* `Options` carries the optional CA bundle path, the host-wide handler concurrency
  (at least one; the bounded admission pool size and the handler worker count),
  the failure disposition (default release), and the optional drain deadline in
  milliseconds on each source's injected `HarnessClock` (default none, no product
  duration claim).

This module holds vocabulary only; the host's connections, admission, and
settlement live in `AmqpLeanIn.Host`.
-/

namespace AmqpLeanIn.Service

/-- What the owner does with a failed handler's deferred delivery. Neither policy
accepts the delivery. -/
inductive FailureDisposition where
  /-- Release the failed delivery. -/
  | release
  /-- Reject the failed delivery. -/
  | reject
deriving Repr, BEq

/-- One inbound message handler. A normal return reports the delivery accepted; a
typed failure reports it failed under the host's `FailureDisposition`. -/
abbrev Handler :=
  AmqpLeanIn.Client.Message → LeanIn.Task.EAsync AmqpLeanIn.Client.Error Unit

/-- One configured AMQP 1.0 source. -/
structure Source where
  /-- The source's name, reported in accounting rows and errors. -/
  name : String
  /-- The peer host name, verified against the peer certificate. -/
  host : String
  /-- The peer port. -/
  port : UInt16
  /-- The injected harness clock the source's supervisor retry and drain deadlines run on. -/
  clock : LeanIn.Runtime.HarnessClock
  /-- The inbound message handler. -/
  handler : Handler
  /-- Runs once on the source's owner lane with the connected supervisor handle before the
  source starts serving. -/
  prepare : AmqpLeanIn.Supervisor.Supervisor → LeanIn.Task.EAsync AmqpLeanIn.Client.Error Unit :=
    fun _ => pure ()
  /-- The AMQP `open` hostname field for this source; `none` leaves the field unset. -/
  openHostname : Option String := none
  /-- The sender link's optional `source` terminus address for this source. -/
  senderSource : Option String := none
  /-- The sender link's optional `target` terminus address for this source. -/
  senderTarget : Option String := none
  /-- The receiver link's optional `source` terminus address for this source. -/
  receiverSource : Option String := none
  /-- The receiver link's optional `target` terminus address for this source. -/
  receiverTarget : Option String := none

/-- Options for one host over a list of sources. -/
structure Options where
  /-- CA bundle added to the platform's default trust roots, when configured. -/
  caFile : Option System.FilePath := none
  /-- Host-wide handler concurrency and admission bound; must be at least one. -/
  concurrency : Nat := 1
  /-- The owner's disposition for a failed handler's delivery. -/
  failureDisposition : FailureDisposition := .release
  /-- Drain deadline in milliseconds on each pending source's injected harness clock;
  `none` waits without a product deadline. -/
  drainDeadline : Option Std.Time.Millisecond.Offset := none

end AmqpLeanIn.Service
