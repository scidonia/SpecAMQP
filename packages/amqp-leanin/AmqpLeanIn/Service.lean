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

* `Disposition` is the AMQP 1.0 delivery disposition the handler chooses for one
  inbound delivery: `accept`, `release`, or `reject` with a raw AMQP error
  condition symbol and description string. The library applies the returned
  disposition directly; it holds no failure policy and no condition vocabulary
  validation.
* `Handler` receives one decoded inbound message and returns an `EAsync` over
  `Client.Error` whose success value is a `Disposition`. A typed error or a raw
  `IO.Error` escaping the handler is a fault: the host settles it safely by
  releasing it (or leaves it unsettled if release is not available), never
  accepting and never auto-rejecting. The additive `Coe Unit Disposition` maps a
  unit return to `.accept` for existing handlers written as `fun _ => pure ()`.
* `Source` carries the endpoint `host`/`port`, the source name (host accounting and
  errors report it), the `HarnessClock`, the handler, `prepare`, which runs once
  on the source's owner lane with the connected `Supervisor` handle before the
  source starts serving, and the per-source `senderOnly` option (`false` by
  default: both links attach and receiver credit is granted as before; `true`:
  the source's supervisor attaches only the sender link and grants no receiver
  credit). `prepare` defaults to a no-op.
* `Options` carries the optional CA bundle path, the host-wide handler concurrency
  (at least one; the bounded admission pool size and the handler worker count),
  and the optional drain deadline in milliseconds on each source's injected
  `HarnessClock` (default none, no product duration claim).

This module holds vocabulary only; the host's connections, admission, and
settlement live in `AmqpLeanIn.Host`.
-/

namespace AmqpLeanIn.Service

/-- The delivery disposition a handler chooses for one inbound delivery. `reject`
carries the raw AMQP error condition symbol and description string, emitted as
given. -/
inductive Disposition where
  /-- Accept the delivery. -/
  | accept
  /-- Release the delivery back to the sender. -/
  | release
  /-- Reject the delivery with an AMQP error condition and description. -/
  | reject (condition : String) (description : String)
deriving Repr, BEq

/-- One inbound message handler. A successful return chooses the delivery's
disposition; a typed error or raw exception is a fault the host releases or
leaves unsettled, never accepting or auto-rejecting. -/
abbrev Handler :=
  AmqpLeanIn.Client.Message →
    LeanIn.Task.EAsync AmqpLeanIn.Client.Error Disposition

/-- Compatibility for existing handlers returning `Unit`: a normal unit return
means the delivery is accepted. -/
instance : Coe Unit Disposition := ⟨fun _ => .accept⟩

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
  /-- Attach only the sender link `"send"` for this source, with no receiver link attach
  and no receiver credit Flow; `false` (the default) attaches both links and grants the
  receiver credit as before. -/
  senderOnly : Bool := false

/-- Options for one host over a list of sources. -/
structure Options where
  /-- CA bundle added to the platform's default trust roots, when configured. -/
  caFile : Option System.FilePath := none
  /-- Host-wide handler concurrency and admission bound; must be at least one. -/
  concurrency : Nat := 1
  /-- Drain deadline in milliseconds on each pending source's injected harness clock;
  `none` waits without a product deadline. -/
  drainDeadline : Option Std.Time.Millisecond.Offset := none

end AmqpLeanIn.Service
