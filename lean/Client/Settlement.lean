import Client.Disposition
import Client.Link
import Client.Session
import Generated.Oasis.Types
import Spec.Codec
import Spec.Connection

/-!
# The client settlement policy

A settlement is the receiver's answer about a delivery: the disposition performative tells
the sender what state the delivery reached, and whether it is settled. This module is the
policy between the application's decision and that frame. It takes one decision for one
delivery, chooses the delivery state the declared surface gives that decision, and asks
`Client.Disposition` to write the disposition that settles the delivery.

The input and output vocabulary is `Client.State`'s, as in the other client layers: a
request arrives as `Event.request`, what the engine emits is an ordered list of `Effect`
values, and a refusal is the function's `Except` error because no frame is written for it.

## What the caller supplies, and what this layer does not decide

The delivery is the caller's: the role of the link endpoint whose deliveries the
disposition settles, and the delivery number it names. The policy receives no
received-message identity: `Delivery` carries only that endpoint role and the
caller-supplied delivery number. The decision is the caller's too.
The outcome state and the settled flag are this policy's: the accept decision maps to the
`accepted` delivery state in the generated table and settles the delivery, because an
accepted delivery is finished at the receiver. The caller cannot pass a different state or
settle bit for that decision.

The policy does not receive transfers, allocate delivery numbers, track credit, enforce a
negotiated sender- or receiver-settle mode, or run a link or session state machine. A
peer's octets, a transport close, and a tick are forwarded to the disposition layer, which
leaves them unchanged and emits nothing.

## At-least-once

The policy is written for at-least-once delivery. A delivery the application accepts is
declared settled by the disposition this policy writes; a delivery the application has not
settled remains eligible for redelivery, so the same message can reach the application more
than once. The policy does not deduplicate deliveries and makes no exactly-once guarantee:
accepting one delivery does not promise that another delivery of the same message will be
suppressed. It does not itself receive transfers or drive redelivery; the receive engine,
the flow layer, and the peer own those.

## Frames

One operation builds one disposition performative for the caller's single delivery:
`role`, `first`, and `last` name the link endpoint and the delivery number, `settled` is
the policy's decision, and the delivery state is the described `accepted` outcome with an
empty field list. The frame's `doff`, type, channel, extended header, and empty payload are
the disposition layer's, as are the octets `Spec.Frame.writeFrame` produces. The
`batchable` hint is omitted, which is its declared default. The emitted notification is
the disposition layer's report that the delivery range was disposed.
-/

namespace SpecAMQP.Client.Settlement

open SpecAMQP.Client.State (Effect Event)
open SpecAMQP.Spec.Codec (Value)
open SpecAMQP.Spec.Connection (choiceValue?)

/-- A link endpoint role in a settlement: the role whose deliveries the disposition is
about. It is `Client.Link`'s role vocabulary, because the disposition's `role` field names
a link endpoint. -/
abbrev Role := SpecAMQP.Client.Link.Role

/-- The delivery a settlement decision is about: the link endpoint's role and the delivery
number the disposition names.

The delivery number is the `delivery-number` the transfer carried, which names that one
delivery. `Client.Disposition` carries it as the disposition's `first` and `last` bound; a
single delivery's range begins and ends at the same number. -/
structure Delivery where
  /-- The role of the link endpoint whose deliveries the disposition settles. -/
  role : Role
  /-- The delivery number the disposition settles. -/
  deliveryNumber : Nat
deriving Repr, BEq, DecidableEq

/-- The decisions the settlement policy accepts from the application. -/
inductive Request where
  /-- Accept the delivery: settle it with the accepted outcome. -/
  | accept (delivery : Delivery)
deriving Repr, BEq

/-- The refusal the settlement policy reports: the disposition layer's refusal, because a
settlement request is answered by writing a disposition, and every refusal on that path is
that layer's. -/
abbrev Refusal := SpecAMQP.Client.Disposition.Refusal

/-- The notifications the settlement policy emits: the disposition layer's notifications,
because the disposition is the effect a settlement produces. -/
abbrev Notification := SpecAMQP.Client.Disposition.Notification

/-- The key a settlement policy's representation is held behind. Its only value is declared
here, and the public `Settlement` is a function from it, so a caller outside this module can
write no application of that function: the sealed type has no public eliminator. -/
private inductive SettlementKey where
  | key

/-- The settlement policy's representation. Private to this module: it holds the
disposition engine that writes the frames, and there is no other state to forge. -/
private structure SettlementImpl where
  /-- The disposition engine every settlement this policy writes goes through. -/
  disposition : SpecAMQP.Client.Disposition.Disposition

/-- A settlement policy on one session's channel.

The public type is a function from a key of this module's own to the representation. The
key is constructible in this module alone, so the representation is sealed: unfolding the
type yields only a function whose argument no caller can produce. Every observation and
every transition goes through the operations below, and a caller cannot move the policy to
another session's channel or reach the disposition engine except through a settlement. -/
def Settlement : Type := SettlementKey → SettlementImpl

namespace Settlement

/-- Build a public settlement policy from its representation. -/
private def wrap (impl : SettlementImpl) : Settlement := fun _ => impl

/-- The representation of a public settlement policy. The module's own key is what makes
the sealed function applicable, and it is applicable here and nowhere else. -/
private def unwrap (settlement : Settlement) : SettlementImpl := settlement .key

/-- The `amqp-error` choice the artifact names `internal-error`: the condition a generated
table that cannot supply the accepted outcome's descriptor is reported under. The table
declares `accepted`, so this path is unreachable from a current table; it is reported
rather than dropped if a regeneration removes it. -/
private def internalErrorCondition : String :=
  (choiceValue? "amqp-error" "internal-error").getD
    "the amqp-error choice declares no internal-error"

/-- The accepted delivery state: the descriptor the generated table declares for `accepted`
and an empty field list, which is the outcome's whole body. A missing descriptor is an
internal-table failure, not a malformed caller request. -/
private def acceptedState : Except Refusal Value :=
  match SpecAMQP.Generated.Oasis.descriptorOf "accepted" with
  | some descriptor =>
      .ok (.described (.ulong (descriptor.domain * 2 ^ 32 + descriptor.code)) (.list []))
  | none =>
      .error { condition := internalErrorCondition, reasonClass := "unsupported",
               message := "unsupported: the declared surface has no accepted outcome" }

/-- A settlement policy on the given session's channel. The policy's disposition engine is
built on that session, so every frame it writes carries the session's channel. -/
def new (session : SpecAMQP.Client.Session.Session) : Settlement :=
  wrap { disposition := SpecAMQP.Client.Disposition.Disposition.new session }

/-- The disposition request an accepted delivery produces: the caller's delivery as the
disposition's range, the accepted state, and the settled flag the policy chooses for a
terminal outcome. -/
private def acceptedRequest (delivery : Delivery) :
    Except Refusal SpecAMQP.Client.Disposition.Request := do
  let state ← acceptedState
  return .disposition delivery.role delivery.deliveryNumber delivery.deliveryNumber true
    (some state)

/-- Translate an application event into the disposition layer's event. A settlement
decision becomes the disposition request that answers it; the other events are the
disposition layer's own and pass through unchanged. -/
private def forward (event : Event Request) :
    Except Refusal (Event SpecAMQP.Client.Disposition.Request) :=
  match event with
  | .request (.accept delivery) =>
      match acceptedRequest delivery with
      | .ok request => .ok (.request request)
      | .error reason => .error reason
  | .octets data => .ok (.octets data)
  | .channelClosed => .ok .channelClosed
  | .tick id => .ok (.tick id)

/-- Consume one settlement event on behalf of the supplied session.

The session must be the one the policy was constructed on; the disposition layer checks
that, because the policy holds that layer's engine. A request is translated into the
disposition it settles; every other event is forwarded unchanged. A refusal therefore
returns before an effect exists, and a taken request's effects are the disposition layer's
ordered octets and notification. -/
def step (session : SpecAMQP.Client.Session.Session) (settlement : Settlement)
    (event : Event Request) :
    Except Refusal (Settlement × List (Effect Notification)) := do
  let impl := unwrap settlement
  let forwarded ← forward event
  let (disposition, effects) ←
    SpecAMQP.Client.Disposition.Disposition.step session impl.disposition forwarded
  return (wrap { disposition := disposition }, effects)

end Settlement

end SpecAMQP.Client.Settlement
