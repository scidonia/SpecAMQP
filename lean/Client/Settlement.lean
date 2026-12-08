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
disposition settles, the delivery number it names, and the delivery count that delivery
carries. The policy receives no received-message identity: `Delivery` carries only that
endpoint role, the caller-supplied delivery number, and the caller-supplied delivery
count. The decision is the caller's too.

The outcome state and the settled flag are this policy's: the accept decision maps to the
`accepted` delivery state in the generated table, the release decision to the generated
`released` state, the reject decision to the generated `rejected` state, with that
outcome's optional `error` field omitted, and the modify decision to the generated
`modified` state, with that outcome's optional `delivery-failed`, `undeliverable-here`,
and `message-annotations` fields omitted. The caller cannot pass a different state for a
decision.

The settled flag follows the receiver's settlement mode, not the outcome. The current API
omits the attach's `rcv-settle-mode`, so the mode in use is that field's declared default,
`first`: the receiver settles the delivery without waiting for the sender to settle it.
Every decision therefore writes a settled disposition. Outcome and settlement are
independent: `released` reports that this delivery was not and will not be acted upon —
not that the delivery was left unsettled. It also does not make the message eligible for
redelivery; this emitter neither decides that eligibility nor sends a later delivery. The
receive engine, the flow layer, and the peer own whether the message becomes eligible
again or is delivered anew. This module exposes no settlement-mode setting, and it
implements no second-mode exchange: it neither sends an unsettled initial disposition nor
waits for the sender's settlement of the delivery.

The policy does not receive transfers, allocate delivery numbers, track credit, enforce a
negotiated sender- or receiver-settle mode, or run a link or session state machine. A
peer's octets, a transport close, and a tick are forwarded to the disposition layer, which
leaves them unchanged and emits nothing.

## Delivery count

The delivery count is a link-level quantity of the delivery, not a field of the
disposition: the artifact's disposition table declares none, so this layer has no place
on the wire to put it. It is not the message Header's `delivery-count` field either: this
layer neither reads nor writes a message, let alone a Header. The count is therefore the
caller's metadata about the delivery it settles, supplied with that delivery, and the
policy records it so it is not dropped at the boundary.

The policy keeps the delivery it most recently settled, with the count the caller supplied
for it, and `Settlement.deliveryCount` answers for that delivery by the role and delivery
number the caller named. A settlement naming a different delivery replaces the record: the
policy answers about the delivery it just settled, and a client that settles for the life
of a session would grow without bound if every settled delivery were kept. A refused
request records nothing, because nothing was settled. The count is reported exactly as
supplied: no outcome changes it, and this layer implements none of the delivery-count
rules that the flow layer, the receive layer, and the delivery-state machine apply.

## At-least-once

The policy is written for at-least-once delivery. An accepted delivery is declared settled
and its message was processed; a released delivery is declared settled too, and its
outcome reports that this delivery was not and will not be acted upon; a rejected delivery
is declared settled too, and its outcome reports that the receiver rejected the message,
with the optional `error` field omitted; a modified delivery is declared settled too, and
its outcome reports that the message was modified but not processed, with the optional
`delivery-failed`, `undeliverable-here`, and `message-annotations` fields omitted so that
the frame carries the default modified state. The rejected state is the caller's
decision: this layer supplies no rejection error. The modify decision is likewise the
caller's: this layer supplies no `delivery-failed`, `undeliverable-here`, or
`message-annotations` value, and the policy carries no lock metadata for it. The delivery
count the caller supplied with the delivery is recorded for observation, as it is for every
decision; no outcome field is derived from it. Neither decision changes the settlement mode
the policy was built with. This policy
does not decide whether the message is delivered again: the receive engine, the flow
layer, and the peer own redelivery eligibility and any later delivery, and their behavior
is what lets the same message reach the application more than once. Settlement is not a
deduplication guarantee: answering one delivery does not promise that another delivery of
the same message will be suppressed. The policy does not deduplicate deliveries and makes
no exactly-once guarantee.

## Frames

One operation builds one disposition performative for the caller's single delivery:
`role`, `first`, and `last` name the link endpoint and the delivery number, `settled` is
the policy's settlement decision for the delivery, and the delivery state is the described
outcome the decision selects — `accepted`, `released`, `rejected`, or `modified` — with an
empty field list. The modified state's empty field list therefore omits all three optional
fields the table declares for that outcome. The frame's `doff`, type, channel, extended
header, and empty payload are the disposition layer's, as are the octets
`Spec.Frame.writeFrame` produces. The `batchable` hint is omitted, which is its declared
default. The frame carries no delivery count: the table declares no such disposition field,
and the caller's count is observable through the policy rather than through the octets.
The emitted notification is the disposition layer's report that the delivery range was
disposed.
-/

namespace SpecAMQP.Client.Settlement

open SpecAMQP.Client.State (Effect Event)
open SpecAMQP.Spec.Codec (Value)
open SpecAMQP.Spec.Connection (choiceValue?)

/-- A link endpoint role in a settlement: the role whose deliveries the disposition is
about. It is `Client.Link`'s role vocabulary, because the disposition's `role` field names
a link endpoint. -/
abbrev Role := SpecAMQP.Client.Link.Role

/-- The delivery a settlement decision is about: the link endpoint's role, the delivery
number the disposition names, and the delivery count the delivery carries.

The delivery number is the `delivery-number` the transfer carried, which names that one
delivery. `Client.Disposition` carries it as the disposition's `first` and `last` bound; a
single delivery's range begins and ends at the same number.

The delivery count is the caller's metadata about that delivery, and it is supplied here
because the disposition frame declares no field for it. A caller that names no count
carries the count's declared default of zero. -/
structure Delivery where
  /-- The role of the link endpoint whose deliveries the disposition settles. -/
  role : Role
  /-- The delivery number the disposition settles. -/
  deliveryNumber : Nat
  /-- The number of prior unsuccessful delivery attempts this delivery carries, as the
  caller knows it. It is link-level metadata of the delivery, not the message Header's
  `delivery-count` field, which this layer neither reads nor writes; the field's declared
  default is zero, and so is the value here when the caller supplies none. -/
  deliveryCount : Nat := 0
deriving Repr, BEq, DecidableEq

/-- The decisions the settlement policy accepts from the application. -/
inductive Request where
  /-- Accept the delivery: settle it with the accepted outcome. -/
  | accept (delivery : Delivery)
  /-- Release the delivery: settle it with the released outcome, which reports that this
  delivery was not and will not be acted upon. It does not decide whether the message is
  delivered again; the receive engine, the flow layer, and the peer own that. -/
  | release (delivery : Delivery)
  /-- Reject the delivery: settle it with the rejected outcome, which reports that the
  receiver rejected the message. The generated table marks that outcome's `error` field
  optional, so it is omitted. It does not decide whether the message is delivered again;
  the receive engine, the flow layer, and the peer own that. -/
  | reject (delivery : Delivery)
  /-- Modify the delivery: settle it with the modified outcome, which reports that the
  message was modified but not processed. The generated table marks that outcome's
  `delivery-failed`, `undeliverable-here`, and `message-annotations` fields optional, so
  this decision omits them and carries the default modified state. It does not decide
  whether the message is delivered again; the receive engine, the flow layer, and the peer
  own that. -/
  | modify (delivery : Delivery)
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
disposition engine that writes the frames and the delivery the policy most recently
settled, and there is no other state to forge. -/
private structure SettlementImpl where
  /-- The disposition engine every settlement this policy writes goes through. -/
  disposition : SpecAMQP.Client.Disposition.Disposition
  /-- The delivery the policy most recently settled, with the count the caller supplied
  for it. Keeping the most recent delivery is what makes that count observable after the
  step that settled it; keeping every settled delivery would grow without bound in a
  client that settles for the life of a session. -/
  settled : Option Delivery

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
table that cannot supply an outcome's descriptor is reported under. The table declares
`accepted`, `released`, `rejected`, and `modified`, so this path is unreachable from a
current table; it is reported rather than dropped if a regeneration removes any of them. -/
private def internalErrorCondition : String :=
  (choiceValue? "amqp-error" "internal-error").getD
    "the amqp-error choice declares no internal-error"

/-- A delivery state the generated table declares: the outcome's descriptor and an empty
field list, which is the outcome's whole body. A missing descriptor is an internal-table
failure, not a malformed caller request. -/
private def outcomeState (outcome : String) : Except Refusal Value :=
  match SpecAMQP.Generated.Oasis.descriptorOf outcome with
  | some descriptor =>
      .ok (.described (.ulong (descriptor.domain * 2 ^ 32 + descriptor.code)) (.list []))
  | none =>
      .error { condition := internalErrorCondition, reasonClass := "unsupported",
               message := s!"unsupported: the declared surface has no {outcome} outcome" }

/-- The accepted delivery state: the descriptor the generated table declares for
`accepted`, with an empty field list. -/
private def acceptedState : Except Refusal Value :=
  outcomeState "accepted"

/-- The released delivery state: the descriptor the generated table declares for
`released`, with an empty field list. Releasing says the message was not and will not be
processed; it says nothing by itself about whether the delivery is settled. -/
private def releasedState : Except Refusal Value :=
  outcomeState "released"

/-- The rejected delivery state: the descriptor the generated table declares for
`rejected`, with an empty field list. The generated table marks the outcome's `error`
field optional, so a rejected state with no error is valid and the field is omitted. -/
private def rejectedState : Except Refusal Value :=
  outcomeState "rejected"

/-- The default modified delivery state: the descriptor the generated table declares for
`modified`, with an empty field list. The table marks the outcome's `delivery-failed`,
`undeliverable-here`, and `message-annotations` fields optional, so a modified state with
none of them is valid and this mapping omits all three. -/
private def modifiedState : Except Refusal Value :=
  outcomeState "modified"

/-- A settlement policy on the given session's channel. The policy's disposition engine is
built on that session, so every frame it writes carries the session's channel. It has
settled no delivery yet, so its delivery-count observation answers nothing. -/
def new (session : SpecAMQP.Client.Session.Session) : Settlement :=
  wrap { disposition := SpecAMQP.Client.Disposition.Disposition.new session,
         settled := none }

/-- The delivery count the caller supplied for the delivery the policy most recently
settled, named by that delivery's role and delivery number. It is `none` before any
settlement has been taken, and `none` for a delivery the policy did not just settle: the
policy keeps the most recent settlement only, and the count is answered for exactly the
delivery it belongs to.

This is where the supplied count is observable at this boundary. The disposition frame
declares no delivery-count field, so the count cannot ride the octets; it stays here,
bound to the role and delivery number the caller supplied, and it is reported as supplied
rather than derived from the outcome. -/
def deliveryCount (settlement : Settlement) (role : Role) (deliveryNumber : Nat) :
    Option Nat :=
  match (unwrap settlement).settled with
  | some settled =>
      if settled.role == role && settled.deliveryNumber == deliveryNumber then
        some settled.deliveryCount
      else none
  | none => none

/-- The disposition event a decision produces: the caller's delivery as the disposition's
range and the delivery state the decision selected. The settled flag is true for every
decision, because this policy's API exposes no settlement mode and the receiver's mode is
therefore the attach's declared default `first`: the receiver settles the delivery
without waiting for the sender. The flag is that settlement decision, not a property of
the state. -/
private def dispositionFor (state : Except Refusal Value) (delivery : Delivery) :
    Except Refusal (Event SpecAMQP.Client.Disposition.Request) := do
  let value ← state
  return .request
    (.disposition delivery.role delivery.deliveryNumber delivery.deliveryNumber true
      (some value))

/-- Translate an application event into the disposition layer's event. A settlement
decision becomes the disposition request that answers it; the other events are the
disposition layer's own and pass through unchanged. -/
private def forward (event : Event Request) :
    Except Refusal (Event SpecAMQP.Client.Disposition.Request) :=
  match event with
  | .request (.accept delivery) => dispositionFor acceptedState delivery
  | .request (.release delivery) => dispositionFor releasedState delivery
  | .request (.reject delivery) => dispositionFor rejectedState delivery
  | .request (.modify delivery) => dispositionFor modifiedState delivery
  | .octets data => .ok (.octets data)
  | .channelClosed => .ok .channelClosed
  | .tick id => .ok (.tick id)

/-- The delivery a settlement request is about, whichever decision it makes. -/
private def deliveryOf : Request → Delivery
  | .accept delivery => delivery
  | .release delivery => delivery
  | .reject delivery => delivery
  | .modify delivery => delivery

/-- Consume one settlement event on behalf of the supplied session.

The session must be the one the policy was constructed on; the disposition layer checks
that, because the policy holds that layer's engine. A request is translated into the
disposition it settles; every other event is forwarded unchanged. A refusal therefore
returns before an effect exists, and a taken request's effects are the disposition layer's
ordered octets and notification. A taken request also records the delivery it settled, so
the caller's delivery count stays observable; a refused one records nothing. -/
def step (session : SpecAMQP.Client.Session.Session) (settlement : Settlement)
    (event : Event Request) :
    Except Refusal (Settlement × List (Effect Notification)) := do
  let impl := unwrap settlement
  let forwarded ← forward event
  let (disposition, effects) ←
    SpecAMQP.Client.Disposition.Disposition.step session impl.disposition forwarded
  let settled :=
    match event with
    | .request request => some (deliveryOf request)
    | .octets _ => impl.settled
    | .channelClosed => impl.settled
    | .tick _ => impl.settled
  return (wrap { disposition := disposition, settled := settled }, effects)

end Settlement

end SpecAMQP.Client.Settlement
