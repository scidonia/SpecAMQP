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
`Client.Disposition` to write the initial disposition for the delivery.

The input and output vocabulary is `Client.State`'s, as in the other client layers: a
request arrives as `Event.request`, what the engine emits is an ordered list of `Effect`
values, and a refusal is the function's `Except` error because no frame is written for it.

## What the caller supplies, and what this layer does not decide

The delivery is the caller's: the role of the link endpoint whose deliveries the
disposition settles, the delivery number it names, the delivery count that delivery
carries, and the lock token the caller holds for it, if it holds one. The policy receives
no received-message identity of its own: `Delivery` carries only that endpoint role, the
caller-supplied delivery number, the caller-supplied delivery count, and the
caller-supplied lock token. The decision is the caller's too.

The outcome state and the settled flag are this policy's: the accept decision maps to the
`accepted` delivery state in the generated table, the release decision to the generated
`released` state, the reject decision to the generated `rejected` state, with that
outcome's optional `error` field omitted, the reject-with-error decision to the generated
`rejected` state carrying the generated `error` composite with the caller's condition
symbol and description string in that order and the optional `info` map omitted, and the
modify decision to the generated `modified` state, with that outcome's optional
`delivery-failed`, `undeliverable-here`, and `message-annotations` fields omitted. The
caller cannot pass a different state for a decision.

The initial disposition's settled flag follows the receiver's settlement mode, not the
outcome. The attach field's declared default, `first`, writes `settled=true`: the
receiver declares the delivery settled without waiting for the sender. Mode `second`
writes `settled=false`; this layer does not implement the follow-up exchange. It neither
advertises nor negotiates either mode on an attach. `Settlement.receiverSettleMode`
reports the configured mode from the policy returned by a step.

Outcome and settlement are independent: `released` reports that this delivery was not
and will not be acted upon, regardless of the settled flag. This emitter neither
determines redelivery eligibility nor sends a later delivery. The receive engine, the
flow layer, and the peer own whether the message becomes eligible again or is delivered
anew.

The sender's settlement mode is a separate setting of the policy. It defaults to
`mixed`, the attach's declared `snd-settle-mode` default, and `Settlement.senderSettleMode`
reports the configured mode from the policy returned by a step. This layer does not
negotiate or advertise that mode on an attach, and the setting does not change the
disposition's state or settled flag.

The policy does not receive transfers, allocate delivery numbers, track credit, enforce a
negotiated sender- or receiver-settle mode, or run a link or session state machine. A
peer's octets, a transport close, and a tick are forwarded to the disposition layer, which
leaves them unchanged and emits nothing.

## Delivery count

`Delivery.deliveryCount` is caller-supplied metadata: the number of prior unsuccessful
delivery attempts. Its E5 local constructor default is zero. AMQP Flow `delivery-count`
is a sender-initialized sequence number, not an attempt count. The policy does not read
wire count fields, including the AMQP Header `delivery-count` attempt field, and the
disposition declares no field for the count.

The policy keeps the delivery it most recently wrote an outcome for, with the count the
caller supplied for it, and `Settlement.deliveryCount` answers for that delivery by the
role and delivery number the caller named. A disposition naming a different delivery
replaces the record: a client that retained each delivery would grow without bound. A
refused request records nothing, because no disposition was written. The count is
reported exactly as supplied: no outcome changes it, and the policy does not apply
the counting rules of the flow layer, the receive layer, or the delivery-state machine.

## Lock token

The lock token is the caller's metadata as well, and it has the same problem: the
disposition table declares no field that could carry it. It is a profile-specific
identifier the receiving profile supplies alongside the delivery — opaque octets whose
meaning belongs to that profile. It is not the AMQP transfer's `delivery-id` or
`delivery-tag`, which name the delivery on the link and are different values, and it is
not the disposition's `delivery-number`. This layer neither receives transfers nor
interprets the token; the caller supplies it with the delivery, and the policy records it
so it is not dropped at the boundary.

The policy keeps the token with the delivery it most recently wrote an outcome for,
exactly as it keeps the count, and `Settlement.lockToken` answers for that delivery by
the role and delivery number the caller named. A disposition naming a different delivery
replaces the record, and a refused request records nothing. The token is reported exactly
as supplied: no outcome changes it, and this policy acquires, renews, and matches no lock.
A caller that supplies no token, and a caller that asks about a different delivery, are
both answered with no token.

## At-least-once

The policy is written for at-least-once delivery. Acceptance reports that the message
was processed; release reports that this transfer was not and will not be acted upon;
rejection reports that the receiver rejected the message, either with the optional
`error` field omitted or with an error composite carrying the caller's condition symbol
and description string as supplied, without validating a condition vocabulary or choosing
a condition. The modified outcome reports that this transfer was not and will not be
acted upon and that the message SHOULD be modified in the specified ways at the node.
The policy emits the default modified state with the optional `delivery-failed`,
`undeliverable-here`, and `message-annotations` fields omitted, so it specifies no changes.
The delivery count and lock token the caller supplied are recorded for every decision;
no outcome field is derived from either. No decision changes the configured settlement
modes. This policy does not decide whether the message is delivered again: the receive
engine, the flow layer, and the peer own redelivery eligibility and any later delivery,
and their behavior is what lets the same message reach the application more than once.
Settlement is not a deduplication guarantee: answering one delivery does not promise
that another delivery of the same message will be suppressed. This policy makes no
exactly-once guarantee.

## Frames

One operation builds one disposition performative for the caller's single delivery:
`role`, `first`, and `last` name the link endpoint and the delivery number, `settled`
reflects the configured receiver settlement mode, and the delivery state is the
described outcome the decision selects — `accepted`, `released`, `rejected`, or
`modified` — with an empty field list, except that a rejected state with an error carries
a one-item field list holding the described `error` composite. The modified state's
empty field list omits all three optional fields the table declares for that outcome; a
rejected state without an error likewise omits the optional `error` field. The
disposition layer
supplies the frame's `doff`, type, channel, extended header, and empty payload and
writes the octets with `Spec.Frame.writeFrame`. The `batchable` hint is omitted, its declared
default. The frame carries neither the delivery count nor the lock token: the table
declares no such disposition field, and both are observable through the policy rather than
through the octets.
The emitted notification is the disposition layer's report that the delivery range was
disposed.
-/

namespace SpecAMQP.Client.Settlement

open SpecAMQP.Client.State (Effect Event)
open SpecAMQP.Harness (Octets)
open SpecAMQP.Spec.Codec (Value)
open SpecAMQP.Spec.Connection (choiceValue?)

/-- A link endpoint role in a settlement: the role whose deliveries the disposition is
about. It is `Client.Link`'s role vocabulary, because the disposition's `role` field names
a link endpoint. -/
abbrev Role := SpecAMQP.Client.Link.Role

/-- The choices of AMQP's `sender-settle-mode` field type. -/
inductive SenderSettleMode where
  | unsettled
  | settled
  | mixed
deriving Repr, BEq, DecidableEq

/-- The choices of AMQP's `receiver-settle-mode` field type. -/
inductive ReceiverSettleMode where
  | first
  | second
deriving Repr, BEq, DecidableEq

/-- The delivery a settlement decision is about: the link endpoint's role, the delivery
number the disposition names, the delivery count the delivery carries, and the lock token
the caller holds for it.

The delivery number is the `delivery-number` of the delivery the transfer carried. The
transfer names that delivery with `delivery-id`, and `Client.Disposition` carries the
number as the disposition's `first` and `last` bound; a single delivery's range begins and
ends at the same number.

The delivery count and the lock token are the caller's metadata about that delivery, and
they are supplied here because the disposition frame declares no field for either.
`Delivery.deliveryCount` defaults to zero locally in E5, and a caller that holds no lock
token supplies none. -/
structure Delivery where
  /-- The role of the link endpoint whose deliveries the disposition settles. -/
  role : Role
  /-- The delivery number the disposition settles. -/
  deliveryNumber : Nat
  /-- `Delivery.deliveryCount` is caller-supplied metadata for prior unsuccessful
  delivery attempts. Its E5 local constructor default is zero. AMQP Flow `delivery-count`
  is a sender-initialized sequence number. The policy reads no wire count fields,
  including the AMQP Header `delivery-count` attempt field. -/
  deliveryCount : Nat := 0
  /-- The profile-specific lock identifier the caller holds for the delivery, when it
  holds one, as opaque octets whose meaning belongs to the receiving profile. It is not
  the AMQP transfer's `delivery-id` or `delivery-tag`, which name the delivery on the
  link, and it is not the disposition's `delivery-number`; the disposition table declares
  no field that could carry it, so the caller supplies it here and the policy records it
  rather than dropping it at the boundary. It is not a lock the policy acquires, renews,
  or matches. -/
  lockToken : Option Octets := none
deriving Repr, BEq, DecidableEq

/-- The decisions the settlement policy accepts from the application. -/
inductive Request where
  /-- Report the accepted outcome for the delivery. -/
  | accept (delivery : Delivery)
  /-- Report the released outcome: this delivery was not and will not be acted upon.
  It does not decide whether the message is delivered again; the receive engine, the
  flow layer, and the peer own that. -/
  | release (delivery : Delivery)
  /-- Report the rejected outcome: the receiver rejected the message. The generated
  table marks that outcome's `error` field optional, so it is omitted. It does not decide
  whether the message is delivered again; the receive engine, the flow layer, and the
  peer own that. -/
  | reject (delivery : Delivery)
  /-- Report the rejected outcome with an error: the receiver rejected the message with
  the supplied AMQP error condition symbol and description string. The rejected state's
  field list carries exactly one item, the described `error` composite holding the
  condition and description in that order, and the optional `info` map is omitted. The
  strings are carried as supplied; this layer applies no condition vocabulary or policy.
  It does not decide whether the message is delivered again; the receive engine, the
  flow layer, and the peer own that. -/
  | rejectWithError (delivery : Delivery) (condition : String) (description : String)
  /-- Report that this transfer was not and will not be acted upon and that the message
  SHOULD be modified in the specified ways at the node. This policy emits the default
  modified state, omitting the optional `delivery-failed`, `undeliverable-here`, and
  `message-annotations` fields, so it specifies no changes. It does not decide whether
  the message is delivered again; the receive engine, the flow layer, and the peer own that. -/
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
disposition engine that writes the frames, the configured settlement modes, and the
delivery the policy most recently wrote an outcome for. -/
private structure SettlementImpl where
  /-- The disposition engine every settlement this policy writes goes through. -/
  disposition : SpecAMQP.Client.Disposition.Disposition
  /-- The configured sender settlement mode; it does not select the settled flag. -/
  senderSettleMode : SenderSettleMode
  /-- The configured receiver settlement mode; it selects the initial settled flag. -/
  receiverSettleMode : ReceiverSettleMode
  /-- The delivery the policy most recently wrote an outcome for, with the count and
  lock token the caller supplied for it. Retaining only this delivery keeps the
  metadata observable without retaining the session's entire history. -/
  lastDelivery : Option Delivery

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

/-- The generated descriptor value for a declared type, looked up by type name. A missing
descriptor is an internal-table failure, not a malformed caller request. -/
private def descriptorValue (typeName : String) : Except Refusal Value :=
  match SpecAMQP.Generated.Oasis.descriptorOf typeName with
  | some descriptor =>
      .ok (.ulong (descriptor.domain * 2 ^ 32 + descriptor.code))
  | none =>
      .error { condition := internalErrorCondition, reasonClass := "unsupported",
               message := s!"unsupported: the declared surface has no {typeName} type" }

/-- A delivery state the generated table declares: the outcome's descriptor and an empty
field list, which is the outcome's whole body. A missing descriptor is an internal-table
failure, not a malformed caller request. -/
private def outcomeState (outcome : String) : Except Refusal Value := do
  let descriptor ← descriptorValue outcome
  return .described descriptor (.list [])

/-- The generated `error` composite with the caller's condition symbol and description
string in their declared field order. The optional `info` map follows them and is
omitted. A missing descriptor is an internal-table failure, not a malformed caller
request. -/
private def errorValue (condition description : String) : Except Refusal Value := do
  let descriptor ← descriptorValue "error"
  return .described descriptor (.list [.symbol condition, .string description])

/-- The accepted delivery state: the descriptor the generated table declares for
`accepted`, with an empty field list. -/
private def acceptedState : Except Refusal Value :=
  outcomeState "accepted"

/-- The released delivery state: the descriptor the generated table declares for
`released`, with an empty field list. Releasing says this transfer was not and will not be
acted upon; it says nothing by itself about whether the delivery is settled. -/
private def releasedState : Except Refusal Value :=
  outcomeState "released"

/-- The rejected delivery state without an error: the descriptor the generated table
declares for `rejected`, with an empty field list. The generated table marks the
outcome's `error` field optional, so a rejected state with no error is valid and the
field is omitted. -/
private def rejectedState : Except Refusal Value :=
  outcomeState "rejected"

/-- The rejected delivery state with an error: the descriptor the generated table
declares for `rejected`, with a one-item field list holding the described `error`
composite built from the supplied condition symbol and description string. -/
private def rejectedWithErrorState (condition description : String) :
    Except Refusal Value := do
  let rejected ← descriptorValue "rejected"
  let error ← errorValue condition description
  return .described rejected (.list [error])

/-- The default modified delivery state: the descriptor the generated table declares for
`modified`, with an empty field list. The table marks the outcome's `delivery-failed`,
`undeliverable-here`, and `message-annotations` fields optional, so a modified state with
none of them is valid and this mapping omits all three. -/
private def modifiedState : Except Refusal Value :=
  outcomeState "modified"

/-- A settlement policy on the given session's channel with both modes supplied.
Neither mode is sent on an attach. Only the receiver mode selects the initial
disposition's settled flag. No disposition has been written yet. -/
def newWithSettleModes (session : SpecAMQP.Client.Session.Session)
    (senderMode : SenderSettleMode) (receiverMode : ReceiverSettleMode) : Settlement :=
  wrap { disposition := SpecAMQP.Client.Disposition.Disposition.new session,
         senderSettleMode := senderMode,
         receiverSettleMode := receiverMode,
         lastDelivery := none }

/-- A settlement policy with the supplied sender mode and the default receiver
mode, `first`. -/
def newWithSenderSettleMode (session : SpecAMQP.Client.Session.Session)
    (mode : SenderSettleMode) : Settlement :=
  newWithSettleModes session mode .first

/-- A settlement policy on the given session's channel with the attach's declared
sender and receiver settlement mode defaults, `mixed` and `first`. -/
def new (session : SpecAMQP.Client.Session.Session) : Settlement :=
  newWithSenderSettleMode session .mixed

/-- The sender settlement mode configured on this policy. Settlement steps retain it. -/
def senderSettleMode (settlement : Settlement) : SenderSettleMode :=
  (unwrap settlement).senderSettleMode

/-- The receiver settlement mode configured on this policy. Settlement steps retain it. -/
def receiverSettleMode (settlement : Settlement) : ReceiverSettleMode :=
  (unwrap settlement).receiverSettleMode

/-- The delivery count the caller supplied for the delivery the policy most recently
wrote an outcome for, named by that delivery's role and delivery number. It is `none`
before any disposition has been written or for a different delivery: the policy keeps
only the most recent delivery, and the count is answered for exactly the delivery it
belongs to.

This is where the supplied count is observable at this boundary. The disposition frame
declares no delivery-count field, so the count cannot ride the octets; it stays here,
bound to the role and delivery number the caller supplied, and it is reported as supplied
rather than derived from the outcome. -/
def deliveryCount (settlement : Settlement) (role : Role) (deliveryNumber : Nat) :
    Option Nat :=
  match (unwrap settlement).lastDelivery with
  | some delivery =>
      if delivery.role == role && delivery.deliveryNumber == deliveryNumber then
        some delivery.deliveryCount
      else none
  | none => none

/-- The lock token the caller supplied for the delivery the policy most recently wrote
an outcome for, named by that delivery's role and delivery number. It is `none` before
any disposition has been written, for a different delivery, or when the caller
supplied no token: the policy keeps only the most recent delivery, and the token is
answered for exactly the delivery it belongs to.

This is where the supplied token is observable at this boundary. The disposition frame
declares no lock-token field, so the token cannot ride the octets; it stays here, bound to
the role and delivery number the caller supplied, and it is reported as supplied rather
than acquired, renewed, or matched. No refusal message carries it, so this observation is
the only place the policy reports it. -/
def lockToken (settlement : Settlement) (role : Role) (deliveryNumber : Nat) :
    Option Octets :=
  match (unwrap settlement).lastDelivery with
  | some delivery =>
      if delivery.role == role && delivery.deliveryNumber == deliveryNumber then
        delivery.lockToken
      else none
  | none => none

/-- The initial disposition for a decision. Its range names the caller's delivery, its
state is the selected outcome, and its settled flag depends only on the receiver mode. -/
private def dispositionFor (receiverMode : ReceiverSettleMode) (state : Except Refusal Value)
    (delivery : Delivery) : Except Refusal (Event SpecAMQP.Client.Disposition.Request) := do
  let value ← state
  let settled := match receiverMode with
    | .first => true
    | .second => false
  return .request
    (.disposition delivery.role delivery.deliveryNumber delivery.deliveryNumber settled
      (some value))

/-- Translate an application event into the disposition layer's event. A settlement
decision becomes the disposition request that answers it; the other events are the
disposition layer's own and pass through unchanged. -/
private def forward (receiverMode : ReceiverSettleMode) (event : Event Request) :
    Except Refusal (Event SpecAMQP.Client.Disposition.Request) :=
  match event with
  | .request (.accept delivery) => dispositionFor receiverMode acceptedState delivery
  | .request (.release delivery) => dispositionFor receiverMode releasedState delivery
  | .request (.reject delivery) => dispositionFor receiverMode rejectedState delivery
  | .request (.rejectWithError delivery condition description) =>
      dispositionFor receiverMode (rejectedWithErrorState condition description) delivery
  | .request (.modify delivery) => dispositionFor receiverMode modifiedState delivery
  | .octets data => .ok (.octets data)
  | .channelClosed => .ok .channelClosed
  | .tick id => .ok (.tick id)

/-- The delivery a settlement request is about, whichever decision it makes. -/
private def deliveryOf : Request → Delivery
  | .accept delivery => delivery
  | .release delivery => delivery
  | .reject delivery => delivery
  | .rejectWithError delivery _ _ => delivery
  | .modify delivery => delivery

/-- Consume one settlement event on behalf of the supplied session.

The caller must pair the policy with the session it was constructed for. The policy does
not track session identity. The disposition layer checks the supplied session's channel
and, for requests, its active phase, but does not check session identity.

A request is translated into its initial disposition; every other event is forwarded
unchanged. A refusal returns before an effect exists, and a taken request's effects are
the disposition layer's ordered octets and notification. A taken request records the
delivery it wrote an outcome for, so the delivery count and lock token stay observable;
a refused one records nothing. -/
def step (session : SpecAMQP.Client.Session.Session) (settlement : Settlement)
    (event : Event Request) :
    Except Refusal (Settlement × List (Effect Notification)) := do
  let impl := unwrap settlement
  let forwarded ← forward impl.receiverSettleMode event
  let (disposition, effects) ←
    SpecAMQP.Client.Disposition.Disposition.step session impl.disposition forwarded
  let lastDelivery :=
    match event with
    | .request request => some (deliveryOf request)
    | .octets _ => impl.lastDelivery
    | .channelClosed => impl.lastDelivery
    | .tick _ => impl.lastDelivery
  return (wrap { impl with disposition := disposition, lastDelivery := lastDelivery }, effects)

end Settlement

end SpecAMQP.Client.Settlement
