import Client.Link
import Client.Session
import Generated.Oasis.Types
import Spec.Codec
import Spec.Connection
import Spec.Frame

/-!
# The client disposition emitter

A disposition tells the peer which deliveries a range of delivery numbers reached a state
at: the role whose transfers it is about, the first and last delivery number, whether the
deliveries are settled, and — when the caller has one — the delivery state itself. This
module is the client side of that one move. It turns a disposition request into the frame
the wire takes, refuses a request whose range or state the declared surface does not
admit, and leaves every other event unchanged.

The input and output vocabulary is `Client.State`'s, as in `Client.Session` and
`Client.Link`: a request arrives as `Event.request`, what the engine emits is an ordered
list of `Effect` values, and a refusal is the function's `Except` error because no frame
is written for it.

## What the caller supplies, and what this layer does not decide

The role, the delivery range, the settled flag, and the delivery state are the caller's.
The state is the one a settlement policy chose — E5 supplies accept, release, reject, or
modify, and a transaction layer supplies its own delivery states — so this module carries
it as the value it was given rather than interpreting, replacing, or inventing one. What
it does check is the declared surface's own typing: the state, when supplied, must be a
described value whose declared type provides `delivery-state`. Reading that from
`Generated.Oasis.Types` rather than matching a fixed list of outcomes keeps every declared
delivery state — including the transaction layer's `transactional-state` — admissible and
a value of any other type refused. A rejected state supplied by the caller may carry the
optional `error` composite with its condition symbol and description string; this layer
carries those fields verbatim, and a rejected state supplied without one omits the field.

The settled flag is likewise the caller's settlement decision; this layer does not enforce
a negotiated sender- or receiver-settle mode, track credit, allocate delivery numbers, or
receive transfers. Those are the settlement policy's, the flow layer's, and the receive
layer's business, in that order.

## Frames

One operation builds one `Spec.Frame.Frame` and returns the octets
`Spec.Frame.writeFrame` produces for it: `doff` is two (no extended header), the type is
`.amqp`, the channel is the one the session was constructed on, the extended header and
the payload are empty, and the body is a described performative. The performative's
descriptor is read from `Generated.Oasis.Types` by the declared type's name, and the
fields are written in their declared order.

The mandatory `role` and `first` come first. The `last` bound and the `settled` flag
follow explicitly, because this layer emits them rather than relying on the declared
defaults: the range and the settlement are the request's, and a frame that left either
unset would not carry what the caller asked to dispose of. The optional `state` follows
when one is supplied, and the optional `batchable` hint is omitted — absence is its
declared default. The role's boolean is the generated `role` choice the declared name
names, not a typed truth value.

## What this module deliberately does not do

It does not send or receive a transfer, allocate or reassemble payloads, grant or spend
credit, enforce a negotiated settlement mode, run a link or session state machine, or
touch a socket, clock, or random source. A transport closing and a tick are events this
layer leaves unchanged, and a peer's octets are not this endpoint's request: they leave
the state unchanged and emit nothing, because receive-transfer belongs to a later layer.
-/

namespace SpecAMQP.Client.Disposition

open SpecAMQP.Client.State
open SpecAMQP.Generated.Oasis (types)
open SpecAMQP.Harness (Octets)
open SpecAMQP.Spec.Codec (Value typeName)
open SpecAMQP.Spec.Connection (choiceValue?)
open SpecAMQP.Spec.Frame (Frame)

/-- A refusal of a disposition request: the AMQP error condition that classifies it, the
reason class the corpus vocabulary reads, and the message a caller sees.

`condition` is a symbol resolved from the generated choice tables rather than typed here,
so a table that renames one changes what a caller observes. The message keeps the
class-led shape the session and link layers' refusals have. -/
structure Refusal where
  /-- The AMQP error condition the refusal is classified by. -/
  condition : String
  /-- The reason class, in the corpus vocabulary's spelling. -/
  reasonClass : String
  /-- The class-led message a caller sees. -/
  message : String
deriving Repr, BEq, DecidableEq

/-- The `amqp-error` choice the artifact names `invalid-field`: the condition for a request
whose parameter is outside the range or the type its declared field can carry. -/
def invalidFieldCondition : String :=
  SpecAMQP.Client.Session.invalidFieldCondition

/-- The `amqp-error` choice the artifact names `illegal-state`: the condition a request the
session's state does not permit is refused under. -/
def illegalStateCondition : String :=
  SpecAMQP.Client.Session.illegalStateCondition

/-- The `amqp-error` choice the artifact names `internal-error`: the condition a frame this
module could not write is reported under. Constructing a frame from checked inputs leaves
this path unreachable, but a writer failure is reported rather than dropped. -/
private def internalErrorCondition : String :=
  (choiceValue? "amqp-error" "internal-error").getD
    "the amqp-error choice declares no internal-error"

/-- A refusal of a given class, with the class-led message the session layer's refusals
carry. -/
private def refusal (condition reasonClass prose : String) : Refusal :=
  { condition, reasonClass, message := s!"{reasonClass}: {prose}" }

/-- A role as a disposition names it: the end that sent the transfers the disposition is
about. It is `Client.Link`'s role vocabulary, because a link endpoint is what the role
field identifies, and it is the caller's — this layer does not look the role up in a link
table. -/
abbrev Role := SpecAMQP.Client.Link.Role

/-- The requests the disposition layer accepts from the application.

The role and the delivery range say which deliveries the request is about; `settled` is
the caller's settlement decision; and `state` is the delivery state a settlement policy
supplied, or `none` when the disposition carries none. -/
inductive Request where
  /-- Dispose of the deliveries from `first` to `last` for this role. -/
  | disposition (role : Role) (first : Nat) (last : Nat) (settled : Bool)
      (state : Option Value)
deriving Repr, BEq

/-- The notifications the disposition layer emits to its application: the progress of a
request that was taken. A refusal is not a notification; it is the step's `Except` error. -/
inductive Notification where
  /-- The disposition was written for this role's delivery range. -/
  | disposed (first : Nat) (last : Nat)
deriving Repr, BEq, DecidableEq

/-- The key a disposition's representation is held behind. Its only value is declared
here, and the public `Disposition` is a function from it, so a caller outside this module
can write no application of that function: the sealed type has no public eliminator. -/
private inductive DispositionKey where
  | key

/-- The disposition engine's representation. Private to this module: the channel is fixed
at construction and there is no other state to forge. -/
private structure DispositionImpl where
  /-- The session channel every disposition this engine writes carries. -/
  channelNumber : Nat

/-- A disposition engine on one session's channel.

The public type is a function from a key of this module's own to the representation. The
key is constructible in this module alone, so the representation is sealed: unfolding the
type yields only a function whose argument no caller can produce. Every observation and
every transition goes through the operations below, and a caller cannot move the engine to
another session's channel. -/
def Disposition : Type := DispositionKey → DispositionImpl

namespace Disposition

/-- Build a public disposition engine from its representation. -/
private def wrap (impl : DispositionImpl) : Disposition := fun _ => impl

/-- The representation of a public disposition engine. The module's own key is what makes
the sealed function applicable, and it is applicable here and nowhere else. -/
private def unwrap (disposition : Disposition) : DispositionImpl := disposition .key

/-- The greatest value a four-octet `delivery-number` field carries. -/
private def uintMax : Nat := 2 ^ 32 - 1

/-- The boolean the generated `role` choice gives a role. The field is a restricted
boolean whose two choices the artifact names `sender` and `receiver`; reading the choice
rather than typing the bit keeps a regenerated table in charge of the encoding. -/
private def roleValue (role : Role) : Bool :=
  match role with
  | .sender => (choiceValue? "role" "sender").getD "false" == "true"
  | .receiver => (choiceValue? "role" "receiver").getD "true" == "true"

/-- A disposition engine on the given session's channel. The channel is fixed at
construction: every disposition in this engine belongs to that session. -/
def new (session : SpecAMQP.Client.Session.Session) : Disposition :=
  wrap { channelNumber := SpecAMQP.Client.Session.Session.channel session }

/-- The value a performative's descriptor takes: the declared type's domain and code
combined as `Spec.Frame.typeOfDescriptor` reads them, looked up by the type's declared
name so no code here names a descriptor literal. -/
private def descriptorOf (typeName : String) : Except Refusal Value :=
  match types.find? (fun entry => entry.name == typeName) with
  | none =>
      .error (refusal internalErrorCondition "unsupported"
        s!"the declared surface has no type named {typeName}")
  | some entry =>
      match entry.descriptor with
      | none =>
          .error (refusal internalErrorCondition "unsupported"
            s!"the declared surface gives {typeName} no descriptor")
      | some descriptor =>
          .ok (.ulong (descriptor.domain * 2 ^ 32 + descriptor.code))

/-- One frame on this engine's channel: no extended header, an AMQP type, and the
performative this operation wrote as the body. -/
private def frameOf (impl : DispositionImpl) (body : Value) : Frame :=
  { doff := 2
    frameType := .amqp
    channel := impl.channelNumber
    extended := #[]
    body := some body
    payload := #[] }

/-- The octets `Spec.Frame.writeFrame` produces for a frame. The inputs this module builds
have already been checked, so a writer refusal is reported as an internal error with the
writer's own class rather than discarded. -/
private def octetsOf (frame : Frame) : Except Refusal Octets :=
  match SpecAMQP.Spec.Frame.writeFrame frame with
  | .ok octets => .ok octets
  | .error failure =>
      .error { condition := internalErrorCondition, reasonClass := failure.reasonClass,
               message := failure.message }

/-- The disposition body: `role`, `first`, `last`, and `settled` in their declared order,
then the caller's `state` when one is supplied. The optional `batchable` hint follows no
field and is omitted. -/
private def body (role : Role) (first last : Nat) (settled : Bool) (state : Option Value) :
    Except Refusal Value := do
  let descriptor ← descriptorOf "disposition"
  let items :=
    [.boolean (roleValue role), .uint first, .uint last, .boolean settled] ++
      match state with
      | none => []
      | some value => [value]
  return .described descriptor (.list items)

/-- Refuse a field value the four-octet `uint` form cannot carry. -/
private def checkUint (field : String) (value : Nat) : Except Refusal Unit :=
  if value ≤ uintMax then .ok ()
  else
    .error (refusal invalidFieldCondition "malformed"
      s!"{field} {value} does not fit the uint field: the greatest value is {uintMax}")

/-- Refuse a supplied delivery state that is not one the declared surface declares. The
state is carried as the caller gave it; this checks its type, not its meaning: a described
value is a delivery state exactly when the declared type its descriptor names provides
`delivery-state`. Reading that metadata keeps every declared delivery state — the four
outcomes, `received`, `declared`, and the transaction layer's `transactional-state` —
admissible without naming them here, and refuses a value the wire does not type as one. -/
private def checkState (state : Value) : Except Refusal Unit :=
  match state with
  | .described descriptor _ =>
      match SpecAMQP.Spec.Frame.typeOfDescriptor descriptor with
      | some declaration =>
          if declaration.provides.contains "delivery-state" then .ok ()
          else
            .error (refusal invalidFieldCondition "malformed"
              s!"the disposition's state is a {declaration.name}, whose declared type does \
                not provide delivery-state")
      | none =>
          .error (refusal invalidFieldCondition "malformed"
            "the disposition's state names no declared type, and a delivery state is a \
              declared described type")
  | other =>
      .error (refusal invalidFieldCondition "malformed"
        s!"the disposition's state is a {typeName other}, and a delivery state is a \
          described value")

/-- The disposition operation: check the caller's range and state, then write the frame. -/
private def dispose (impl : DispositionImpl) (role : Role) (first last : Nat)
    (settled : Bool) (state : Option Value) :
    Except Refusal (DispositionImpl × List (Effect Notification)) := do
  checkUint "first" first
  checkUint "last" last
  if first ≤ last then pure ()
  else
    .error (refusal invalidFieldCondition "malformed"
      s!"the disposition's range runs from delivery {first} to {last}, which is not a range")
  match state with
  | none => pure ()
  | some value => checkState value
  let frameBody ← body role first last settled state
  let octets ← octetsOf (frameOf impl frameBody)
  return (impl, [Effect.octets octets, Effect.notification (.disposed first last)])

/-- Refuse a request offered an engine built on another session's channel. -/
private def checkSession (session : SpecAMQP.Client.Session.Session)
    (impl : DispositionImpl) : Except Refusal Unit :=
  if SpecAMQP.Client.Session.Session.channel session == impl.channelNumber then .ok ()
  else
    .error (refusal illegalStateCondition "illegalState"
      s!"the disposition engine belongs to channel {impl.channelNumber}, and the supplied \
        session is on channel {SpecAMQP.Client.Session.Session.channel session}")

/-- Refuse a disposition unless the supplied session has begun and has not ended: a
disposition belongs to a session that may send, which is `beginSent` or `mapped`. Before
the begin, after a local end, and after a peer end it is the typed illegal-state refusal
rather than a frame. -/
private def checkActive (session : SpecAMQP.Client.Session.Session) : Except Refusal Unit :=
  match SpecAMQP.Client.Session.Session.status session with
  | .beginSent | .mapped => .ok ()
  | .unmapped =>
      .error (refusal illegalStateCondition "illegalState"
        "a disposition requires a begun session, and this session has not begun")
  | .endSent =>
      .error (refusal illegalStateCondition "illegalState"
        "a disposition cannot be answered by a session that has ended")
  | .endRcvd =>
      .error (refusal illegalStateCondition "illegalState"
        "a disposition cannot be answered by a session that has received its peer's end")

/-- Consume one engine event on behalf of the supplied session.

Callers must use the engine's session. This step checks that the supplied session's
channel matches the engine's and, for request events, that the session is active.
It does not check session identity. An inactive request gets a typed refusal without
a frame. A peer's octets, a transport close, and a tick are not this layer's input,
so they leave the state unchanged and emit nothing. -/
def step (session : SpecAMQP.Client.Session.Session) (disposition : Disposition)
    (event : Event Request) :
    Except Refusal (Disposition × List (Effect Notification)) :=
  let impl := unwrap disposition
  let answer : Except Refusal (DispositionImpl × List (Effect Notification)) := do
    checkSession session impl
    match event with
    | Event.request request =>
        checkActive session
        match request with
        | .disposition role first last settled state =>
            dispose impl role first last settled state
    | Event.octets _ | Event.channelClosed | Event.tick _ => .ok (impl, [])
  match answer with
  | .ok (next, effects) => .ok (wrap next, effects)
  | .error reason => .error reason

end Disposition

end SpecAMQP.Client.Disposition
