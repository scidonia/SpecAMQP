import Client.State
import Generated.Oasis.Types
import Spec.Codec
import Spec.Connection
import Spec.Frame

/-!
# The client session emitter: begin and end

A session is one channel's worth of protocol between two endpoints: the begin that
creates it, the links it carries, and the end that closes it. This module is the client
side of the first and last of those moves. It carries the engine's session state, turns a
begin or end request into the frame the wire takes, and refuses a request the session's
own state does not permit.

The input and output vocabulary is `Client.State`'s: a request arrives as
`Event.request`, and what the engine emits is an ordered list of `Effect`
values, with octets for the channel and a notification for the application. A refusal is
the function's `Except` error rather than an effect, because no frame is written for it:
the caller learns that the request was not taken instead of reading a notification that
could be mistaken for progress.

## Frames

One operation builds one `Spec.Frame.Frame` and returns the octets
`Spec.Frame.writeFrame` produces for it: `doff` is two (no extended header), the type is
`.amqp`, the channel is the one the session was constructed on, the extended header and
the payload are empty, and the body is a described performative. The performative's
descriptor is read from `Generated.Oasis.Types` by the declared type's name, so a
re-generated table changes the descriptor this module writes and no code here carries a
descriptor code.

A locally initiated begin sets no `remote-channel` and carries the three mandatory
fields the generated field table declares, in their declared order: `next-outgoing-id`,
`incoming-window`, and `outgoing-window`. Those values are the caller's, because the
windows are a session's own flow-control policy rather than a number this layer invents;
a value that does not fit a `uint` is refused. The end has no mandatory field and its
optional `error` is omitted, so it is an empty performative field list.

## Why this module does not import the session machine

`Spec.Session` reads the session's transitions, but it imports `Spec.Message`, which
imports `Harness.Runner`. A production client emitter stays inside the IO-free closure
`Client.State` already inhabits, so this module reads the frame writer and the generated
tables directly and does not take the peer's state machine with it. The session rules it
follows are the artifact's: a session endpoint sends one begin, the states the diagram
draws for a locally initiated session are UNMAPPED, BEGIN_SENT, and END_SENT, and a
request the state's description does not permit is the `amqp:illegal-state` refusal site
rather than a frame.

What this module deliberately does not do: it does not allocate handles, attach or detach
links, process inbound frames, answer a peer's begin, close a connection, or touch a
socket, clock, or random source. Those belong to the link layer, the connection layer,
and the runtime, in that order. A transport ending and a tick are events this layer
leaves unchanged: the connection owns the channel's lifetime, and this module's step
answers only its own request alphabet.
-/

namespace SpecAMQP.Client.Session

open SpecAMQP.Client.State
open SpecAMQP.Generated.Oasis (types)
open SpecAMQP.Harness (Octets)
open SpecAMQP.Spec.Codec (Value)
open SpecAMQP.Spec.Frame (Frame)

/-- A refusal of a session request: the AMQP error condition that classifies it, the
reason class the corpus vocabulary reads, and the message a caller sees.

`condition` is a symbol resolved from the generated `amqp-error` choices rather than
typed here, so a table that renames a condition changes what a caller observes. The
message keeps the class-led shape the session layer's refusals have — the class, a
colon, a space, and the prose — so a refusal this module reports reads like one the
specification's session machine reports. -/
structure Refusal where
  /-- The AMQP error condition the refusal is classified by. -/
  condition : String
  /-- The reason class, in the corpus vocabulary's spelling. -/
  reasonClass : String
  /-- The class-led message a caller sees. -/
  message : String
deriving Repr, BEq, DecidableEq

/-- The `amqp-error` choice the artifact names `illegal-state`: the condition a request
that the session's state does not permit is refused under, and the condition an end
issued for such a state would name. -/
def illegalStateCondition : String :=
  (SpecAMQP.Spec.Connection.choiceValue? "amqp-error" "illegal-state").getD
    "the amqp-error choice declares no illegal-state"

/-- The `amqp-error` choice the artifact names `invalid-field`: the condition for a
request whose parameter is outside the range its declared field can carry. -/
def invalidFieldCondition : String :=
  (SpecAMQP.Spec.Connection.choiceValue? "amqp-error" "invalid-field").getD
    "the amqp-error choice declares no invalid-field"

/-- The `amqp-error` choice the artifact names `internal-error`: the condition a frame
this module could not write is reported under. Constructing a frame from checked inputs
leaves this path unreachable, but a writer failure is reported rather than dropped. -/
private def internalErrorCondition : String :=
  (SpecAMQP.Spec.Connection.choiceValue? "amqp-error" "internal-error").getD
    "the amqp-error choice declares no internal-error"

/-- A refusal of a given class, with the class-led message the session layer's refusals
carry. -/
private def refusal (condition reasonClass prose : String) : Refusal :=
  { condition, reasonClass, message := s!"{reasonClass}: {prose}" }

/-- Where a locally initiated session endpoint is in the session diagram. `unmapped` is
the state before its begin, `beginSent` the state after a locally initiated begin, and
`endSent` the state after its end. -/
inductive Status where
  | unmapped
  | beginSent
  | endSent
deriving Repr, BEq, DecidableEq

/-- The requests the session layer accepts from the application.

The begin carries the three mandatory field values because the windows are the caller's
flow-control policy. `end_` carries nothing: the optional `error` field is omitted, so a
caller that wants to report a condition uses the refusal path rather than an end this
layer has no field for. -/
inductive Request where
  /-- Begin a locally initiated session with these mandatory field values. -/
  | begin (nextOutgoingId incomingWindow outgoingWindow : Nat)
  /-- End the session. -/
  | end_
deriving Repr, BEq, DecidableEq

/-- The notifications the session layer emits to its application: the progress of a
request that was taken. A refusal is not a notification; it is the step's `Except`
error. -/
inductive Notification where
  /-- The begin was written and the session is in `beginSent`. -/
  | begun
  /-- The end was written and the session is in `endSent`. -/
  | ended
deriving Repr, BEq, DecidableEq

/-- The session engine's representation. Private to this module: a caller compares and
reads the public `Session` through `Session.status` and `Session.channel`, and cannot
construct a state that skips a transition. -/
private structure SessionImpl where
  channelNumber : Nat
  phase : Status

/-- A session endpoint: the channel it sends on and the state of its begin/end
lifecycle. The representation is hidden, so a caller cannot forge a session that is
begun without a begin having been written. -/
def Session : Type := SessionImpl

namespace Session

/-- The greatest channel number the two CHANNEL octets carry. The frame writer checks the
same bound; this layer refuses the channel when the session is constructed so that no
later operation can be handed an unwritable channel. -/
private def channelMax : Nat := 2 ^ (8 * SpecAMQP.Spec.Frame.channelOctets) - 1

/-- The greatest value a `uint` field carries. The three mandatory begin fields are
`uint`-shaped, and a larger value is not one the encoder writes. -/
private def uintMax : Nat := 2 ^ 32 - 1

/-- A session on the given channel, before its begin has been written.

A channel outside the CHANNEL field's range is refused here rather than at the first
emission, because every frame this session writes would carry it and no request could
make the session usable. -/
def new (channel : Nat) : Except Refusal Session :=
  if channel ≤ channelMax then
    .ok { channelNumber := channel, phase := .unmapped }
  else
    .error (refusal invalidFieldCondition "malformed"
      s!"channel {channel} does not fit the two CHANNEL octets: the largest channel is \
        {channelMax}")

/-- The channel this session sends on, which every frame it writes carries. -/
def channel (session : Session) : Nat := session.channelNumber

/-- Where this session is in its begin/end lifecycle. -/
def status (session : Session) : Status := session.phase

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

/-- One frame on this session's channel: no extended header, an AMQP type, and the
performative this operation wrote as the body. -/
private def frameOf (session : Session) (body : Value) : Frame :=
  { doff := 2
    frameType := .amqp
    channel := session.channel
    extended := #[]
    body := some body
    payload := #[] }

/-- The octets `Spec.Frame.writeFrame` produces for a frame. The inputs this module
builds have already been checked, so a writer refusal is reported as an internal error
with the writer's own class rather than discarded. -/
private def octetsOf (frame : Frame) : Except Refusal Octets :=
  match SpecAMQP.Spec.Frame.writeFrame frame with
  | .ok octets => .ok octets
  | .error failure =>
      .error { condition := internalErrorCondition, reasonClass := failure.reasonClass,
               message := failure.message }

/-- The begin body: the optional `remote-channel` left null, then the three mandatory
fields in their declared order. -/
private def beginBody (nextOutgoingId incomingWindow outgoingWindow : Nat) :
    Except Refusal Value := do
  let descriptor ← descriptorOf "begin"
  return .described descriptor (.list [
    .null,
    .uint nextOutgoingId,
    .uint incomingWindow,
    .uint outgoingWindow])

/-- The end body: no mandatory field, and the optional `error` is omitted. -/
private def endBody : Except Refusal Value := do
  let descriptor ← descriptorOf "end"
  return .described descriptor (.list [])

/-- Refuse a field value the four-octet `uint` form cannot carry. -/
private def checkUint (field : String) (value : Nat) : Except Refusal Unit :=
  if value ≤ uintMax then .ok ()
  else
    .error (refusal invalidFieldCondition "malformed"
      s!"{field} {value} does not fit the uint field: the greatest value is {uintMax}")

/-- The begin operation: one begin from UNMAPPED, otherwise the illegal-state refusal.
The state is read before the fields are, so a begin in a begun or ended session is
refused as a transition rather than as a field problem. -/
private def beginSession (session : Session)
    (nextOutgoingId incomingWindow outgoingWindow : Nat) :
    Except Refusal (Session × List (Effect Notification)) := do
  match session.status with
  | .unmapped => pure ()
  | .beginSent =>
      .error (refusal illegalStateCondition "illegalState"
        "a session sends one begin, and this session has already sent its begin")
  | .endSent =>
      .error (refusal illegalStateCondition "illegalState"
        "a session that has ended cannot send a begin")
  checkUint "next-outgoing-id" nextOutgoingId
  checkUint "incoming-window" incomingWindow
  checkUint "outgoing-window" outgoingWindow
  let body ← beginBody nextOutgoingId incomingWindow outgoingWindow
  let octets ← octetsOf (frameOf session body)
  return ({ session with phase := .beginSent },
    [Effect.octets octets, Effect.notification .begun])

/-- The end operation: one end from BEGIN_SENT, otherwise the illegal-state refusal.
Ending a session that has not begun or has already ended writes nothing. -/
private def endSession (session : Session) :
    Except Refusal (Session × List (Effect Notification)) := do
  match session.status with
  | .beginSent => pure ()
  | .unmapped =>
      .error (refusal illegalStateCondition "illegalState"
        "a session that has not begun cannot end")
  | .endSent =>
      .error (refusal illegalStateCondition "illegalState"
        "a session that has ended cannot end again")
  let body ← endBody
  let octets ← octetsOf (frameOf session body)
  return ({ session with phase := .endSent }, [Effect.octets octets, Effect.notification .ended])

/-- Dispatch one request of this layer's alphabet. -/
private def handle (session : Session) (request : Request) :
    Except Refusal (Session × List (Effect Notification)) :=
  match request with
  | .begin nextOutgoingId incomingWindow outgoingWindow =>
      beginSession session nextOutgoingId incomingWindow outgoingWindow
  | .end_ => endSession session

/-- Consume one engine event.

An application request is this layer's to answer; an inbound buffer, a transport close,
and a tick are not. The connection owns channel decoding and the connection's lifetime,
and the link layer owns the frames that arrive on a session, so those events leave the
state unchanged and emit nothing. The function is total over the event alphabet because
the engine's input type is, and a layer that silently handled another layer's event
would be the place two readings of the same frame could diverge. -/
def step (session : Session) (event : Event Request) :
    Except Refusal (Session × List (Effect Notification)) :=
  match event with
  | Event.request request => handle session request
  | Event.octets _ | Event.channelClosed | Event.tick _ => .ok (session, [])

end Session

end SpecAMQP.Client.Session
