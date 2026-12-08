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
begin or end request into the frame the wire takes, refuses a request the session's own
state does not permit, and answers the peer's begin and end by recording or clearing the
channel that peer speaks on.

The input and output vocabulary is `Client.State`'s: a request arrives as
`Event.request`, octets the channel delivered arrive as `Event.octets`, and what the
engine emits is an ordered list of `Effect` values, with octets for the channel and a
notification for the application. A refusal is the function's `Except` error rather than
an effect, because no frame is written for it: the caller learns that the request was not
taken instead of reading a notification that could be mistaken for progress.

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

An inbound buffer is read at the same frame boundary: `Spec.Frame.readFrame` decodes one
complete frame, and the octets it consumed must be the whole buffer, so a valid frame
prefix followed by trailing octets is refused rather than accepted on its first frame.
The decoded frame's performative decides what this layer answers: a peer `begin` or
`end` is the session's to read, and any other performative is left to the link layer
that owns it. The peer's begin maps the channel it actually arrived on; the
`remote-channel` value is not consulted, because a begin answering a locally initiated
session is not the direction whose field the specification checks.

## Why this module does not import the session machine

`Spec.Session` reads the session's transitions, but it imports `Spec.Message`, which
imports `Harness.Runner`. A production client emitter stays inside the IO-free closure
`Client.State` already inhabits, so this module reads the frame reader, the frame writer,
and the generated tables directly and does not take the peer's state machine with it. The
session rules it follows are the artifact's: a session endpoint sends one begin; the
states the diagram draws for a locally initiated session are UNMAPPED, BEGIN_SENT,
MAPPED, END_SENT, and END_RCVD; a received end arrives only on the channel the received
begin mapped; and a request the state's description does not permit is the
`amqp:illegal-state` refusal site rather than a frame.

What this module deliberately does not do: it does not allocate handles, attach or detach
links, answer a peer's attach or detach or any other link-owned frame, close a
connection, or touch a socket, clock, or random source. Those belong to the link layer,
the connection layer, and the runtime, in that order. A transport ending and a tick are
events this layer leaves unchanged: the connection owns the channel's lifetime, and this
module's step answers its own request alphabet and the two session frames that complete
its mapping.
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

/-- The `connection-error` choice the artifact names `framing-error`: the condition a
peer's frame that cannot be read, or that arrives on a channel this session has not
mapped, is refused under. It is the session machine's wire condition for the same
failures, read from the connection layer rather than typed here. -/
private def framingErrorCondition : String :=
  SpecAMQP.Spec.Connection.framingError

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
the state before its begin, `beginSent` the state after a locally initiated begin,
`mapped` the state once the peer's begin has answered it, `endSent` the state after a
local end, and `endRcvd` the state after a peer end that completed the receive side.
`mapped` and `endSent` may each retain the peer channel the received begin mapped;
`unmapped` and `endRcvd` hold none. -/
inductive Status where
  | unmapped
  | beginSent
  | mapped
  | endSent
  | endRcvd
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
  /-- The end was written: the session is in `endSent`, or in `unmapped` when the end
  completed a peer-ended session. -/
  | ended
deriving Repr, BEq, DecidableEq

/-- The key a session's representation is held behind. Its only value is declared here,
and the public `Session` is a function from it, so a caller outside this module can write
no application of that function: the sealed type has no public eliminator. -/
private inductive SessionKey where
  | key

/-- The session engine's representation. Private to this module: a caller compares and
reads the public `Session` through `Session.status`, `Session.channel`, and
`Session.incomingChannel`, and cannot construct a state that skips a transition. -/
private structure SessionImpl where
  channelNumber : Nat
  phase : Status
  /-- The channel the peer's begin mapped, or `none` before one has been received or
  after the mapping has been closed. -/
  incoming : Option Nat

/-- A session endpoint: the channel it sends on, the state of its begin/end lifecycle,
and the peer channel its received begin mapped.

The public type is a function from a key of this module's own to the representation. The
key is constructible in this module alone, so the representation is sealed: unfolding the
type yields only a function whose argument no caller can produce, and applying it reaches
the state exactly where this module does so. Every observation and every transition goes
through the operations below, and a caller cannot forge a session that is begun without a
begin having been written. -/
def Session : Type := SessionKey → SessionImpl

namespace Session

/-- Build a public session from its representation. -/
private def wrap (impl : SessionImpl) : Session := fun _ => impl

/-- The representation of a public session. The module's own key is what makes the
sealed function applicable, and it is applicable here and nowhere else. -/
private def unwrap (session : Session) : SessionImpl := session .key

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
    .ok (wrap { channelNumber := channel, phase := .unmapped, incoming := none })
  else
    .error (refusal invalidFieldCondition "malformed"
      s!"channel {channel} does not fit the two CHANNEL octets: the largest channel is \
        {channelMax}")

/-- The channel this session sends on, which every frame it writes carries. It is the
local channel, and it may differ from the peer channel a received begin mapped. -/
def channel (session : Session) : Nat := (unwrap session).channelNumber

/-- The peer channel this session's received begin mapped, when one has been received
and the mapping has not yet been closed. -/
def incomingChannel (session : Session) : Option Nat := (unwrap session).incoming

/-- Where this session is in its begin/end lifecycle. -/
def status (session : Session) : Status := (unwrap session).phase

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
private def frameOf (session : SessionImpl) (body : Value) : Frame :=
  { doff := 2
    frameType := .amqp
    channel := session.channelNumber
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

/-- The performative name a body carries, when its descriptor names a declared type. -/
private def performativeOf (body : Value) : Option String :=
  match body with
  | .described descriptor _ =>
      (SpecAMQP.Spec.Frame.typeOfDescriptor descriptor).map
        (fun declaration => declaration.name)
  | _ => none

/-- Read one complete frame from an octet buffer. The channel delivers a buffer that
this layer's peer exchanged as one frame, so a reader that stops short of the buffer
leaves trailing octets no session would see, and the buffer is refused at the frame
boundary rather than accepted on its valid prefix. The reader's own refusal keeps its
reason class and class-led message. -/
private def frameOfOctets (octets : Octets) : Except Refusal Frame := do
  let (frame, consumed) ←
    match SpecAMQP.Spec.Frame.readFrame octets with
    | .ok result => pure result
    | .error failure =>
        .error { condition := framingErrorCondition,
                 reasonClass := failure.reasonClass, message := failure.message }
  if consumed ≠ octets.size then
    .error (refusal framingErrorCondition "malformed"
      s!"the frame reader consumed {consumed} of the {octets.size} octets, leaving \
        {octets.size - consumed} unconsumed; one complete frame was expected")
  return frame

/-- Answer a received begin. The begin that answers this endpoint's locally initiated
begin maps the channel it actually arrived on, which is the peer's channel for every
later frame it sends. Its `remote-channel` is deliberately not read: the
specification's `.beginSent` receive branch records the arriving channel without
validating that field, and only the opposite direction — a begin answering a remotely
initiated session — checks it.

A peer begin answers one locally initiated begin, so it is taken only while
`.beginSent`. In `.mapped`, `.endSent`, and `.endRcvd` the answer has already been
taken, and a second peer begin is the `amqp:illegal-state` refusal: no session or
effect is returned, and the supplied session keeps its channel and mapping. `.unmapped`
is not a refusal here because a begin in that state is the peer initiating a session
this layer does not own; it leaves the session and effects unchanged. -/
private def receiveBegin (session : SessionImpl) (frame : Frame) :
    Except Refusal (SessionImpl × List (Effect Notification)) :=
  match session.phase with
  | .beginSent =>
      .ok ({ session with phase := .mapped, incoming := some frame.channel }, [])
  | .mapped =>
      .error (refusal illegalStateCondition "illegalState"
        "a peer begin answers one locally initiated begin, and this session's begin \
          has already been answered")
  | .endSent =>
      .error (refusal illegalStateCondition "illegalState"
        "a session that has ended cannot answer a peer begin")
  | .endRcvd =>
      .error (refusal illegalStateCondition "illegalState"
        "a session that has received its peer's end cannot answer a peer begin")
  | .unmapped => .ok (session, [])

/-- Answer a received end, which closes the mapping a received begin established. It is
accepted only on the channel that mapping names: on `.mapped` it moves the session to
`.endRcvd` with the mapping cleared, and on `.endSent` with a retained mapping it moves
to `.unmapped`, completing the lifecycle. A frame on any other channel, or a state with
no incoming mapping, is the wire-level `framing-error` with the `illegalState` class, and
the supplied session is preserved. -/
private def receiveEnd (session : SessionImpl) (frame : Frame) :
    Except Refusal (SessionImpl × List (Effect Notification)) :=
  match session.incoming, session.phase with
  | some mapped, .mapped =>
      if frame.channel == mapped then
        .ok ({ session with phase := .endRcvd, incoming := none }, [])
      else
        .error (refusal framingErrorCondition "illegalState"
          s!"a peer end carries channel {frame.channel}, and this session's incoming \
            channel is {mapped}")
  | some mapped, .endSent =>
      if frame.channel == mapped then
        .ok ({ session with phase := .unmapped, incoming := none }, [])
      else
        .error (refusal framingErrorCondition "illegalState"
          s!"a peer end carries channel {frame.channel}, and this session's incoming \
            channel is {mapped}")
  | _, _ =>
      .error (refusal framingErrorCondition "illegalState"
        "a peer end arrived when this session has no incoming channel mapped")

/-- Consume one inbound octet buffer: read its complete frame and answer a peer begin or
end. A performative this layer does not own — a link attach, detach, or transfer — leaves
the session unchanged, because the link layer answers it. No receive path emits an
effect: a peer's frame is not this endpoint's application request. -/
private def receive (session : SessionImpl) (octets : Octets) :
    Except Refusal (SessionImpl × List (Effect Notification)) := do
  let frame ← frameOfOctets octets
  let body ←
    match frame.body with
    | some body => pure body
    | none =>
        .error (refusal framingErrorCondition "malformed"
          "the frame carries no performative body")
  match performativeOf body with
  | some "begin" => receiveBegin session frame
  | some "end" => receiveEnd session frame
  | _ => .ok (session, [])

/-- The begin operation: one begin from UNMAPPED, otherwise the illegal-state refusal.
The state is read before the fields are, so a begin in a begun, mapped, ended, or
peer-ended session is refused as a transition rather than as a field problem. -/
private def beginSession (session : SessionImpl)
    (nextOutgoingId incomingWindow outgoingWindow : Nat) :
    Except Refusal (SessionImpl × List (Effect Notification)) := do
  match session.phase with
  | .unmapped => pure ()
  | .beginSent =>
      .error (refusal illegalStateCondition "illegalState"
        "a session sends one begin, and this session has already sent its begin")
  | .mapped =>
      .error (refusal illegalStateCondition "illegalState"
        "a session sends one begin, and this session's begin has already been answered")
  | .endSent =>
      .error (refusal illegalStateCondition "illegalState"
        "a session that has ended cannot send a begin")
  | .endRcvd =>
      .error (refusal illegalStateCondition "illegalState"
        "a session that has received its peer's end cannot send a begin")
  checkUint "next-outgoing-id" nextOutgoingId
  checkUint "incoming-window" incomingWindow
  checkUint "outgoing-window" outgoingWindow
  let body ← beginBody nextOutgoingId incomingWindow outgoingWindow
  let octets ← octetsOf (frameOf session body)
  return ({ session with phase := .beginSent },
    [Effect.octets octets, Effect.notification .begun])

/-- The end operation: one end from a begun, mapped, or peer-ended session, otherwise
the illegal-state refusal. A local end from `mapped` moves to `endSent` and retains the
incoming mapping, because the peer's end may still arrive on it; from `endRcvd` it
completes the lifecycle in `unmapped`, with no mapping left. Ending a session that has
not begun or has already ended writes nothing. -/
private def endSession (session : SessionImpl) :
    Except Refusal (SessionImpl × List (Effect Notification)) := do
  match session.phase with
  | .beginSent | .mapped | .endRcvd => pure ()
  | .unmapped =>
      .error (refusal illegalStateCondition "illegalState"
        "a session that has not begun cannot end")
  | .endSent =>
      .error (refusal illegalStateCondition "illegalState"
        "a session that has ended cannot end again")
  let body ← endBody
  let octets ← octetsOf (frameOf session body)
  let completed : SessionImpl :=
    if session.phase == .endRcvd then
      { session with phase := .unmapped, incoming := none }
    else { session with phase := .endSent }
  return (completed, [Effect.octets octets, Effect.notification .ended])

/-- Dispatch one request of this layer's alphabet. -/
private def handle (session : SessionImpl) (request : Request) :
    Except Refusal (SessionImpl × List (Effect Notification)) :=
  match request with
  | .begin nextOutgoingId incomingWindow outgoingWindow =>
      beginSession session nextOutgoingId incomingWindow outgoingWindow
  | .end_ => endSession session

/-- Consume one engine event.

An application request, and an inbound buffer whose complete frame is the peer's begin
or end, are this layer's to answer. An inbound buffer carrying any other performative is
the link layer's: this module reads it only far enough to find that it is not a session
frame, and leaves the state unchanged. A transport close and a tick are not this layer's
either, because the connection owns the channel's lifetime. The function is total over
the event alphabet because the engine's input type is, and a layer that silently handled
another layer's event would be the place two readings of the same frame could diverge. -/
def step (session : Session) (event : Event Request) :
    Except Refusal (Session × List (Effect Notification)) :=
  let impl := unwrap session
  let answer : Except Refusal (SessionImpl × List (Effect Notification)) :=
    match event with
    | Event.request request => handle impl request
    | Event.octets data => receive impl data
    | Event.channelClosed | Event.tick _ => .ok (impl, [])
  match answer with
  | .ok (next, effects) => .ok (wrap next, effects)
  | .error refusal => .error refusal

end Session

end SpecAMQP.Client.Session
