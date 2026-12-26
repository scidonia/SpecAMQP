import Client.Session
import Client.Link
import Generated.Oasis.Types
import Spec.Connection
import Spec.Frame
import Spec.Protocol
import Spec.Session

/-!
# The client session's begin and end at the loopback boundary

`main` drives two requirements a downstream application relies on.

The first is the session's own lifecycle. A caller creates a session on a channel and
offers it a begin and then an end through `Client.Session.Session.step`, threading each
returned session into the next call. The caller observes `beginSent` and then `endSent`,
and a peer that decodes the *emitted* octets with `Spec.Frame.readFrame` accepts them in
order, on the channel the session was created on, reaching `beginRcvd` and then
`endRcvd`.

The second is the refusal of an illegal transition. After one begin whose frame the peer
accepted, a second begin offered to the returned session is refused: the result is an
error, its condition is the artifact's `illegal-state`, its reason class is
`illegalState`, and the session the caller still holds is `beginSent`.

The session's peer answers that begin. The peer's begin arrives on the peer's channel,
which the session records and reports as its incoming channel; the `remote-channel` that
frame claims is not consulted, because the specification's `.beginSent` receive branch
records the arriving channel instead. The peer's end closes that mapping, and is taken
only on the channel the mapping names: an end on another channel is refused with the
wire's `framing-error` condition and the session keeps its mapping. A mapped session that
ends locally first completes when the peer's end arrives, and a session the peer has
already ended completes when the caller sends its own end.

The peer is the specification's own session machine stepped with the client's frames; it
runs in memory. Nothing here reads a socket, a clock, a random source, or a file, and no
check asserts on what a mock was told: every peer observation is made on the octets the
client emitted.
-/

namespace SpecAMQP.Client.Test.Session

open SpecAMQP.Client.State (Event Effect)
open SpecAMQP.Harness (Octets)

/-- The client session a downstream caller holds. -/
abbrev ClientSession := SpecAMQP.Client.Session.Session

/-- The specification's session endpoint, used as the loopback peer. -/
abbrev PeerSession := SpecAMQP.Spec.Session.Session

/-- The refusal the client session layer reports. -/
abbrev ClientRefusal := SpecAMQP.Client.Session.Refusal

/-- The notification the client session layer emits to its application. -/
abbrev ClientNotification := SpecAMQP.Client.Session.Notification

/-- Where a client session is in its begin/end lifecycle. -/
abbrev ClientStatus := SpecAMQP.Client.Session.Status

/-- One check's outcome, reported whether it passed or not. -/
structure Finding where
  label : String
  passed : Bool
  detail : String

/-- A check that did not pass, with what was observed instead. -/
def failed (label detail : String) : Finding := { label, passed := false, detail }

/-- Record the answer a check produced: a detail on success, the observation on failure. -/
def checked (label : String) (result : Except String String) : Finding :=
  match result with
  | .ok detail => { label, passed := true, detail }
  | .error detail => { label, passed := false, detail }

/-- The lifecycle name of a client status. -/
def statusName : ClientStatus → String
  | .unmapped => "unmapped"
  | .beginSent => "beginSent"
  | .mapped => "mapped"
  | .endSent => "endSent"
  | .endRcvd => "endRcvd"

/-- Offer one request to a client session, as an application does. -/
def offer (session : ClientSession) (request : SpecAMQP.Client.Session.Request) :
    Except ClientRefusal (ClientSession × List (Effect ClientNotification)) :=
  SpecAMQP.Client.Session.Session.step session (Event.request request)

/-- The channel buffers an operation emitted, in order. -/
def emittedBytes (effects : List (Effect ClientNotification)) : List Octets :=
  effects.filterMap (fun effect =>
    match effect with
    | .octets data => some data
    | _ => none)

/-- The one channel buffer an operation emitted, which is the frame it wrote. -/
def singleFrame (effects : List (Effect ClientNotification)) : Except String Octets :=
  match emittedBytes effects with
  | [data] => .ok data
  | [] => .error "the request emitted no channel octets"
  | bytes =>
      .error s!"the request emitted {bytes.length} channel buffers, and one frame was expected"

/-- Feed one emitted buffer to the loopback peer: decode it with the frame reader, then
step the specification's session endpoint with the parsed channel, body, and payload.
The emitted buffer is one frame the session wrote, so the reader must consume all of it:
a parse that stops short leaves trailing octets the peer would never see, and the buffer
is refused as a frame boundary defect rather than accepted on its valid prefix. -/
def accept (peer : PeerSession) (octets : Octets) :
    Except String (PeerSession × SpecAMQP.Spec.Frame.Frame) := do
  let read ←
    match SpecAMQP.Spec.Frame.readFrame octets with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the frame reader refused the emitted octets: {refusal.message}"
  let frame := read.1
  let consumed := read.2
  if consumed ≠ octets.size then
    .error s!"the frame reader consumed {consumed} of the {octets.size} emitted octets, \
      leaving {octets.size - consumed} unconsumed; one complete frame was expected"
  let body ←
    match frame.body with
    | some body => .ok body
    | none => .error "the emitted frame carries no performative body"
  let next ←
    match SpecAMQP.Spec.Session.step peer false frame.channel body frame.payload with
    | .ok next => .ok next
    | .error refusal => .error s!"the peer refused the frame: {refusal.detail}"
  .ok (next, frame)

/-- The channel the caller creates its session on, and the begin values it chooses: a
locally initiated begin's three mandatory fields are the caller's flow-control policy. -/
def sessionChannel : Nat := 7
def beginNextOutgoingId : Nat := 0
def beginIncomingWindow : Nat := 5000
def beginOutgoingWindow : Nat := 5000

/-- The begin then end the caller sends, or the step that refused one of them. -/
def lifecycleSteps :
    Except String
      (ClientSession × List (Effect ClientNotification) ×
       ClientSession × List (Effect ClientNotification)) := do
  let session ←
    match SpecAMQP.Client.Session.Session.new sessionChannel with
    | .ok session => .ok session
    | .error refusal => .error s!"the caller's session was refused: {refusal.message}"
  let (begun, beginEffects) ←
    match offer session (.begin beginNextOutgoingId beginIncomingWindow beginOutgoingWindow) with
    | .ok result => .ok result
    | .error refusal => .error s!"the begin request was refused: {refusal.message}"
  let (ended, endEffects) ←
    match offer begun .end_ with
    | .ok result => .ok result
    | .error refusal => .error s!"the end request was refused: {refusal.message}"
  .ok (begun, beginEffects, ended, endEffects)

/-- The begin and end a caller sends are observed in the caller's sessions and accepted
by the peer, in order, on the caller's channel. -/
def lifecycleFindings : List Finding :=
  match lifecycleSteps with
  | .error message =>
      [failed "the caller sends a begin and then an end on its session" message]
  | .ok (begun, beginEffects, ended, endEffects) =>
      let beginAccepted := do
        let octets ← singleFrame beginEffects
        accept SpecAMQP.Spec.Session.Session.initial octets
      let peerAfterBegin :=
        match beginAccepted with
        | .ok (peer, _) => peer
        | .error _ => SpecAMQP.Spec.Session.Session.initial
      let beginFrame := beginAccepted.map (fun (_, frame) => frame)
      let endAccepted := do
        let octets ← singleFrame endEffects
        accept peerAfterBegin octets
      let endFrame := endAccepted.map (fun (_, frame) => frame)
      [ checked "the begin leaves the caller's session in beginSent"
          (if begun.status == .beginSent then .ok (statusName begun.status)
           else .error s!"the session is {statusName begun.status}"),
        checked "the end leaves the caller's session in endSent"
          (if ended.status == .endSent then .ok (statusName ended.status)
           else .error s!"the session is {statusName ended.status}"),
        checked "the begin request emits one frame buffer"
          (singleFrame beginEffects |>.map (fun octets => s!"{octets.size} octets")),
        checked "the emitted begin is a frame on the caller's channel"
          (beginFrame.bind (fun frame =>
            if frame.channel == sessionChannel then .ok s!"channel {frame.channel}"
            else .error s!"the frame carries channel {frame.channel}, and the session was \
              created on channel {sessionChannel}")),
        checked "the loopback peer accepts the begin and reaches beginRcvd"
          (beginAccepted.bind (fun (peer, _) =>
            if peer.state == .beginRcvd then .ok "BEGIN_RCVD"
            else .error s!"the peer is in {SpecAMQP.Spec.Session.State.name peer.state}")),
        checked "the end request emits one frame buffer"
          (singleFrame endEffects |>.map (fun octets => s!"{octets.size} octets")),
        checked "the emitted end is a frame on the caller's channel"
          (endFrame.bind (fun frame =>
            if frame.channel == sessionChannel then .ok s!"channel {frame.channel}"
            else .error s!"the frame carries channel {frame.channel}, and the session was \
              created on channel {sessionChannel}")),
        checked "the loopback peer accepts the end and reaches endRcvd"
          (match singleFrame endEffects with
           | .error message =>
               .error s!"no end frame reached the peer, which remains \
                 {SpecAMQP.Spec.Session.State.name peerAfterBegin.state}: {message}"
           | .ok octets =>
               (accept peerAfterBegin octets).bind (fun (peer, _) =>
                 if peer.state == .endRcvd then .ok "END_RCVD"
                 else .error s!"the peer is in \
                   {SpecAMQP.Spec.Session.State.name peer.state}")) ]

/-- A second begin offered to the already begun session is refused with the artifact's
illegal-state condition and reason class, and the caller's session stays begun. -/
def illegalTransitionFindings : List Finding :=
  match SpecAMQP.Client.Session.Session.new sessionChannel with
  | .error refusal =>
      [failed "the caller creates a session on its channel" refusal.message]
  | .ok session =>
      match offer session
          (.begin beginNextOutgoingId beginIncomingWindow beginOutgoingWindow) with
      | .error refusal =>
          [failed "the loopback peer accepts the begin and reaches beginRcvd"
             s!"the begin request was refused: {refusal.message}"]
      | .ok (begun, beginEffects) =>
          let beginAccepted := do
            let octets ← singleFrame beginEffects
            accept SpecAMQP.Spec.Session.Session.initial octets
          let second := offer begun
            (.begin beginNextOutgoingId beginIncomingWindow beginOutgoingWindow)
          [ checked "the loopback peer accepts the begin and reaches beginRcvd"
              (beginAccepted.bind (fun (peer, _) =>
                if peer.state == .beginRcvd then .ok "BEGIN_RCVD"
                else .error s!"the peer is in \
                  {SpecAMQP.Spec.Session.State.name peer.state}")),
            checked "a second begin on the begun session is refused"
              (match second with
               | .error refusal => .ok refusal.message
               | .ok _ =>
                   .error "the second begin was accepted and returned a session"),
            checked "the second begin is refused with the illegal-state condition"
              (match second with
               | .error refusal =>
                   if refusal.condition == SpecAMQP.Client.Session.illegalStateCondition then
                     .ok refusal.condition
                   else .error s!"the refusal condition is {refusal.condition}, and \
                     {SpecAMQP.Client.Session.illegalStateCondition} was expected"
               | .ok _ =>
                   .error "the second begin was accepted, so no refusal condition was reported"),
            checked "the second begin's refusal has the illegalState reason class"
              (match second with
               | .error refusal =>
                   if refusal.reasonClass == "illegalState" then .ok refusal.reasonClass
                   else .error s!"the refusal reason class is {refusal.reasonClass}, and \
                     illegalState was expected"
               | .ok _ =>
                   .error "the second begin was accepted, so no refusal reason class was \
                     reported"),
            checked "the caller's session is still beginSent after the refused begin"
              (if begun.status == .beginSent then .ok (statusName begun.status)
               else .error s!"the session is {statusName begun.status}") ]

/-! ## The link's attach and detach at the loopback boundary

A downstream caller creates a session, begins it through `Client.Session`, and hands the
returned session to `Client.Link` on every link request. What a check observes is what the
caller sees — the octets the link wrote, or the typed refusal the step returned — and the
peer is the specification's own frame writer and session machines over those actual
octets. No check reads a private helper or asserts on what a fake was told.
-/

/-- The client link a downstream caller holds. -/
abbrev ClientLink := SpecAMQP.Client.Link.Link

/-- The refusal the client link layer reports. -/
abbrev LinkRefusal := SpecAMQP.Client.Link.Refusal

/-- The notification the client link layer emits to its application. -/
abbrev LinkNotification := SpecAMQP.Client.Link.Notification

/-- The request the client link layer accepts. -/
abbrev LinkRequest := SpecAMQP.Client.Link.Request

/-- The role a link endpoint attaches as. -/
abbrev LinkRole := SpecAMQP.Client.Link.Role

/-- The initial delivery-count a sender's attach declares in these scenarios: a fresh
link has delivered nothing, and the field is the caller's to choose. -/
def linkInitialDeliveryCount : Nat := 0

/-- Offer one request to a client link, as an application does, with the session that
owns it. -/
def offerLink (session : ClientSession) (link : ClientLink) (request : LinkRequest) :
    Except LinkRefusal (ClientLink × List (Effect LinkNotification)) :=
  SpecAMQP.Client.Link.Link.step session link (Event.request request)

/-- Hand one inbound buffer to a client link, as the session's channel does. -/
def deliverLink (session : ClientSession) (link : ClientLink) (octets : Octets) :
    Except LinkRefusal (ClientLink × List (Effect LinkNotification)) :=
  SpecAMQP.Client.Link.Link.step session link (Event.octets octets)

/-- The channel buffers a link operation emitted, in order. -/
def linkEmittedBytes (effects : List (Effect LinkNotification)) : List Octets :=
  effects.filterMap (fun effect =>
    match effect with
    | .octets data => some data
    | _ => none)

/-- The one channel buffer a link operation emitted, which is the frame it wrote. -/
def linkSingleFrame (effects : List (Effect LinkNotification)) : Except String Octets :=
  match linkEmittedBytes effects with
  | [data] => .ok data
  | [] => .error "the link request emitted no channel octets"
  | bytes =>
      .error s!"the link request emitted {bytes.length} channel buffers, and one frame \
        was expected"

/-- One condition symbol from the generated choice table, read by the type that declares
it and the choice's name rather than typed here. -/
def declaredCondition (typeName choiceName : String) : String :=
  (SpecAMQP.Spec.Connection.choiceValue? typeName choiceName).getD
    s!"the declared surface names no {choiceName} choice of {typeName}"

/-- The `session-error` choice the artifact names `handle-in-use`. -/
def handleInUseCondition : String := declaredCondition "session-error" "handle-in-use"

/-- The `session-error` choice the artifact names `unattached-handle`. -/
def unattachedHandleCondition : String :=
  declaredCondition "session-error" "unattached-handle"

/-- The `connection-error` choice the artifact names `framing-error`. -/
def framingErrorCondition : String := declaredCondition "connection-error" "framing-error"

/-- The descriptor a declared performative's body starts with, resolved by the type's
declared name from the generated types table. -/
def descriptorOf (typeName : String) : Except String SpecAMQP.Spec.Codec.Value :=
  match SpecAMQP.Generated.Oasis.types.find? (fun entry => entry.name == typeName) with
  | none => .error s!"the declared surface has no type named {typeName}"
  | some entry =>
      match entry.descriptor with
      | none => .error s!"the declared surface gives {typeName} no descriptor"
      | some descriptor =>
          .ok (.ulong (descriptor.domain * 2 ^ 32 + descriptor.code))

/-- A described performative body built from field values, in wire order. -/
def performativeBody (typeName : String) (items : List SpecAMQP.Spec.Codec.Value) :
    Except String SpecAMQP.Spec.Codec.Value := do
  let descriptor ← descriptorOf typeName
  .ok (.described descriptor (.list items))

/-- One frame on a channel, as this endpoint's peer writes it: no extended header, an
AMQP type, and the performative as the body. -/
def frameOn (channel : Nat) (body : SpecAMQP.Spec.Codec.Value) :
    SpecAMQP.Spec.Frame.Frame :=
  { doff := 2
    frameType := .amqp
    channel := channel
    extended := #[]
    body := some body
    payload := #[] }

/-- The octets the frame writer produces for a peer's frame, which are the bytes the
client receives. -/
def peerOctets (channel : Nat) (body : SpecAMQP.Spec.Codec.Value) : Except String Octets :=
  match SpecAMQP.Spec.Frame.writeFrame (frameOn channel body) with
  | .ok octets => .ok octets
  | .error refusal => .error s!"the peer could not write its frame: {refusal.message}"

/-- The octets the frame writer produces for a frame a check expects. -/
def writtenOctets (frame : SpecAMQP.Spec.Frame.Frame) : Except String Octets :=
  match SpecAMQP.Spec.Frame.writeFrame frame with
  | .ok octets => .ok octets
  | .error refusal => .error s!"the frame writer refused the expected frame: {refusal.message}"

/-- Read one complete frame from a buffer, refusing a parse that leaves octets behind:
a valid prefix with trailing bytes is not the one frame the operation wrote. -/
def readOneFrame (octets : Octets) : Except String SpecAMQP.Spec.Frame.Frame := do
  let (frame, consumed) ←
    match SpecAMQP.Spec.Frame.readFrame octets with
    | .ok result => .ok result
    | .error refusal => .error s!"the frame reader refused the octets: {refusal.message}"
  if consumed ≠ octets.size then
    .error s!"the frame reader consumed {consumed} of the {octets.size} octets, leaving \
      {octets.size - consumed} unconsumed; one complete frame was expected"
  .ok frame

/-- The performative name a frame's body declares. -/
def performativeName (frame : SpecAMQP.Spec.Frame.Frame) : Except String String :=
  match frame.body with
  | none => .error "the frame carries no performative body"
  | some (.described descriptor _) =>
      match SpecAMQP.Spec.Frame.typeOfDescriptor descriptor with
      | some declaration => .ok declaration.name
      | none => .error "the frame body's descriptor names no declared type"
  | some _ => .error "the frame body is not a described value"

/-- One field of a frame's performative body, by the generated field table's name. -/
def fieldOfFrame (frame : SpecAMQP.Spec.Frame.Frame) (typeName fieldName : String) :
    Except String SpecAMQP.Spec.Codec.Value :=
  match frame.body with
  | none => .error s!"the {typeName} frame carries no performative body"
  | some body =>
      match SpecAMQP.Spec.Connection.fieldValue typeName fieldName body with
      | some value => .ok value
      | none => .error s!"the {typeName} frame carries no {fieldName} field"

/-- One integer field of a frame's performative body. -/
def parsedNat (frame : SpecAMQP.Spec.Frame.Frame) (typeName fieldName : String) :
    Except String Nat :=
  (fieldOfFrame frame typeName fieldName).bind (fun value =>
    match SpecAMQP.Spec.Connection.valueNat value with
    | some number => .ok number
    | none => .error s!"the {typeName} frame's {fieldName} field is not an integer")

/-- One boolean field of a frame's performative body. -/
def parsedBool (frame : SpecAMQP.Spec.Frame.Frame) (typeName fieldName : String) :
    Except String Bool :=
  (fieldOfFrame frame typeName fieldName).bind (fun value =>
    match value with
    | .boolean bit => .ok bit
    | _ => .error s!"the {typeName} frame's {fieldName} field is not a boolean")

/-- One string field of a frame's performative body. -/
def parsedString (frame : SpecAMQP.Spec.Frame.Frame) (typeName fieldName : String) :
    Except String String :=
  (fieldOfFrame frame typeName fieldName).bind (fun value =>
    match value with
    | .string text => .ok text
    | _ => .error s!"the {typeName} frame's {fieldName} field is not a string")

/-- The `role` field's boolean for a link endpoint, read from the generated choice table
rather than typed: `sender` and `receiver` are the two choices the declared type names. -/
def roleBool (role : LinkRole) : Bool :=
  match role with
  | .sender =>
      (SpecAMQP.Spec.Connection.choiceValue? "role" "sender").getD "false" == "true"
  | .receiver =>
      (SpecAMQP.Spec.Connection.choiceValue? "role" "receiver").getD "true" == "true"

/-- The `role` field a peer's attach carries for a link endpoint. -/
def roleField (role : LinkRole) : SpecAMQP.Spec.Codec.Value := .boolean (roleBool role)

/-- The frame a check expects is the performative it names on the channel it names. -/
def frameShape (frame : SpecAMQP.Spec.Frame.Frame) (expectedType : String)
    (expectedChannel : Nat) : Except String String := do
  let name ← performativeName frame
  if name ≠ expectedType then
    .error s!"the frame carries {name}, and {expectedType} was expected"
  else if frame.channel ≠ expectedChannel then
    .error s!"the frame carries channel {frame.channel}, and {expectedChannel} was expected"
  else .ok s!"{name} on channel {frame.channel}"

/-- The emitted octets of one operation are exactly the octets `Spec.Frame.writeFrame`
produces for the frame the operation's inputs describe. -/
def writerMatches (expected : SpecAMQP.Spec.Frame.Frame) (emitted : Octets) :
    Except String String := do
  let written ← writtenOctets expected
  if written == emitted then .ok s!"{written.size} octets"
  else
    .error s!"the emitted buffer is {emitted.size} octets, and the frame writer produces \
      {written.size} for the expected frame"

/-- The findings a caller makes about a link request it expects to be refused: the
refusal, the condition and reason class it names, and the absence of emitted effects. -/
def refusalFindings (label condition : String)
    (result : Except LinkRefusal (ClientLink × List (Effect LinkNotification))) :
    List Finding :=
  [ checked s!"{label} is refused"
      (match result with
       | .error refusal => .ok refusal.message
       | .ok _ => .error s!"{label} was accepted"),
    checked s!"{label} is refused with the {condition} condition"
      (match result with
       | .error refusal =>
           if refusal.condition == condition then .ok refusal.condition
           else .error s!"the refusal condition is {refusal.condition}, and {condition} \
             was expected"
       | .ok _ => .error "the request was accepted, so no refusal condition was reported"),
    checked s!"{label} is refused with the illegalState reason class"
      (match result with
       | .error refusal =>
           if refusal.reasonClass == "illegalState" then .ok refusal.reasonClass
           else .error s!"the refusal reason class is {refusal.reasonClass}, and \
             illegalState was expected"
       | .ok _ =>
           .error "the request was accepted, so no refusal reason class was reported"),
    checked s!"{label} emits no channel octets"
      (match result with
       | .error _ => .ok "no effects"
       | .ok (_, effects) =>
           if effects.isEmpty then
             .error "the request was accepted, and a refusal was expected"
           else
             .error s!"{linkEmittedBytes effects |>.length} channel buffer(s) were emitted") ]

/-- The finding a caller makes about a refusal that the wire classifies without closing
the connection: the refusal reports that the frame's channel stays open. -/
def nonClosingRefusalFindings (label : String)
    (result : Except LinkRefusal (ClientLink × List (Effect LinkNotification))) :
    List Finding :=
  [ checked s!"{label} does not close the channel"
      (match result with
       | .error refusal =>
           if refusal.closesChannel then
             .error "the refusal reports that the channel closes, and a refusal at this \
               boundary leaves it open"
           else .ok "the refusal reports no connection close"
       | .ok _ => .error "the frame was accepted, so no refusal was reported") ]

/-! ### A link's attach and its detach name the same handle -/

/-- The channel the caller creates its session on, and the link it drives. -/
def linkChannel : Nat := 11
def linkName : String := "orders"

/-- What the caller holds after its attach and after its detach, and the frames the
loopback peer decoded in between. -/
structure LinkRoundTrip where
  attachFrame : SpecAMQP.Spec.Frame.Frame
  detachFrame : SpecAMQP.Spec.Frame.Frame
  namesAfterAttach : List String
  namesAfterDetach : List String
  peer : PeerSession

/-- Begin a session, attach a link on it, then detach that link, with the loopback peer
decoding the actual begin, attach and detach octets the caller's session and link
emitted. -/
def linkRoundTrip (channel : Nat) (name : String) : Except String LinkRoundTrip := do
  let session ←
    match SpecAMQP.Client.Session.Session.new channel with
    | .ok session => .ok session
    | .error refusal => .error s!"the caller's session was refused: {refusal.message}"
  let (begun, beginEffects) ←
    match offer session (.begin beginNextOutgoingId beginIncomingWindow beginOutgoingWindow) with
    | .ok result => .ok result
    | .error refusal => .error s!"the begin request was refused: {refusal.message}"
  let beginOctets ← singleFrame beginEffects
  let (peer, _) ← accept SpecAMQP.Spec.Session.Session.initial beginOctets
  let link := SpecAMQP.Client.Link.Link.new begun
  let (attached, attachEffects) ←
    match offerLink begun link (.attach name .receiver linkInitialDeliveryCount) with
    | .ok result => .ok result
    | .error refusal => .error s!"the attach request was refused: {refusal.message}"
  let attachOctets ← linkSingleFrame attachEffects
  let (peerAfterAttach, attachFrame) ← accept peer attachOctets
  let (detached, detachEffects) ←
    match offerLink begun attached (.detach name) with
    | .ok result => .ok result
    | .error refusal => .error s!"the detach request was refused: {refusal.message}"
  let detachOctets ← linkSingleFrame detachEffects
  let (peerAfterDetach, detachFrame) ← accept peerAfterAttach detachOctets
  .ok { attachFrame, detachFrame,
        namesAfterAttach := SpecAMQP.Client.Link.Link.localNames attached,
        namesAfterDetach := SpecAMQP.Client.Link.Link.localNames detached,
        peer := peerAfterDetach }

/-- A link the caller attaches and then detaches by name: the peer accepts both frames,
and the detach carries the handle the attach allocated. -/
def linkRoundTripFindings : List Finding :=
  match linkRoundTrip linkChannel linkName with
  | .error message =>
      [failed "the caller attaches and then detaches a link on its begun session" message]
  | .ok trip =>
      [ checked "the attach leaves the link attached under the caller's name"
          (if trip.namesAfterAttach == [linkName] then .ok linkName
           else
             .error s!"the link names {trip.namesAfterAttach.length} entries, and the \
               caller's one name was expected"),
        checked "the detach leaves the link detached"
          (if trip.namesAfterDetach == [] then .ok "no names"
           else
             .error s!"the link still names {trip.namesAfterDetach.length} entries after \
               its detach"),
        checked "the loopback peer accepts the attach and the detach"
          (if trip.peer.state == .beginRcvd then .ok "the peer is in BEGIN_RCVD"
           else
             .error s!"the peer is in \
               {SpecAMQP.Spec.Session.State.name trip.peer.state}"),
        checked "the detach names the handle the link's attach allocated"
          (match parsedNat trip.attachFrame "attach" "handle",
                 parsedNat trip.detachFrame "detach" "handle" with
           | .ok attachHandle, .ok detachHandle =>
               if detachHandle == attachHandle then .ok s!"handle {detachHandle}"
               else
                 .error s!"the attach names handle {attachHandle}, and the detach names \
                   handle {detachHandle}"
           | .error message, _ => .error message
           | _, .error message => .error message) ]

/-! ### A reused live remote handle is a handle-in-use refusal -/

/-- The channel the session is on, the live remote handle the peer reuses, and the two
names it sends. -/
def remoteChannel : Nat := 12
def remoteHandle : Nat := 3
def firstRemoteName : String := "remote-a"
def secondRemoteName : String := "remote-b"

/-- The specification's peer session on a channel, begun as the receiving side: the state
a peer attach reaches this endpoint from. -/
def peerSessionOn (channel : Nat) : SpecAMQP.Spec.WidenedSession :=
  let begun := SpecAMQP.Spec.Session.Session.atState .beginRcvd
  SpecAMQP.Spec.Protocol.sessionOf { begun with incoming := some channel }

/-- A peer attach body for a receiver endpoint. -/
def peerAttachBody (name : String) (handle : Nat) : Except String SpecAMQP.Spec.Codec.Value :=
  performativeBody "attach"
    [.string name, .uint handle, roleField .receiver]

/-- A peer detach body for a handle. -/
def peerDetachBody (handle : Nat) : Except String SpecAMQP.Spec.Codec.Value :=
  performativeBody "detach" [.uint handle]

/-- Begin a session through the caller boundary, as each scenario below starts. -/
def begunSession (channel : Nat) : Except String ClientSession := do
  let session ←
    match SpecAMQP.Client.Session.Session.new channel with
    | .ok session => .ok session
    | .error refusal => .error s!"the caller's session was refused: {refusal.message}"
  let (begun, _) ←
    match offer session (.begin beginNextOutgoingId beginIncomingWindow beginOutgoingWindow) with
    | .ok result => .ok result
    | .error refusal => .error s!"the begin request was refused: {refusal.message}"
  .ok begun

/-- A peer begin body: the `remote-channel` it claims, then the three mandatory fields in
their declared order. -/
def peerBeginBody (remoteChannel : Nat) :
    Except String SpecAMQP.Spec.Codec.Value :=
  performativeBody "begin"
    [.ushort remoteChannel, .uint beginNextOutgoingId, .uint beginIncomingWindow,
     .uint beginOutgoingWindow]

/-- A peer end body: no mandatory field, and the optional error omitted. -/
def peerEndBody : Except String SpecAMQP.Spec.Codec.Value :=
  performativeBody "end" []

/-- Hand one inbound buffer to a client session, as its channel does. -/
def deliverToSession (session : ClientSession) (octets : Octets) :
    Except ClientRefusal (ClientSession × List (Effect ClientNotification)) :=
  SpecAMQP.Client.Session.Session.step session (Event.octets octets)

/-- Begin a session on `channel` and hand it the peer's begin on `peerChannel`, which maps
that channel as the session's incoming channel. The returned frame is the peer begin the
caller parsed, so a check binds the mapping to the channel the frame carries. -/
def mappedCallerSession (channel peerChannel claimedRemote : Nat) :
    Except String (ClientSession × SpecAMQP.Spec.Frame.Frame) := do
  let begun ← begunSession channel
  let body ← peerBeginBody claimedRemote
  let octets ← peerOctets peerChannel body
  let frame ← readOneFrame octets
  let (mapped, _) ←
    match deliverToSession begun octets with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the client refused the peer begin that maps the session: {refusal.message}"
  .ok (mapped, frame)

/-- The link the caller holds after a step: a refused step returns no link, so the caller
still holds the one it passed in. -/
def retainedLink (prior : ClientLink)
    (result : Except LinkRefusal (ClientLink × List (Effect LinkNotification))) : ClientLink :=
  match result with
  | .ok (link, _) => link
  | .error _ => prior

/-- A peer begin maps the caller's session on the channel it arrives on; the peer then
sends one attach and reuses that live handle under another name. The specification's own
peer refuses the reuse with handle-in-use, and the client must refuse it the same way and
keep the link it already holds. -/
def remoteHandleReuseSteps : Except String (List Finding) := do
  let (mapped, peerBeginFrame) ←
    mappedCallerSession remoteChannel remoteChannel remoteChannel
  let link := SpecAMQP.Client.Link.Link.new mapped
  let firstBody ← peerAttachBody firstRemoteName remoteHandle
  let firstOctets ← peerOctets remoteChannel firstBody
  let firstFrame ← readOneFrame firstOctets
  let firstHandle ← parsedNat firstFrame "attach" "handle"
  let secondBody ← peerAttachBody secondRemoteName remoteHandle
  let secondOctets ← peerOctets remoteChannel secondBody
  let secondFrame ← readOneFrame secondOctets
  let secondHandle ← parsedNat secondFrame "attach" "handle"
  let peerAfterFirst ←
    match SpecAMQP.Spec.Protocol.step (peerSessionOn remoteChannel) false remoteChannel
        firstBody #[] with
    | .ok peer => .ok peer
    | .error refusal =>
        .error s!"the specification's peer refused the first remote attach: {refusal.detail}"
  let (accepted, acceptedEffects) ←
    match deliverLink mapped link firstOctets with
    | .ok result => .ok result
    | .error refusal => .error s!"the client refused the first remote attach: {refusal.message}"
  let peerRefusal :=
    match SpecAMQP.Spec.Protocol.step peerAfterFirst false remoteChannel secondBody #[] with
    | .error refusal => some refusal.condition
    | .ok _ => none
  let duplicate := deliverLink mapped accepted secondOctets
  let held := retainedLink accepted duplicate
  .ok
    [ checked "the peer begin's parsed channel is the channel the caller's session maps"
        (match SpecAMQP.Client.Session.Session.incomingChannel mapped with
         | some mappedChannel =>
             if mappedChannel == peerBeginFrame.channel &&
                 peerBeginFrame.channel == remoteChannel then
               .ok s!"channel {mappedChannel}"
             else
               .error s!"the session maps channel {mappedChannel}, and the peer begin \
                 carries channel {peerBeginFrame.channel} on local channel {remoteChannel}"
         | none => .error "the peer begin was not mapped"),
      checked "the caller's session is mapped after the peer begin"
        (if mapped.status == .mapped then .ok (statusName mapped.status)
         else .error s!"the session is {statusName mapped.status}"),
      checked "the reused handle is the handle the first remote attach carries"
        (if firstHandle == remoteHandle && secondHandle == firstHandle then
           .ok s!"handle {firstHandle}"
         else
           .error s!"the first attach names handle {firstHandle}, the second names handle \
             {secondHandle}, and {remoteHandle} was sent for both"),
      checked "the specification's peer refuses the duplicate attach with handle-in-use"
        (match peerRefusal with
         | some condition =>
             if condition == handleInUseCondition then .ok condition
             else .error s!"the peer's refusal condition is {condition}"
         | none => .error "the specification's peer accepted the duplicate attach"),
      checked "the client accepts the first remote attach under the peer's name"
        (if SpecAMQP.Client.Link.Link.peerNames accepted == [firstRemoteName] then
           .ok firstRemoteName
         else
           .error s!"the link names \
             {SpecAMQP.Client.Link.Link.peerNames accepted |>.length} peer link(s)"),
      checked "the accepted remote attach emits no application effects"
        (if acceptedEffects.isEmpty then .ok "no effects"
         else .error s!"{acceptedEffects.length} effect(s) were emitted"),
      checked "a second attach reusing a live remote handle is refused"
        (match duplicate with
         | .error refusal => .ok refusal.message
         | .ok _ => .error "the duplicate attach was accepted"),
      checked "the duplicate attach is refused with the handle-in-use condition"
        (match duplicate with
         | .error refusal =>
             if refusal.condition == handleInUseCondition then .ok refusal.condition
             else
               .error s!"the refusal condition is {refusal.condition}, and \
                 {handleInUseCondition} was expected"
         | .ok _ =>
             .error "the duplicate attach was accepted, so no refusal condition was reported"),
      checked "the duplicate attach's refusal has the illegalState reason class"
        (match duplicate with
         | .error refusal =>
             if refusal.reasonClass == "illegalState" then .ok refusal.reasonClass
             else
               .error s!"the refusal reason class is {refusal.reasonClass}, and \
                 illegalState was expected"
         | .ok _ =>
             .error "the duplicate attach was accepted, so no refusal reason class was \
               reported"),
      checked "the handle-in-use refusal reports the connection's close"
        (match duplicate with
         | .error refusal =>
             if refusal.closesChannel then .ok "closing"
             else .error "the handle-in-use refusal does not close the connection"
         | .ok _ => .error "the duplicate attach was accepted, so no consequence was reported"),
      checked "the first remote link is the link the caller still holds"
        (if SpecAMQP.Client.Link.Link.peerNames held == [firstRemoteName] then
           .ok firstRemoteName
         else
           .error s!"the caller's table names \
             {SpecAMQP.Client.Link.Link.peerNames held |>.length} peer link(s), and the \
             first remote link was expected alone") ]

/-! ### A detach of a link that is not attached is refused -/

/-- The channel the session is on, the link it attaches, and the name it detaches
without attaching. -/
def detachChannel : Nat := 13
def keptName : String := "kept"
def absentName : String := "absent"

/-- A valid attach proves the detector sees emitted octets; a detach of a name that is
not attached is then refused as an unattached handle and writes nothing. -/
def unattachedDetachSteps : Except String (List Finding) := do
  let session ←
    match SpecAMQP.Client.Session.Session.new detachChannel with
    | .ok session => .ok session
    | .error refusal => .error s!"the caller's session was refused: {refusal.message}"
  let (begun, _) ←
    match offer session (.begin beginNextOutgoingId beginIncomingWindow beginOutgoingWindow) with
    | .ok result => .ok result
    | .error refusal => .error s!"the begin request was refused: {refusal.message}"
  let link := SpecAMQP.Client.Link.Link.new begun
  let (attached, attachEffects) ←
    match offerLink begun link (.attach keptName .receiver linkInitialDeliveryCount) with
    | .ok result => .ok result
    | .error refusal => .error s!"the attach request was refused: {refusal.message}"
  let missing := offerLink begun attached (.detach absentName)
  .ok
    ([ checked "the attach before the refused detach emits one frame buffer"
         (match linkSingleFrame attachEffects with
          | .ok octets =>
              if octets.size > 0 then .ok s!"{octets.size} octets"
              else .error "the emitted frame buffer is empty"
          | .error message => .error message),
       checked "the caller's link is attached before the refused detach"
         (if SpecAMQP.Client.Link.Link.localNames attached == [keptName] then .ok keptName
          else
            .error s!"the link names \
              {SpecAMQP.Client.Link.Link.localNames attached |>.length} entries") ]
     ++ refusalFindings "the detach of a name that is not attached"
          unattachedHandleCondition missing)

/-! ### Every emission is the frame writer's octets for that frame -/

/-- The channel the session is on and the link the caller drives. -/
def emissionChannel : Nat := 14
def emissionName : String := "flow"

/-- The four performatives a caller emits, each bound to the frame it claims to be and to
the octets `Spec.Frame.writeFrame` produces for that frame. -/
def emissionAgreementSteps : Except String (List Finding) := do
  let session ←
    match SpecAMQP.Client.Session.Session.new emissionChannel with
    | .ok session => .ok session
    | .error refusal => .error s!"the caller's session was refused: {refusal.message}"
  let (begun, beginEffects) ←
    match offer session (.begin beginNextOutgoingId beginIncomingWindow beginOutgoingWindow) with
    | .ok result => .ok result
    | .error refusal => .error s!"the begin request was refused: {refusal.message}"
  let beginOctets ← singleFrame beginEffects
  let beginFrame ← readOneFrame beginOctets
  let beginBody ← performativeBody "begin"
    [.null, .uint beginNextOutgoingId, .uint beginIncomingWindow, .uint beginOutgoingWindow]
  let link := SpecAMQP.Client.Link.Link.new begun
  let (attached, attachEffects) ←
    match offerLink begun link (.attach emissionName .sender linkInitialDeliveryCount) with
    | .ok result => .ok result
    | .error refusal => .error s!"the attach request was refused: {refusal.message}"
  let attachOctets ← linkSingleFrame attachEffects
  let attachFrame ← readOneFrame attachOctets
  let attachHandle ← parsedNat attachFrame "attach" "handle"
  let attachBody ← performativeBody "attach"
    [.string emissionName, .uint attachHandle, roleField .sender,
     .null, .null, .null, .null, .null, .null, .uint linkInitialDeliveryCount]
  let (_, detachEffects) ←
    match offerLink begun attached (.detach emissionName) with
    | .ok result => .ok result
    | .error refusal => .error s!"the detach request was refused: {refusal.message}"
  let detachOctets ← linkSingleFrame detachEffects
  let detachFrame ← readOneFrame detachOctets
  let detachHandle ← parsedNat detachFrame "detach" "handle"
  let detachBody ← performativeBody "detach" [.uint detachHandle]
  let (_, endEffects) ←
    match offer begun .end_ with
    | .ok result => .ok result
    | .error refusal => .error s!"the end request was refused: {refusal.message}"
  let endOctets ← singleFrame endEffects
  let endFrame ← readOneFrame endOctets
  let endBody ← performativeBody "end" []
  .ok
    [ checked "the begin's octets are the frame writer's octets for that begin"
        (writerMatches (frameOn emissionChannel beginBody) beginOctets),
      checked "the emitted begin is the begin performative on the caller's channel"
        (frameShape beginFrame "begin" emissionChannel),
      checked "the attach's octets are the frame writer's octets for that attach"
        (writerMatches (frameOn emissionChannel attachBody) attachOctets),
      checked "the emitted attach is the attach performative on the caller's channel"
        (frameShape attachFrame "attach" emissionChannel),
      checked "the emitted attach carries the caller's link name"
        (match fieldOfFrame attachFrame "attach" "name" with
         | .ok (.string text) =>
             if text == emissionName then .ok text
             else .error s!"the attach names {text}, and {emissionName} was expected"
         | .ok _ => .error "the attach's name field is not a string"
         | .error message => .error message),
      checked "the emitted attach declares the caller's sender role"
        (do
          let bit ← parsedBool attachFrame "attach" "role"
          if bit == roleBool .sender then .ok "sender"
          else .error s!"the attach's role bit is {bit}, and the sender bit was expected"),
      checked "the detach's octets are the frame writer's octets for that detach"
        (writerMatches (frameOn emissionChannel detachBody) detachOctets),
      checked "the emitted detach is the detach performative on the caller's channel"
        (frameShape detachFrame "detach" emissionChannel),
      checked "the emitted detach names the handle the attach allocated"
        (if detachHandle == attachHandle then .ok s!"handle {detachHandle}"
         else
           .error s!"the attach names handle {attachHandle}, and the detach names handle \
             {detachHandle}"),
      checked "the end's octets are the frame writer's octets for that end"
        (writerMatches (frameOn emissionChannel endBody) endOctets),
      checked "the emitted end is the end performative on the caller's channel"
        (frameShape endFrame "end" emissionChannel) ]

/-! ### Link requests require the owning session's current state -/

/-- The channel the session is on, the channel its peer speaks on, the channel its second
session uses, and the names the caller attaches before and after its begin, in its mapped
session, and after its ends. -/
def lifecycleChannel : Nat := 15
def lifecyclePeerChannel : Nat := 20
def otherChannel : Nat := 19
def earlyName : String := "early"
/-- A link name the caller asks to detach while its session has not begun. The detach is
refused for the session's state, so whether any link ever held this name is beside the
point: the request is offered before the table is consulted. -/
def earlyDetachName : String := "pending"
def startedName : String := "started"
def mappedName : String := "mapped"
def lateName : String := "late"
def elsewhereName : String := "elsewhere"

/-- An attach and a detach while unmapped are refused; the begun session's attach works;
a peer begin maps the session and the same link attaches and detaches while mapped; after
the local end and after a peer end the requests are refused; and a session on another
channel is refused with the link's own session. -/
def sessionStateSteps : Except String (List Finding) := do
  let session ←
    match SpecAMQP.Client.Session.Session.new lifecycleChannel with
    | .ok session => .ok session
    | .error refusal => .error s!"the caller's session was refused: {refusal.message}"
  let link := SpecAMQP.Client.Link.Link.new session
  let early := offerLink session link (.attach earlyName .receiver linkInitialDeliveryCount)
  let earlyDetach := offerLink session link (.detach earlyDetachName)
  let (begun, _) ←
    match offer session (.begin beginNextOutgoingId beginIncomingWindow beginOutgoingWindow) with
    | .ok result => .ok result
    | .error refusal => .error s!"the begin request was refused: {refusal.message}"
  let (begunLink, startedEffects) ←
    match offerLink begun link (.attach startedName .receiver linkInitialDeliveryCount) with
    | .ok result => .ok result
    | .error refusal => .error s!"the begun session's attach was refused: {refusal.message}"
  let peerBeginMapping ← peerBeginBody lifecycleChannel
  let peerBeginOctets ← peerOctets lifecyclePeerChannel peerBeginMapping
  let (mapped, _) ←
    match deliverToSession begun peerBeginOctets with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the client refused the peer begin that maps the session: {refusal.message}"
  let mappedAttach :=
    offerLink mapped begunLink (.attach mappedName .receiver linkInitialDeliveryCount)
  let afterMappedAttach := retainedLink begunLink mappedAttach
  let mappedDetach := offerLink mapped afterMappedAttach (.detach startedName)
  let afterMappedDetach := retainedLink afterMappedAttach mappedDetach
  let (ended, _) ←
    match offer mapped .end_ with
    | .ok result => .ok result
    | .error refusal => .error s!"the mapped session's end was refused: {refusal.message}"
  let lateAttach :=
    offerLink ended afterMappedDetach (.attach lateName .receiver linkInitialDeliveryCount)
  let lateDetach := offerLink ended afterMappedDetach (.detach mappedName)
  let second ← begunSession lifecycleChannel
  let peerBeginMapping2 ← peerBeginBody lifecycleChannel
  let peerBeginOctets2 ← peerOctets lifecyclePeerChannel peerBeginMapping2
  let (secondMapped, _) ←
    match deliverToSession second peerBeginOctets2 with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the client refused the second peer begin: {refusal.message}"
  let peerEnd ← peerEndBody
  let peerEndOctets ← peerOctets lifecyclePeerChannel peerEnd
  let (arrived, _) ←
    match deliverToSession secondMapped peerEndOctets with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the client refused the peer end on the mapped channel: {refusal.message}"
  let endRcvdLink := SpecAMQP.Client.Link.Link.new arrived
  let endAttach :=
    offerLink arrived endRcvdLink (.attach lateName .receiver linkInitialDeliveryCount)
  let endDetach := offerLink arrived endRcvdLink (.detach mappedName)
  let otherSession ←
    match SpecAMQP.Client.Session.Session.new otherChannel with
    | .ok session => .ok session
    | .error refusal => .error s!"the caller's second session was refused: {refusal.message}"
  let (otherBegun, _) ←
    match offer otherSession
        (.begin beginNextOutgoingId beginIncomingWindow beginOutgoingWindow) with
    | .ok result => .ok result
    | .error refusal => .error s!"the second begin request was refused: {refusal.message}"
  let foreign :=
    offerLink otherBegun afterMappedDetach
      (.attach elsewhereName .receiver linkInitialDeliveryCount)
  .ok
    (refusalFindings "the attach supplied with a session that has not begun"
        SpecAMQP.Client.Session.illegalStateCondition early
     ++
     refusalFindings "the detach supplied with a session that has not begun"
        SpecAMQP.Client.Session.illegalStateCondition earlyDetach
     ++
     [ checked "the begun session's attach emits one frame buffer"
         (match linkSingleFrame startedEffects with
          | .ok octets =>
              if octets.size > 0 then .ok s!"{octets.size} octets"
              else .error "the emitted frame buffer is empty"
          | .error message => .error message),
       checked "the begun session's attach leaves the link attached under the caller's name"
         (if SpecAMQP.Client.Link.Link.localNames begunLink == [startedName] then .ok startedName
          else
            .error s!"the link names \
              {SpecAMQP.Client.Link.Link.localNames begunLink |>.length} entries"),
       checked "the peer begin moves the caller's session to mapped"
         (if mapped.status == .mapped then .ok (statusName mapped.status)
          else .error s!"the session is {statusName mapped.status}"),
       checked "the peer begin maps the channel the peer speaks on"
         (if SpecAMQP.Client.Session.Session.incomingChannel mapped ==
             some lifecyclePeerChannel then
            .ok s!"channel {lifecyclePeerChannel}"
          else
            .error s!"the session maps \
              {repr (SpecAMQP.Client.Session.Session.incomingChannel mapped)}"),
       checked "the mapped session's attach emits one frame buffer"
         (match mappedAttach with
          | .ok (_, effects) =>
              (match linkSingleFrame effects with
               | .ok octets =>
                   if octets.size > 0 then .ok s!"{octets.size} octets"
                   else .error "the emitted frame buffer is empty"
               | .error message => .error message)
          | .error refusal =>
              .error s!"the mapped attach was refused: {refusal.condition} {refusal.message}"),
       checked "the mapped session's attach leaves both names attached"
         (if SpecAMQP.Client.Link.Link.localNames afterMappedAttach ==
             [mappedName, startedName] then
            .ok s!"{mappedName}, {startedName}"
          else
            .error s!"the link names {SpecAMQP.Client.Link.Link.localNames afterMappedAttach}"),
       checked "the mapped session's detach emits one frame buffer"
         (match mappedDetach with
          | .ok (_, effects) =>
              (match linkSingleFrame effects with
               | .ok octets =>
                   if octets.size > 0 then .ok s!"{octets.size} octets"
                   else .error "the emitted frame buffer is empty"
               | .error message => .error message)
          | .error refusal =>
              .error s!"the mapped detach was refused: {refusal.condition} {refusal.message}"),
       checked "the mapped session's detach leaves the other name attached"
         (if SpecAMQP.Client.Link.Link.localNames afterMappedDetach == [mappedName] then
            .ok mappedName
          else
            .error s!"the link names {SpecAMQP.Client.Link.Link.localNames afterMappedDetach}"),
       checked "the local end leaves the mapped session in endSent"
         (if ended.status == .endSent then .ok (statusName ended.status)
          else .error s!"the session is {statusName ended.status}") ]
     ++
     refusalFindings "the attach supplied with the session that has ended"
        SpecAMQP.Client.Session.illegalStateCondition lateAttach
     ++
     refusalFindings "the detach supplied with the session that has ended"
        SpecAMQP.Client.Session.illegalStateCondition lateDetach
     ++
     [ checked "the peer end leaves the second session in endRcvd"
         (if arrived.status == .endRcvd then .ok (statusName arrived.status)
          else .error s!"the session is {statusName arrived.status}") ]
     ++
     refusalFindings "the attach supplied with the session the peer has ended"
        SpecAMQP.Client.Session.illegalStateCondition endAttach
     ++
     refusalFindings "the detach supplied with the session the peer has ended"
        SpecAMQP.Client.Session.illegalStateCondition endDetach
     ++
     refusalFindings "the attach supplied with a session on another channel"
        SpecAMQP.Client.Session.illegalStateCondition foreign)

/-! ### A link identity is unique while attached -/

/-- The channel the session is on and the name the caller uses for both roles. -/
def identityChannel : Nat := 16
def identityName : String := "work"

/-- A duplicate active identity is refused; the same name with the opposite role is a
second identity; and name-only detach selects the newest matching entry first. -/
def identitySteps : Except String (List Finding) := do
  let session ←
    match SpecAMQP.Client.Session.Session.new identityChannel with
    | .ok session => .ok session
    | .error refusal => .error s!"the caller's session was refused: {refusal.message}"
  let (begun, beginEffects) ←
    match offer session (.begin beginNextOutgoingId beginIncomingWindow beginOutgoingWindow) with
    | .ok result => .ok result
    | .error refusal => .error s!"the begin request was refused: {refusal.message}"
  let beginOctets ← singleFrame beginEffects
  let (peerAfterBegin, _) ← accept SpecAMQP.Spec.Session.Session.initial beginOctets
  let link := SpecAMQP.Client.Link.Link.new begun
  let (senderLink, senderEffects) ←
    match offerLink begun link
        (.attach identityName .sender linkInitialDeliveryCount) with
    | .ok result => .ok result
    | .error refusal => .error s!"the sender attach was refused: {refusal.message}"
  let senderOctets ← linkSingleFrame senderEffects
  let senderFrame ← readOneFrame senderOctets
  let senderHandle ← parsedNat senderFrame "attach" "handle"
  let senderAccept := accept peerAfterBegin senderOctets
  let duplicate := offerLink begun senderLink
    (.attach identityName .sender linkInitialDeliveryCount)
  let afterDuplicate :=
    match duplicate with
    | .ok (link, _) => link
    | .error _ => senderLink
  let (bothLink, receiverEffects) ←
    match offerLink begun afterDuplicate (.attach identityName .receiver 0) with
    | .ok result => .ok result
    | .error refusal => .error s!"the opposite-role attach was refused: {refusal.message}"
  let receiverOctets ← linkSingleFrame receiverEffects
  let receiverFrame ← readOneFrame receiverOctets
  let receiverHandle ← parsedNat receiverFrame "attach" "handle"
  let secondAccept :=
    match senderAccept with
    | .ok (peerAfterSender, _) => accept peerAfterSender receiverOctets
    | .error message => .error message
  let (afterFirst, firstEffects) ←
    match offerLink begun bothLink (.detach identityName) with
    | .ok result => .ok result
    | .error refusal => .error s!"the first detach was refused: {refusal.message}"
  let firstHandle ← parsedNat (← readOneFrame (← linkSingleFrame firstEffects))
    "detach" "handle"
  let (afterSecond, secondEffects) ←
    match offerLink begun afterFirst (.detach identityName) with
    | .ok result => .ok result
    | .error refusal => .error s!"the second detach was refused: {refusal.message}"
  let secondHandle ← parsedNat (← readOneFrame (← linkSingleFrame secondEffects))
    "detach" "handle"
  .ok
    [ checked "the first attach emits one frame buffer"
        (match linkSingleFrame senderEffects with
         | .ok octets =>
             if octets.size > 0 then .ok s!"{octets.size} octets"
             else .error "the emitted frame buffer is empty"
         | .error message => .error message),
      checked "the sender attach frame binds the caller's name, sender role and handle"
        (do
          let name ← parsedString senderFrame "attach" "name"
          let bit ← parsedBool senderFrame "attach" "role"
          if name ≠ identityName then
            .error s!"the sender attach names {name}, and {identityName} was requested"
          else if bit ≠ roleBool .sender then
            .error s!"the attach's role bit is {bit}, and the sender bit was expected"
          else .ok s!"{name}, sender, handle {senderHandle}"),
      checked "a second attach with the same name and role is refused"
        (match duplicate with
         | .error refusal => .ok refusal.message
         | .ok _ => .error "the duplicate attach was accepted"),
      checked "the duplicate attach is refused with the illegalState condition"
        (match duplicate with
         | .error refusal =>
             if refusal.condition == SpecAMQP.Client.Session.illegalStateCondition then
               .ok refusal.condition
             else
               .error s!"the refusal condition is {refusal.condition}, and \
                 {SpecAMQP.Client.Session.illegalStateCondition} was expected"
         | .ok _ =>
             .error "the duplicate attach was accepted, so no refusal condition was reported"),
      checked "the duplicate attach's refusal has the illegalState reason class"
        (match duplicate with
         | .error refusal =>
             if refusal.reasonClass == "illegalState" then .ok refusal.reasonClass
             else
               .error s!"the refusal reason class is {refusal.reasonClass}, and \
                 illegalState was expected"
         | .ok _ =>
             .error "the duplicate attach was accepted, so no refusal reason class was \
               reported"),
      checked "the duplicate attach emits no channel octets"
        (match duplicate with
         | .error _ => .ok "no effects"
         | .ok (_, effects) =>
             .error s!"{linkEmittedBytes effects |>.length} channel buffer(s) were emitted"),
      checked "a same-name attach with the opposite role is accepted as a second identity"
        (if (SpecAMQP.Client.Link.Link.localNames bothLink).length == 2 then
           .ok s!"{(SpecAMQP.Client.Link.Link.localNames bothLink).length} entries"
         else
           .error s!"the link names \
             {(SpecAMQP.Client.Link.Link.localNames bothLink).length} entries"),
      checked "the receiver attach frame binds the caller's name, receiver role and handle"
        (do
          let name ← parsedString receiverFrame "attach" "name"
          let bit ← parsedBool receiverFrame "attach" "role"
          if name ≠ identityName then
            .error s!"the receiver attach names {name}, and {identityName} was requested"
          else if bit ≠ roleBool .receiver then
            .error s!"the attach's role bit is {bit}, and the receiver bit was expected"
          else .ok s!"{name}, receiver, handle {receiverHandle}"),
      checked "the two opposite-role attach frames carry distinct handles"
        (if senderHandle == receiverHandle then
           .error s!"the sender attach names handle {senderHandle}, and the receiver attach \
             names the same handle {receiverHandle}"
         else .ok s!"handles {senderHandle} and {receiverHandle}"),
      checked "the loopback peer accepts the first actual attach frame"
        (match senderAccept with
         | .ok _ => .ok s!"handle {senderHandle}"
         | .error message => .error message),
      checked "the loopback peer accepts the second actual attach frame"
        (match secondAccept with
         | .ok _ => .ok s!"handle {receiverHandle}"
         | .error message => .error message),
      checked "the first detach selects the newest attach's handle"
        (if firstHandle == receiverHandle then .ok s!"handle {firstHandle}"
         else
           .error s!"the first detach names handle {firstHandle}, and the newest attach \
             names handle {receiverHandle}"),
      checked "the second detach selects the older attach's handle"
        (if secondHandle == senderHandle then .ok s!"handle {secondHandle}"
         else
           .error s!"the second detach names handle {secondHandle}, and the older attach \
             names handle {senderHandle}"),
      checked "the link table is empty after both detaches"
        (if SpecAMQP.Client.Link.Link.localNames afterSecond == [] then .ok "no names"
         else
           .error s!"the link still names \
             {SpecAMQP.Client.Link.Link.localNames afterSecond |>.length} entries") ]

/-! ### Inbound link frames belong to the mapped peer channel, not the link's own channel -/

/-- The channel the caller's session is on, the different channel its peer speaks on, and
the name and handle the peer's attach carries. A detach naming a handle other than the
parsed one sits between the attach and the detach that names it, so the accepted table
entry is bound to the handle the attach carried rather than to its name alone. -/
def boundaryChannel : Nat := 17
def boundaryPeerChannel : Nat := 18
def boundaryPeerName : String := "remote-mapped"
def boundaryHandle : Nat := 4

/-- A peer begin on a channel other than the caller's maps that channel, and an attach on
it is accepted under the peer's name. A detach on that channel naming a distinct handle
leaves the accepted entry in place, and a detach naming the handle the attach parsed
removes exactly that entry. Both detaches are written on the mapped channel the attach
arrived on, so their parsed channels are the mapping's and not the caller's own. -/
def channelBoundarySteps : Except String (List Finding) := do
  let (mapped, peerBeginFrame) ←
    mappedCallerSession boundaryChannel boundaryPeerChannel boundaryChannel
  let link := SpecAMQP.Client.Link.Link.new mapped
  let body ← peerAttachBody boundaryPeerName boundaryHandle
  let octets ← peerOctets boundaryPeerChannel body
  let frame ← readOneFrame octets
  let handle ← parsedNat frame "attach" "handle"
  let accepted := deliverLink mapped link octets
  let acceptedLink := retainedLink link accepted
  let otherHandle := handle + 1
  let otherBody ← peerDetachBody otherHandle
  let otherOctets ← peerOctets boundaryPeerChannel otherBody
  let otherFrame ← readOneFrame otherOctets
  let otherDetachHandle ← parsedNat otherFrame "detach" "handle"
  let otherDetach := deliverLink mapped acceptedLink otherOctets
  let afterOther := retainedLink acceptedLink otherDetach
  let matchedBody ← peerDetachBody handle
  let matchedOctets ← peerOctets boundaryPeerChannel matchedBody
  let matchedFrame ← readOneFrame matchedOctets
  let matchedDetachHandle ← parsedNat matchedFrame "detach" "handle"
  let matchedDetach := deliverLink mapped afterOther matchedOctets
  let afterMatched := retainedLink afterOther matchedDetach
  .ok
    [ checked "the peer begin arrives on a channel other than the caller's own"
        (if peerBeginFrame.channel == boundaryPeerChannel &&
            boundaryPeerChannel ≠ boundaryChannel then
           .ok s!"channel {peerBeginFrame.channel}"
         else
           .error s!"the peer begin carries channel {peerBeginFrame.channel}, and channel \
             {boundaryPeerChannel} was expected for local channel {boundaryChannel}"),
      checked "the peer begin maps the channel it arrived on"
        (match SpecAMQP.Client.Session.Session.incomingChannel mapped with
         | some channel =>
             if channel == peerBeginFrame.channel then .ok s!"channel {channel}"
             else
               .error s!"the session maps channel {channel}, and the peer begin carries \
                 channel {peerBeginFrame.channel}"
         | none => .error "the peer begin was not mapped"),
      checked "an attach on the mapped incoming channel is accepted"
        (match accepted with
         | .ok _ => .ok s!"channel {boundaryPeerChannel}"
         | .error refusal =>
             .error s!"the attach on the mapped incoming channel was refused: \
               {refusal.condition} {refusal.message}"),
      checked "the accepted peer attach is in the link table under the peer's name"
        (if SpecAMQP.Client.Link.Link.peerNames acceptedLink == [boundaryPeerName] then
           .ok boundaryPeerName
         else
           .error s!"the link names \
             {SpecAMQP.Client.Link.Link.peerNames acceptedLink |>.length} peer link(s)"),
      checked "the attach and both detaches are written on the mapped incoming channel"
        (if frame.channel == boundaryPeerChannel &&
            otherFrame.channel == boundaryPeerChannel &&
            matchedFrame.channel == boundaryPeerChannel then
           .ok s!"channel {boundaryPeerChannel}"
         else
           .error s!"the attach carries channel {frame.channel}, the distinct-handle \
             detach carries channel {otherFrame.channel}, and the parsed-handle detach \
             carries channel {matchedFrame.channel}, and channel {boundaryPeerChannel} \
             was expected for all three"),
      checked "a detach with a distinct handle leaves the accepted peer link in the table"
        (match otherDetach with
         | .error refusal =>
             .error s!"the distinct-handle detach was refused: {refusal.condition} \
               {refusal.message}"
         | .ok _ =>
             if otherDetachHandle == handle then
               .error s!"the distinct-handle detach carries handle {otherDetachHandle}, the \
                 same as the attach's handle {handle}, so it does not name a distinct handle"
             else if SpecAMQP.Client.Link.Link.peerNames afterOther == [boundaryPeerName] then
               .ok s!"handle {otherDetachHandle} left {boundaryPeerName} in place"
             else
               .error s!"the distinct-handle detach carries handle {otherDetachHandle}, the \
                 attach carries handle {handle}, and the table names \
                 {SpecAMQP.Client.Link.Link.peerNames afterOther}"),
      checked "a detach with the parsed attach handle removes exactly the accepted name"
        (match matchedDetach with
         | .error refusal =>
             .error s!"the parsed-handle detach was refused: {refusal.condition} \
               {refusal.message}"
         | .ok _ =>
             if matchedDetachHandle ≠ handle then
               .error s!"the parsed-handle detach carries handle {matchedDetachHandle}, and \
                 the attach carries handle {handle}, so it does not name the attach's handle"
             else if SpecAMQP.Client.Link.Link.peerNames afterOther == [boundaryPeerName] &&
                 SpecAMQP.Client.Link.Link.peerNames afterMatched == [] then
               .ok s!"handle {matchedDetachHandle} removed {boundaryPeerName}"
             else
               .error s!"the parsed-handle detach carries handle {matchedDetachHandle}, the \
                 attach carries handle {handle}, and the table named \
                 {SpecAMQP.Client.Link.Link.peerNames afterOther} before the parsed-handle \
                 detach and {SpecAMQP.Client.Link.Link.peerNames afterMatched} after it") ]

/-! ### Inbound link events obey the session's receive permission

The session's mapping is the first gate: an inbound attach or detach is this table's to
answer only on the channel a peer begin mapped, and a session with no mapping refuses it
as a non-closing framing error before the table is consulted. Once a matching mapping
exists, the mapped and mapped-`endSent` states may receive; every refusal leaves the
effects and the peer-link table exactly as they were.
-/

/-- The channel the caller's session is on, which is also the mapped incoming channel in
the positive controls, the fresh handle a refused attach sends, and the names and handles
the positive attaches use. -/
def matrixChannel : Nat := 31
def matrixPeerChannel : Nat := matrixChannel
def matrixPeerName : String := "matrix-live"
def matrixHandle : Nat := 6
def matrixFreshName : String := "matrix-fresh"
def matrixFreshHandle : Nat := 9
def matrixSecondName : String := "matrix-second"
def matrixSecondHandle : Nat := 10
def matrixSentName : String := "matrix-sent"
def matrixSentHandle : Nat := 11
def matrixForeignName : String := "matrix-foreign"

/-- A mapped session and a link that has accepted one peer attach on the mapped channel.
The returned handle is the one the peer's attach frame carried, so the refused detach is
built from the value the frame holds rather than one typed here. -/
def primedPeerLink (name : String) (handle : Nat) :
    Except String (ClientSession × ClientLink × Nat) := do
  let (mapped, _) ← mappedCallerSession matrixChannel matrixPeerChannel matrixChannel
  let link := SpecAMQP.Client.Link.Link.new mapped
  let body ← peerAttachBody name handle
  let octets ← peerOctets matrixPeerChannel body
  let frame ← readOneFrame octets
  let parsedHandle ← parsedNat frame "attach" "handle"
  let (accepted, _) ←
    match deliverLink mapped link octets with
    | .ok result => .ok result
    | .error refusal => .error s!"the primed peer attach was refused: {refusal.message}"
  .ok (mapped, accepted, parsedHandle)

/-- The findings for one session state that holds no matching incoming mapping: a
fresh-handle attach and a live-handle detach are each refused with the wire condition and
the illegalState class, the refusals emit nothing, the fresh attach adds no table entry,
and the live handle's peer-link marker is present before and after the refused detach. -/
def receiveStateRefusalFindings (stateLabel : String) (session : ClientSession)
    (primed : ClientLink) (attachOctets detachOctets : Octets) : List Finding :=
  let attach := deliverLink session primed attachOctets
  let detach := deliverLink session primed detachOctets
  let namesBefore := SpecAMQP.Client.Link.Link.peerNames primed
  let namesAfterAttach :=
    SpecAMQP.Client.Link.Link.peerNames (retainedLink primed attach)
  let namesAfterDetach :=
    SpecAMQP.Client.Link.Link.peerNames (retainedLink primed detach)
  refusalFindings s!"{stateLabel}'s fresh-handle attach"
      SpecAMQP.Spec.Session.wireCondition attach
  ++
  [ checked s!"{stateLabel}'s fresh-handle attach leaves the peer-link table unchanged"
      (if namesAfterAttach == namesBefore then
         .ok s!"{namesBefore.length} peer link(s)"
       else
         .error s!"the attach changed the table from {namesBefore} to {namesAfterAttach}") ]
  ++
  refusalFindings s!"{stateLabel}'s live-handle detach"
      SpecAMQP.Spec.Session.wireCondition detach
  ++
  [ checked s!"{stateLabel} holds the live handle's peer link before the refused detach"
      (if namesBefore == [matrixPeerName] then .ok matrixPeerName
       else .error s!"the primed table names {namesBefore}"),
    checked s!"{stateLabel} keeps the live handle's peer link after the refused detach"
      (if namesAfterDetach == [matrixPeerName] then .ok matrixPeerName
       else
         .error s!"the detach changed the table from {namesBefore} to {namesAfterDetach}") ]

/-- A mapped session with `incomingChannel = matrixPeerChannel = matrixChannel` accepts a
peer attach and a peer detach on that channel, and the refused detach uses the live handle
the accepted attach carried. Under `.endSent` without a mapping, under `.beginSent` with
no peer begin, under `.unmapped`, and under `.endRcvd` the fresh-handle attach and the
live-handle detach are refused with `framing-error`/`illegalState`, no effects, and no
table change. A mapped `.endSent` retains its mapping and accepts both operations. Foreign
frames carry `matrixPeerChannel + 1` while the mapping names `matrixPeerChannel`, in the
mapped and mapped-`endSent` states, and are refused with the marker retained. -/
def receiveStateMatrixSteps : Except String (List Finding) := do
  let freshAttachBody ← peerAttachBody matrixFreshName matrixFreshHandle
  let freshAttachOctets ← peerOctets matrixPeerChannel freshAttachBody
  let foreignChannel := matrixPeerChannel + 1
  let foreignAttachBody ← peerAttachBody matrixForeignName matrixFreshHandle
  let foreignAttachOctets ← peerOctets foreignChannel foreignAttachBody
  let foreignFrame ← readOneFrame foreignAttachOctets
  let foreignDetachBody ← peerDetachBody matrixHandle
  let foreignDetachOctets ← peerOctets foreignChannel foreignDetachBody
  let (mapped, _) ←
    mappedCallerSession matrixChannel matrixPeerChannel matrixChannel
  let mappedLink := SpecAMQP.Client.Link.Link.new mapped
  let liveAttachBody ← peerAttachBody matrixPeerName matrixHandle
  let liveAttachOctets ← peerOctets matrixPeerChannel liveAttachBody
  let liveAttachFrame ← readOneFrame liveAttachOctets
  let liveAttachHandle ← parsedNat liveAttachFrame "attach" "handle"
  let liveAttach := deliverLink mapped mappedLink liveAttachOctets
  let attached := retainedLink mappedLink liveAttach
  let liveDetachBody ← peerDetachBody liveAttachHandle
  let liveDetachOctets ← peerOctets matrixPeerChannel liveDetachBody
  let liveDetach := deliverLink mapped attached liveDetachOctets
  let detached := retainedLink attached liveDetach
  let reattach := deliverLink mapped detached liveAttachOctets
  let primed := retainedLink detached reattach
  let (sentMapped, _) ←
    mappedCallerSession matrixChannel matrixPeerChannel matrixChannel
  let sentLink := SpecAMQP.Client.Link.Link.new sentMapped
  let sentAttachBody ← peerAttachBody matrixSentName matrixSentHandle
  let sentAttachOctets ← peerOctets matrixPeerChannel sentAttachBody
  let sentAttach := deliverLink sentMapped sentLink sentAttachOctets
  let sentAttached := retainedLink sentLink sentAttach
  let (endSentSession, _) ←
    match offer sentMapped .end_ with
    | .ok result => .ok result
    | .error refusal => .error s!"the mapped session's end was refused: {refusal.message}"
  let secondAttachBody ← peerAttachBody matrixSecondName matrixSecondHandle
  let secondAttachOctets ← peerOctets matrixPeerChannel secondAttachBody
  let secondAttach := deliverLink endSentSession sentAttached secondAttachOctets
  let secondAttached := retainedLink sentAttached secondAttach
  let secondDetachBody ← peerDetachBody matrixSecondHandle
  let secondDetachOctets ← peerOctets matrixPeerChannel secondDetachBody
  let secondDetach := deliverLink endSentSession secondAttached secondDetachOctets
  let afterSecondDetach := retainedLink secondAttached secondDetach
  let sentForeignAttach := deliverLink endSentSession afterSecondDetach foreignAttachOctets
  let sentForeignDetachBody ← peerDetachBody matrixSentHandle
  let sentForeignDetachOctets ← peerOctets foreignChannel sentForeignDetachBody
  let sentForeignDetach := deliverLink endSentSession afterSecondDetach sentForeignDetachOctets
  let (_, unmappedPrimed, unmappedHandle) ← primedPeerLink matrixPeerName matrixHandle
  let unmappedSession ←
    match SpecAMQP.Client.Session.Session.new matrixChannel with
    | .ok session => .ok session
    | .error refusal => .error s!"the caller's unmapped session was refused: {refusal.message}"
  let unmappedDetachBody ← peerDetachBody unmappedHandle
  let unmappedDetachOctets ← peerOctets matrixPeerChannel unmappedDetachBody
  let begunOnly ← begunSession matrixChannel
  let (_, begunPrimed, begunHandle) ← primedPeerLink matrixPeerName matrixHandle
  let begunDetachBody ← peerDetachBody begunHandle
  let begunDetachOctets ← peerOctets matrixPeerChannel begunDetachBody
  let (endRcvdMapped, endRcvdPrimed, endRcvdHandle) ←
    primedPeerLink matrixPeerName matrixHandle
  let peerEnd ← peerEndBody
  let peerEndOctets ← peerOctets matrixPeerChannel peerEnd
  let (endRcvdSession, _) ←
    match deliverToSession endRcvdMapped peerEndOctets with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the client refused the peer end on the mapped channel: {refusal.message}"
  let endRcvdDetachBody ← peerDetachBody endRcvdHandle
  let endRcvdDetachOctets ← peerOctets matrixPeerChannel endRcvdDetachBody
  let endedStarted ← begunSession matrixChannel
  let (endedOnly, _) ←
    match offer endedStarted .end_ with
    | .ok result => .ok result
    | .error refusal => .error s!"the begun session's end was refused: {refusal.message}"
  let (_, endedPrimed, endedHandle) ← primedPeerLink matrixPeerName matrixHandle
  let endedDetachBody ← peerDetachBody endedHandle
  let endedDetachOctets ← peerOctets matrixPeerChannel endedDetachBody
  .ok
    ([ checked "the positive session maps the caller's local channel as its incoming channel"
         (if SpecAMQP.Client.Session.Session.incomingChannel mapped == some matrixPeerChannel &&
             matrixPeerChannel == matrixChannel then
            .ok s!"channel {matrixPeerChannel}"
          else
            .error s!"the session maps \
              {repr (SpecAMQP.Client.Session.Session.incomingChannel mapped)} and the \
              peer channel is {matrixPeerChannel}"),
       checked "an attach on the mapped channel is accepted"
         (match liveAttach with
          | .ok _ => .ok matrixPeerName
          | .error refusal =>
              .error s!"the attach on the mapped channel was refused: {refusal.condition} \
                {refusal.message}"),
       checked "the accepted attach is in the peer-link table under the peer's name"
         (if SpecAMQP.Client.Link.Link.peerNames attached == [matrixPeerName] then
            .ok matrixPeerName
          else
            .error s!"the link names {SpecAMQP.Client.Link.Link.peerNames attached}"),
       checked "the accepted attach carries the parsed live handle"
         (if liveAttachHandle == matrixHandle then .ok s!"handle {liveAttachHandle}"
          else
            .error s!"the attach names handle {liveAttachHandle}, and {matrixHandle} was \
              expected"),
       checked "a detach naming the live handle is accepted on the mapped channel"
         (match liveDetach with
          | .ok _ => .ok s!"handle {liveAttachHandle}"
          | .error refusal =>
              .error s!"the live-handle detach was refused: {refusal.condition} \
                {refusal.message}"),
       checked "the accepted detach removes the peer link from the table"
         (if SpecAMQP.Client.Link.Link.peerNames detached == [] then .ok "no peer links"
          else .error s!"the link names {SpecAMQP.Client.Link.Link.peerNames detached}"),
       checked "the reattached peer link is present for the foreign-channel controls"
         (if SpecAMQP.Client.Link.Link.peerNames primed == [matrixPeerName] then
            .ok matrixPeerName
          else .error s!"the link names {SpecAMQP.Client.Link.Link.peerNames primed}"),
       checked "the foreign frame carries the channel after the mapped one"
         (if foreignFrame.channel == foreignChannel &&
             foreignChannel ≠ matrixPeerChannel &&
             SpecAMQP.Client.Session.Session.incomingChannel mapped == some matrixPeerChannel
           then
            .ok s!"frame {foreignFrame.channel}, mapped {matrixPeerChannel}"
          else
            .error s!"the foreign frame carries channel {foreignFrame.channel}, and the \
              session maps {repr (SpecAMQP.Client.Session.Session.incomingChannel mapped)}") ]
     ++
     refusalFindings "the mapped session's foreign-channel attach"
        SpecAMQP.Spec.Session.wireCondition
        (deliverLink mapped primed foreignAttachOctets)
     ++
     nonClosingRefusalFindings "the mapped session's foreign-channel attach"
        (deliverLink mapped primed foreignAttachOctets)
     ++
     [ checked "the mapped session's foreign-channel attach leaves the table unchanged"
         (if SpecAMQP.Client.Link.Link.peerNames
               (retainedLink primed (deliverLink mapped primed foreignAttachOctets)) ==
             [matrixPeerName] then
            .ok matrixPeerName
          else
            .error s!"the link names \
              {SpecAMQP.Client.Link.Link.peerNames
                (retainedLink primed (deliverLink mapped primed foreignAttachOctets))}") ]
     ++
     refusalFindings "the mapped session's foreign-channel detach"
        SpecAMQP.Spec.Session.wireCondition
        (deliverLink mapped primed foreignDetachOctets)
     ++
     nonClosingRefusalFindings "the mapped session's foreign-channel detach"
        (deliverLink mapped primed foreignDetachOctets)
     ++
     [ checked "the mapped session's foreign-channel detach keeps the live handle's marker"
         (if SpecAMQP.Client.Link.Link.peerNames
               (retainedLink primed (deliverLink mapped primed foreignDetachOctets)) ==
             [matrixPeerName] then
            .ok matrixPeerName
          else .error "the foreign-channel detach changed the peer-link table") ]
     ++
     [ checked "the mapped endSent session keeps its incoming channel"
         (if endSentSession.status == .endSent &&
             SpecAMQP.Client.Session.Session.incomingChannel endSentSession ==
               some matrixPeerChannel then
            .ok s!"endSent on channel {matrixPeerChannel}"
          else
            .error s!"the session is {statusName endSentSession.status} with mapping \
              {repr (SpecAMQP.Client.Session.Session.incomingChannel endSentSession)}"),
       checked "the mapped endSent session accepts an attach on the mapped channel"
         (match secondAttach with
          | .ok _ => .ok matrixSecondName
          | .error refusal =>
              .error s!"the endSent attach was refused: {refusal.condition} {refusal.message}"),
       checked "the endSent attach is in the table above the first peer link"
         (if SpecAMQP.Client.Link.Link.peerNames secondAttached ==
             [matrixSecondName, matrixSentName] then
            .ok s!"{matrixSecondName}, {matrixSentName}"
          else .error s!"the link names {SpecAMQP.Client.Link.Link.peerNames secondAttached}"),
       checked "the mapped endSent session accepts a detach of the live handle"
         (match secondDetach with
          | .ok _ => .ok s!"handle {matrixSecondHandle}"
          | .error refusal =>
              .error s!"the endSent detach was refused: {refusal.condition} {refusal.message}"),
       checked "the endSent detach leaves the first peer link in the table"
         (if SpecAMQP.Client.Link.Link.peerNames afterSecondDetach == [matrixSentName] then
            .ok matrixSentName
          else
            .error s!"the link names \
              {SpecAMQP.Client.Link.Link.peerNames afterSecondDetach}") ]
     ++
     refusalFindings "the mapped endSent session's foreign-channel attach"
        SpecAMQP.Spec.Session.wireCondition sentForeignAttach
     ++
     nonClosingRefusalFindings "the mapped endSent session's foreign-channel attach"
        sentForeignAttach
     ++
     [ checked "the endSent foreign-channel attach leaves the table unchanged"
         (if SpecAMQP.Client.Link.Link.peerNames
               (retainedLink afterSecondDetach sentForeignAttach) == [matrixSentName] then
            .ok matrixSentName
          else .error "the endSent foreign-channel attach changed the peer-link table") ]
     ++
     refusalFindings "the mapped endSent session's foreign-channel detach"
        SpecAMQP.Spec.Session.wireCondition sentForeignDetach
     ++
     nonClosingRefusalFindings "the mapped endSent session's foreign-channel detach"
        sentForeignDetach
     ++
     [ checked "the endSent foreign-channel detach keeps the live handle's marker"
         (if SpecAMQP.Client.Link.Link.peerNames
               (retainedLink afterSecondDetach sentForeignDetach) == [matrixSentName] then
            .ok matrixSentName
          else .error "the endSent foreign-channel detach changed the peer-link table") ]
     ++
     [ checked "the unmapped state has no incoming channel"
         (if SpecAMQP.Client.Session.Session.incomingChannel unmappedSession == none then
            .ok "no incoming channel"
          else .error "the unmapped session maps an incoming channel") ]
     ++
     receiveStateRefusalFindings "the unmapped state" unmappedSession unmappedPrimed
        freshAttachOctets unmappedDetachOctets
     ++
     [ checked "the beginSent-only state is beginSent with no incoming channel"
         (if begunOnly.status == .beginSent &&
             SpecAMQP.Client.Session.Session.incomingChannel begunOnly == none then
            .ok (statusName begunOnly.status)
          else
            .error s!"the session is {statusName begunOnly.status} with mapping \
              {repr (SpecAMQP.Client.Session.Session.incomingChannel begunOnly)}") ]
     ++
     receiveStateRefusalFindings "the beginSent-only state" begunOnly begunPrimed
        freshAttachOctets begunDetachOctets
     ++
     [ checked "the peer-ended state is endRcvd with no incoming channel"
         (if endRcvdSession.status == .endRcvd &&
             SpecAMQP.Client.Session.Session.incomingChannel endRcvdSession == none then
            .ok (statusName endRcvdSession.status)
          else
            .error s!"the session is {statusName endRcvdSession.status} with mapping \
              {repr (SpecAMQP.Client.Session.Session.incomingChannel endRcvdSession)}") ]
     ++
     receiveStateRefusalFindings "the endRcvd state" endRcvdSession endRcvdPrimed
        freshAttachOctets endRcvdDetachOctets
     ++
     [ checked "the locally ended state is endSent with no incoming channel"
         (if endedOnly.status == .endSent &&
             SpecAMQP.Client.Session.Session.incomingChannel endedOnly == none then
            .ok (statusName endedOnly.status)
          else
            .error s!"the session is {statusName endedOnly.status} with mapping \
              {repr (SpecAMQP.Client.Session.Session.incomingChannel endedOnly)}") ]
     ++
     receiveStateRefusalFindings "the endSent-without-mapping state" endedOnly endedPrimed
        freshAttachOctets endedDetachOctets)

/-- the link's second attach reuses a live remote handle. -/
def remoteHandleReuseFindings : List Finding :=
  match remoteHandleReuseSteps with
  | .error message =>
      [failed "the client refuses a peer attach that reuses a live remote handle" message]
  | .ok findings => findings

/-- the caller detaches a name that is not attached. -/
def unattachedDetachFindings : List Finding :=
  match unattachedDetachSteps with
  | .error message =>
      [failed "the caller's detach of an unattached name is refused" message]
  | .ok findings => findings

/-- the caller's four emissions are bound to their frames and the writer's octets. -/
def emissionAgreementFindings : List Finding :=
  match emissionAgreementSteps with
  | .error message =>
      [failed "the caller's begin, attach, detach and end are the writer's frames" message]
  | .ok findings => findings

/-- link requests follow the owning session's current state. -/
def sessionStateFindings : List Finding :=
  match sessionStateSteps with
  | .error message =>
      [failed "the caller's link requests follow its session's lifecycle" message]
  | .ok findings => findings

/-- a link identity is unique while attached. -/
def identityFindings : List Finding :=
  match identitySteps with
  | .error message =>
      [failed "the caller's duplicate link identity is refused" message]
  | .ok findings => findings

/-- link frames from another channel are refused. -/
def channelBoundaryFindings : List Finding :=
  match channelBoundarySteps with
  | .error message =>
      [failed "the client refuses link frames from another channel" message]
  | .ok findings => findings

/-- inbound link events obey the session's receive permission. -/
def receiveStateMatrixFindings : List Finding :=
  match receiveStateMatrixSteps with
  | .error message =>
      [failed "inbound link events obey the session's receive permission" message]
  | .ok findings => findings

/-! ### A peer begin maps the channel its session's peer speaks on -/

/-- The channel the caller creates its session on, the channel the peer's begin arrives
on, and the `remote-channel` that begin claims. The claimed field names a channel other
than the caller's, so a client that consulted it would refuse a begin the specification's
`.beginSent` receive branch maps nonetheless. -/
def mappingChannel : Nat := 21
def mappingPeerChannel : Nat := 22
def mappingClaimedRemote : Nat := 23

/-- The peer begin's channel is the channel the caller's session reports as its incoming
channel, and the begin's differing `remote-channel` is not a refusal. -/
def peerBeginMappingSteps : Except String (List Finding) := do
  let begun ← begunSession mappingChannel
  let body ← peerBeginBody mappingClaimedRemote
  let octets ← peerOctets mappingPeerChannel body
  let frame ← readOneFrame octets
  let claimed ← parsedNat frame "begin" "remote-channel"
  let delivered := deliverToSession begun octets
  .ok
    [ checked "the peer begin arrives on a channel other than the caller's own"
        (if frame.channel == mappingPeerChannel && mappingPeerChannel ≠ mappingChannel then
           .ok s!"channel {frame.channel}"
         else
           .error s!"the peer begin carries channel {frame.channel}, and channel \
             {mappingPeerChannel} was expected"),
      checked "the peer begin claims a remote-channel other than the caller's channel"
        (if claimed == mappingClaimedRemote && claimed ≠ mappingChannel then
           .ok s!"remote-channel {claimed}"
         else
           .error s!"the peer begin claims remote-channel {claimed}, and \
             {mappingClaimedRemote} was expected"),
      checked "the caller's session is beginSent before the peer begin arrives"
        (if begun.status == .beginSent then .ok (statusName begun.status)
         else .error s!"the session is {statusName begun.status}"),
      checked "a peer begin whose remote-channel differs is not refused"
        (match delivered with
         | .ok _ => .ok "the peer begin was taken"
         | .error refusal =>
             .error s!"the peer begin was refused: {refusal.condition} {refusal.message}"),
      checked "the peer begin moves the caller's session to mapped"
        (match delivered with
         | .ok (mapped, _) =>
             if mapped.status == .mapped then .ok (statusName mapped.status)
             else .error s!"the session is {statusName mapped.status}"
         | .error _ =>
             .error "the peer begin was refused, so no mapped session was returned"),
      checked "the peer begin's channel is the session's incoming channel"
        (match delivered with
         | .ok (mapped, _) =>
             match SpecAMQP.Client.Session.Session.incomingChannel mapped with
             | some channel =>
                 if channel == frame.channel then .ok s!"channel {channel}"
                 else
                   .error s!"the session maps incoming channel {channel}, and the peer \
                     begin carries channel {frame.channel}"
             | none => .error "the session maps no incoming channel"
         | .error _ =>
             .error "the peer begin was refused, so the session maps no incoming channel") ]

/-- the caller's peer begin maps its session's incoming channel. -/
def peerBeginMappingFindings : List Finding :=
  match peerBeginMappingSteps with
  | .error message =>
      [failed "the caller's peer begin maps its session's incoming channel" message]
  | .ok findings => findings

/-! ### A peer end belongs to the session's mapped channel, in either ending order -/

/-- The channels of the first session and of the foreign end it refuses, then the
channels of the second session that ends locally before its peer's end arrives. -/
def endRefusalChannel : Nat := 24
def endRefusalPeerChannel : Nat := 25
def endRefusalForeignChannel : Nat := 26
def endSentChannel : Nat := 27
def endSentPeerChannel : Nat := 28

/-- A peer end on a channel other than the mapping is refused and the mapped session keeps
its incoming channel; the end on the mapping then reaches `endRcvd` and clears it. A
second mapped session ends locally first and reaches `unmapped` when its peer's end
arrives. -/
def peerEndMappingSteps : Except String (List Finding) := do
  let first ← begunSession endRefusalChannel
  let firstBeginBody ← peerBeginBody endRefusalChannel
  let firstBeginOctets ← peerOctets endRefusalPeerChannel firstBeginBody
  let (mapped, _) ←
    match deliverToSession first firstBeginOctets with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the client refused the peer begin that maps the session: {refusal.message}"
  let endBody ← peerEndBody
  let foreignOctets ← peerOctets endRefusalForeignChannel endBody
  let foreign := deliverToSession mapped foreignOctets
  let retained :=
    match foreign with
    | .error _ => mapped
    | .ok (next, _) => next
  let mappedOctets ← peerOctets endRefusalPeerChannel endBody
  let completed := deliverToSession retained mappedOctets
  let second ← begunSession endSentChannel
  let secondBeginBody ← peerBeginBody endSentChannel
  let secondBeginOctets ← peerOctets endSentPeerChannel secondBeginBody
  let (secondMapped, _) ←
    match deliverToSession second secondBeginOctets with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the client refused the peer begin that maps the second session: \
          {refusal.message}"
  let secondEnded := offer secondMapped .end_
  let endedSession :=
    match secondEnded with
    | .ok (next, _) => next
    | .error _ => secondMapped
  let secondEndOctets ← peerOctets endSentPeerChannel endBody
  let secondCompleted := deliverToSession endedSession secondEndOctets
  .ok
    [ checked "the peer begin maps the first session on the peer's channel"
        (if mapped.status == .mapped &&
            SpecAMQP.Client.Session.Session.incomingChannel mapped ==
              some endRefusalPeerChannel then
           .ok s!"mapped on channel {endRefusalPeerChannel}"
         else
           .error s!"the session is {statusName mapped.status} with mapping \
             {repr (SpecAMQP.Client.Session.Session.incomingChannel mapped)}"),
      checked "a peer end on a channel other than the mapping is refused"
        (match foreign with
         | .error refusal => .ok refusal.message
         | .ok _ => .error "the peer end was accepted"),
      checked "the foreign-channel peer end is refused with the framing-error condition"
        (match foreign with
         | .error refusal =>
             if refusal.condition == SpecAMQP.Spec.Session.wireCondition then
               .ok refusal.condition
             else
               .error s!"the refusal condition is {refusal.condition}, and \
                 {SpecAMQP.Spec.Session.wireCondition} was expected"
         | .ok _ =>
             .error "the peer end was accepted, so no refusal condition was reported"),
      checked "the foreign-channel peer end's refusal has the illegalState reason class"
        (match foreign with
         | .error refusal =>
             if refusal.reasonClass == "illegalState" then .ok refusal.reasonClass
             else
               .error s!"the refusal reason class is {refusal.reasonClass}, and \
                 illegalState was expected"
         | .ok _ =>
             .error "the peer end was accepted, so no refusal reason class was reported"),
      checked "the foreign-channel peer end leaves the session mapped on its channel"
        (if retained.status == .mapped &&
            SpecAMQP.Client.Session.Session.incomingChannel retained ==
              some endRefusalPeerChannel then
           .ok s!"mapped on channel {endRefusalPeerChannel}"
         else
           .error s!"the session is {statusName retained.status} with mapping \
             {repr (SpecAMQP.Client.Session.Session.incomingChannel retained)}"),
      checked "a peer end on the mapping moves the session to endRcvd"
        (match completed with
         | .ok (arrived, _) =>
             if arrived.status == .endRcvd then .ok (statusName arrived.status)
             else .error s!"the session is {statusName arrived.status}"
         | .error refusal => .error s!"the peer end was refused: {refusal.message}"),
      checked "a peer end on the mapping clears the incoming channel"
        (match completed with
         | .ok (arrived, _) =>
             match SpecAMQP.Client.Session.Session.incomingChannel arrived with
             | none => .ok "no incoming channel"
             | some channel => .error s!"the session still maps incoming channel {channel}"
         | .error refusal =>
             .error s!"the peer end was refused: {refusal.message}"),
      checked "the peer begin maps the second session on the peer's channel"
        (if secondMapped.status == .mapped &&
            SpecAMQP.Client.Session.Session.incomingChannel secondMapped ==
              some endSentPeerChannel then
           .ok s!"mapped on channel {endSentPeerChannel}"
         else
           .error s!"the session is {statusName secondMapped.status} with mapping \
             {repr (SpecAMQP.Client.Session.Session.incomingChannel secondMapped)}"),
      checked "the second session's local end leaves it in endSent"
        (match secondEnded with
         | .ok (ended, _) =>
             if ended.status == .endSent then .ok (statusName ended.status)
             else .error s!"the session is {statusName ended.status}"
         | .error refusal => .error s!"the local end was refused: {refusal.message}"),
      checked "the second session's local end retains its incoming channel"
        (match secondEnded with
         | .ok (ended, _) =>
             if SpecAMQP.Client.Session.Session.incomingChannel ended ==
                 some endSentPeerChannel then
               .ok s!"channel {endSentPeerChannel}"
             else
               .error s!"the session maps \
                 {repr (SpecAMQP.Client.Session.Session.incomingChannel ended)}"
         | .error refusal => .error s!"the local end was refused: {refusal.message}"),
      checked "a peer end on the ended session's mapping moves it to unmapped"
        (match secondCompleted with
         | .ok (arrived, _) =>
             if arrived.status == .unmapped then .ok (statusName arrived.status)
             else .error s!"the session is {statusName arrived.status}"
         | .error refusal => .error s!"the peer end was refused: {refusal.message}"),
      checked "a peer end on the ended session's mapping clears the incoming channel"
        (match secondCompleted with
         | .ok (arrived, _) =>
             match SpecAMQP.Client.Session.Session.incomingChannel arrived with
             | none => .ok "no incoming channel"
             | some channel => .error s!"the session still maps incoming channel {channel}"
         | .error refusal => .error s!"the peer end was refused: {refusal.message}") ]

/-- the caller's peer end follows the session's mapped channel. -/
def peerEndMappingFindings : List Finding :=
  match peerEndMappingSteps with
  | .error message =>
      [failed "the caller's peer end follows its session's mapped channel" message]
  | .ok findings => findings

/-! ### A local end completes a session the peer has already ended -/

/-- The channel the caller creates its session on and the channel its peer speaks on,
which differs so the emitting channel is a real observation. -/
def completionChannel : Nat := 29
def completionPeerChannel : Nat := 30

/-- A peer begin and then a peer end on the mapping reach `endRcvd`; the caller's own end
then writes its end on the local channel, leaves the session `unmapped` with no mapping,
and the specification's peer accepts that completion. The peer itself is the
specification's session endpoint: it takes the begin the caller emitted, writes its own
begin and end, and then takes the end the caller emits, so its `END_SENT` state and the
completion are reached by stepping actual frames rather than by constructing a state. -/
def peerEndedCompletionSteps : Except String (List Finding) := do
  let session ←
    match SpecAMQP.Client.Session.Session.new completionChannel with
    | .ok session => .ok session
    | .error refusal => .error s!"the caller's session was refused: {refusal.message}"
  let (begun, beginEffects) ←
    match offer session (.begin beginNextOutgoingId beginIncomingWindow beginOutgoingWindow) with
    | .ok result => .ok result
    | .error refusal => .error s!"the begin request was refused: {refusal.message}"
  let callerBeginOctets ← singleFrame beginEffects
  let beginBody ← peerBeginBody completionChannel
  let beginOctets ← peerOctets completionPeerChannel beginBody
  let (mapped, _) ←
    match deliverToSession begun beginOctets with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the client refused the peer begin that maps the session: {refusal.message}"
  let endBody ← peerEndBody
  let endOctets ← peerOctets completionPeerChannel endBody
  let (arrived, _) ←
    match deliverToSession mapped endOctets with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the client refused the peer end on the mapped channel: {refusal.message}"
  let peerAfterBegin : Except String PeerSession := do
    let (peer, _) ← accept SpecAMQP.Spec.Session.Session.initial callerBeginOctets
    .ok peer
  let peerMapped : Except String PeerSession := do
    let peer ← peerAfterBegin
    match SpecAMQP.Spec.Session.step peer true completionPeerChannel beginBody #[] with
    | .ok next => .ok next
    | .error refusal => .error s!"the peer refused its own begin: {refusal.detail}"
  let peerEndSent : Except String PeerSession := do
    let peer ← peerMapped
    match SpecAMQP.Spec.Session.step peer true completionPeerChannel endBody #[] with
    | .ok next => .ok next
    | .error refusal => .error s!"the peer refused its own end: {refusal.detail}"
  let localEnd := offer arrived .end_
  let emitted :=
    match localEnd with
    | .ok (_, effects) => singleFrame effects
    | .error refusal =>
        .error s!"the local end was refused: {refusal.condition} {refusal.message}"
  let parsedFrame := emitted.bind readOneFrame
  let accepted := do
    let peer ← peerEndSent
    let octets ← emitted
    let (next, _) ← accept peer octets
    .ok next
  .ok
    [ checked "the peer's channel is not the caller's local channel"
        (if completionPeerChannel ≠ completionChannel then
           .ok s!"local {completionChannel}, peer {completionPeerChannel}"
         else
           .error s!"both channels are {completionChannel}"),
      checked "the loopback peer takes the begin the caller emitted"
        (peerAfterBegin.bind (fun peer =>
          if peer.state == .beginRcvd then .ok "BEGIN_RCVD"
          else
            .error s!"the peer is in \
              {SpecAMQP.Spec.Session.State.name peer.state}")),
      checked "the loopback peer writes its own begin"
        (peerMapped.bind (fun peer =>
          if peer.state == .mapped then .ok "MAPPED"
          else
            .error s!"the peer is in \
              {SpecAMQP.Spec.Session.State.name peer.state}")),
      checked "the loopback peer writes its own end"
        (peerEndSent.bind (fun peer =>
          if peer.state == .endSent then .ok "END_SENT"
          else
            .error s!"the peer is in \
              {SpecAMQP.Spec.Session.State.name peer.state}")),
      checked "the peer begin and peer end leave the caller's session endRcvd"
        (if arrived.status == .endRcvd then .ok (statusName arrived.status)
         else .error s!"the session is {statusName arrived.status}"),
      checked "the peer end clears the caller's incoming channel"
        (match SpecAMQP.Client.Session.Session.incomingChannel arrived with
         | none => .ok "no incoming channel"
         | some channel => .error s!"the session maps incoming channel {channel}"),
      checked "a local end of the peer-ended session is accepted"
        (match localEnd with
         | .ok _ => .ok "the local end was taken"
         | .error refusal =>
             .error s!"the local end was refused: {refusal.condition} {refusal.message}"),
      checked "the local end leaves the caller's session unmapped"
        (match localEnd with
         | .ok (completed, _) =>
             if completed.status == .unmapped then .ok (statusName completed.status)
             else .error s!"the session is {statusName completed.status}"
         | .error _ =>
             .error "the local end was refused, so no completed session was returned"),
      checked "the local end leaves no incoming mapping"
        (match localEnd with
         | .ok (completed, _) =>
             match SpecAMQP.Client.Session.Session.incomingChannel completed with
             | none => .ok "no incoming channel"
             | some channel => .error s!"the session still maps incoming channel {channel}"
         | .error _ =>
             .error "the local end was refused, so no mapping was reported"),
      checked "the local end emits one frame buffer"
        (emitted.map (fun octets => s!"{octets.size} octets")),
      checked "the emitted end is the end performative on the caller's local channel"
        (parsedFrame.bind (fun frame => frameShape frame "end" completionChannel)),
      checked "the loopback peer accepts the caller's end and completes the session"
        (accepted.bind (fun peer =>
          if peer.state == .unmapped then .ok "the peer is in UNMAPPED"
          else
            .error s!"the peer is in {SpecAMQP.Spec.Session.State.name peer.state}")) ]

/-- the caller's local end completes a session its peer has ended. -/
def peerEndedCompletionFindings : List Finding :=
  match peerEndedCompletionSteps with
  | .error message =>
      [failed "the caller's local end completes a session its peer has ended" message]
  | .ok findings => findings

/-! ### A peer begin is refused once the session is past its begin

A peer's begin answers one locally initiated begin. Once that answer has been taken, a
second peer begin is not a transition this layer has: the specification refuses it with
the `illegal-state` condition and the `illegalState` class while keeping the session it
was handed. The three cases below reach `.mapped`, `.endSent`, and `.endRcvd` through the
public begin and end operations and the peer's actual frames, then deliver a complete
peer begin to each. `.unmapped` is not one of them: the specification accepts a peer
begin there.
-/

/-- The local and peer channels of three independent sessions. Each session has its own
channel pair, so a state-specific refusal cannot be attributed to a shared channel. -/
def refusalMappedChannel : Nat := 33
def refusalMappedPeerChannel : Nat := 34
def refusalEndSentChannel : Nat := 35
def refusalEndSentPeerChannel : Nat := 36
def refusalEndRcvdChannel : Nat := 37
def refusalEndRcvdPeerChannel : Nat := 38

/-- The public tuple a caller observes of a session it holds: its lifecycle status, the
channel it sends on, and the peer channel its received begin mapped. -/
def sessionObservation (session : ClientSession) : ClientStatus × Nat × Option Nat :=
  (session.status, SpecAMQP.Client.Session.Session.channel session,
   SpecAMQP.Client.Session.Session.incomingChannel session)

/-- The session a caller still holds after one step: a refused step returns no session, so
the caller keeps the one it passed in. -/
def retainedSession (prior : ClientSession)
    (result : Except ClientRefusal (ClientSession × List (Effect ClientNotification))) :
    ClientSession :=
  match result with
  | .ok (next, _) => next
  | .error _ => prior

/-- Begin a session on `channel` and answer it with a complete peer begin on
`peerChannel`. The returned session is `.mapped`, and the returned octets are the peer
begin the client accepted, available to deliver once more. -/
def mappedSessionWithPeerBegin (channel peerChannel : Nat) :
    Except String (ClientSession × Octets) := do
  let begun ← begunSession channel
  let body ← peerBeginBody channel
  let octets ← peerOctets peerChannel body
  let (mapped, _) ←
    match deliverToSession begun octets with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the client refused the peer begin that maps the session: {refusal.message}"
  .ok (mapped, octets)

/-- The checks one received peer begin produces in a named session state: the refusal, its
exact condition and reason class, and the caller's pre-action `(status, channel,
incomingChannel)` tuple surviving the refusal. -/
def refusedPeerBeginFindings (stateLabel : String) (session : ClientSession)
    (octets : Octets) : List Finding :=
  let before := sessionObservation session
  let result := deliverToSession session octets
  let after := sessionObservation (retainedSession session result)
  [ checked s!"the {stateLabel} session refuses a received peer begin"
      (match result with
       | .error refusal => .ok refusal.message
       | .ok _ => .error "the peer begin was accepted and returned a session"),
    checked s!"the {stateLabel} session's peer-begin refusal is the illegal-state condition"
      (match result with
       | .error refusal =>
           if refusal.condition == SpecAMQP.Client.Session.illegalStateCondition then
             .ok refusal.condition
           else
             .error s!"the refusal condition is {refusal.condition}, and \
               {SpecAMQP.Client.Session.illegalStateCondition} was expected"
       | .ok _ =>
           .error "the peer begin was accepted, so no refusal condition was reported"),
    checked s!"the {stateLabel} session's peer-begin refusal has the illegalState reason class"
      (match result with
       | .error refusal =>
           if refusal.reasonClass == "illegalState" then .ok refusal.reasonClass
           else
             .error s!"the refusal reason class is {refusal.reasonClass}, and \
               illegalState was expected"
       | .ok _ =>
           .error "the peer begin was accepted, so no refusal reason class was reported"),
    checked s!"the {stateLabel} session keeps its status, channel, and incoming channel"
      (if after == before then
         .ok s!"{statusName before.1}, channel {before.2.1}, mapping {repr before.2.2}"
       else
         .error s!"the session was {statusName before.1} on channel {before.2.1} with \
           mapping {repr before.2.2}, and is now {statusName after.1} on channel \
           {after.2.1} with mapping {repr after.2.2}") ]

/-- Three independent sessions receive a complete peer begin after `.mapped`, `.endSent`,
and `.endRcvd` have been reached through public operations. -/
def peerBeginRefusalSteps : Except String (List Finding) := do
  let (mapped, mappedPeerBegin) ←
    mappedSessionWithPeerBegin refusalMappedChannel refusalMappedPeerChannel
  let (beforeEndSent, endSentPeerBegin) ←
    mappedSessionWithPeerBegin refusalEndSentChannel refusalEndSentPeerChannel
  let (endSent, _) ←
    match offer beforeEndSent .end_ with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the local end was refused: {refusal.condition} {refusal.message}"
  let (beforeEndRcvd, endRcvdPeerBegin) ←
    mappedSessionWithPeerBegin refusalEndRcvdChannel refusalEndRcvdPeerChannel
  let endBody ← peerEndBody
  let endOctets ← peerOctets refusalEndRcvdPeerChannel endBody
  let (endRcvd, _) ←
    match deliverToSession beforeEndRcvd endOctets with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the client refused the peer end on the mapped channel: {refusal.message}"
  .ok <|
    [ checked "the .mapped session is mapped on its peer's channel before the second peer begin"
        (if mapped.status == .mapped &&
            SpecAMQP.Client.Session.Session.incomingChannel mapped ==
              some refusalMappedPeerChannel then
           .ok s!"mapped on channel {refusalMappedPeerChannel}"
         else
           .error s!"the session is {statusName mapped.status} with mapping \
             {repr (SpecAMQP.Client.Session.Session.incomingChannel mapped)}") ] ++
    refusedPeerBeginFindings ".mapped" mapped mappedPeerBegin ++
    [ checked "the .endSent session has ended locally and kept its mapping"
        (if endSent.status == .endSent &&
            SpecAMQP.Client.Session.Session.incomingChannel endSent ==
              some refusalEndSentPeerChannel then
           .ok s!"endSent on channel {refusalEndSentPeerChannel}"
         else
           .error s!"the session is {statusName endSent.status} with mapping \
             {repr (SpecAMQP.Client.Session.Session.incomingChannel endSent)}") ] ++
    refusedPeerBeginFindings ".endSent" endSent endSentPeerBegin ++
    [ checked "the .endRcvd session received its peer's end on the mapping"
        (if endRcvd.status == .endRcvd &&
            SpecAMQP.Client.Session.Session.incomingChannel endRcvd == none then
           .ok "endRcvd with no mapping"
         else
           .error s!"the session is {statusName endRcvd.status} with mapping \
             {repr (SpecAMQP.Client.Session.Session.incomingChannel endRcvd)}") ] ++
    refusedPeerBeginFindings ".endRcvd" endRcvd endRcvdPeerBegin

/-- a peer begin is refused in the mapped and ending session states. -/
def peerBeginRefusalFindings : List Finding :=
  match peerBeginRefusalSteps with
  | .error message =>
      [failed "a peer begin is refused in the mapped and ending states" message]
  | .ok findings => findings

/-! ## Configured attach terminus addresses

Each configured attach is written on a fresh begun session and link, read back through the
frame reader, and compared with the declared attach fields: the generated `source` and
`target` descriptors, a single-element inner field list carrying the configured address
at terminus field 1, the explicit null settlement placeholders, the sender's
initial-delivery-count, and the receiver's stopped list. Default attaches keep the
existing lists and match the frame writer's octets byte for byte.
-/

/-- The channel and fixed names and addresses the configured-attach checks use. -/
def pc2Channel : Nat := 40
def pc2SenderName : String := "orders-send"
def pc2ReceiverName : String := "orders-receive"
def pc2SenderDeliveryCount : Nat := 7
def pc2SenderSource : String := "sender-src.c9.example"
def pc2SenderTarget : String := "sender-tgt.c9.example"
def pc2ReceiverSource : String := "receiver-src.c9.example"
def pc2ReceiverTarget : String := "receiver-tgt.c9.example"

/-- One attach operation's emitted frame, its detach frame, and the emitted octets. -/
structure AttachSetup where
  octets : Octets
  frame : SpecAMQP.Spec.Frame.Frame
  detachFrame : SpecAMQP.Spec.Frame.Frame

/-- Begin a session, attach one link with the given name, role, delivery count and optional
terminus addresses, then detach that name, returning the emitted attach and detach
frames. Each call uses a fresh session and link so no check depends on another's state. -/
def singleAttach (name : String) (role : LinkRole) (initialDeliveryCount : Nat)
    (source target : Option String) : Except String AttachSetup := do
  let session ← begunSession pc2Channel
  let link := SpecAMQP.Client.Link.Link.new session
  let (attached, effects) ←
    match offerLink session link (.attach name role initialDeliveryCount source target) with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the attach request was refused: {refusal.condition} {refusal.message}"
  let octets ← linkSingleFrame effects
  let frame ← readOneFrame octets
  let (_, detachEffects) ←
    match offerLink session attached (.detach name) with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the detach request was refused: {refusal.condition} {refusal.message}"
  let detachOctets ← linkSingleFrame detachEffects
  let detachFrame ← readOneFrame detachOctets
  .ok { octets, frame, detachFrame }

/-- One attach field by its declared name, absent when the field list stops short. -/
def attachField (frame : SpecAMQP.Spec.Frame.Frame) (fieldName : String) :
    Option SpecAMQP.Spec.Codec.Value :=
  match frame.body with
  | some body => SpecAMQP.Spec.Connection.fieldValue "attach" fieldName body
  | none => none

/-- The attach frame's name, role and allocated handle, bound to the handle its detach
names, and its composite channel and performative shape. -/
def checkAttachIdentity (setup : AttachSetup) (name : String) (role : LinkRole) :
    Except String Nat := do
  let _ ← frameShape setup.frame "attach" pc2Channel
  let parsedName ← parsedString setup.frame "attach" "name"
  if parsedName != name then
    .error s!"the attach names {parsedName}, and {name} was requested"
  let bit ← parsedBool setup.frame "attach" "role"
  if bit != roleBool role then
    .error s!"the attach's role bit is {bit}, and {roleBool role} was expected"
  let handle ← parsedNat setup.frame "attach" "handle"
  let _ ← frameShape setup.detachFrame "detach" pc2Channel
  let detachHandle ← parsedNat setup.detachFrame "detach" "handle"
  if detachHandle != handle then
    .error s!"the detach names handle {detachHandle}, and the attach allocated handle \
      {handle}"
  .ok handle

/-- One configured terminus field is the described composite of its declared type with
the single-element field list carrying the configured address at terminus field 1. -/
def checkTerminus (frame : SpecAMQP.Spec.Frame.Frame) (fieldName : String)
    (address : String) : Except String String := do
  let descriptor ← descriptorOf fieldName
  let expected := SpecAMQP.Spec.Codec.Value.described descriptor
    (SpecAMQP.Spec.Codec.Value.list [SpecAMQP.Spec.Codec.Value.string address])
  match attachField frame fieldName with
  | none => .error s!"the attach carries no {fieldName} field"
  | some actual =>
      if actual != expected then
        .error s!"the attach's {fieldName} field is {repr actual}, not the described \
          {fieldName} composite carrying {address}"
      else .ok s!"{fieldName}={address}"

/-- One attach field is explicitly the null value. -/
def checkNullField (frame : SpecAMQP.Spec.Frame.Frame) (fieldName : String) :
    Except String String :=
  match attachField frame fieldName with
  | some actual =>
      if actual != SpecAMQP.Spec.Codec.Value.null then
        .error s!"the attach's {fieldName} field is {repr actual}, not null"
      else .ok s!"{fieldName}=null"
  | none => .error s!"the attach carries no {fieldName} field, and null was expected"

/-- One attach field is absent because the field list stops before it. -/
def checkAbsentField (frame : SpecAMQP.Spec.Frame.Frame) (fieldName : String) :
    Except String String :=
  match attachField frame fieldName with
  | none => .ok s!"{fieldName}=absent"
  | some actual =>
      .error s!"the attach's {fieldName} field is {repr actual}, and the field list was \
        expected to stop before it"

/-- One attach field is the unsigned integer the configured value gives. -/
def checkUintField (frame : SpecAMQP.Spec.Frame.Frame) (fieldName : String)
    (expected : Nat) : Except String String :=
  match attachField frame fieldName with
  | some actual =>
      if actual != SpecAMQP.Spec.Codec.Value.uint expected then
        .error s!"the attach's {fieldName} field is {repr actual}, not {expected}"
      else .ok s!"{fieldName}={expected}"
  | none => .error s!"the attach carries no {fieldName} field"

/-- A configured sender attach: named sender role and handle, configured source and target
composites at fields 6 and 7, null settlement placeholders at 4, 5, 8 and 9, and the
initial-delivery-count at field 10. -/
def configuredSenderSteps : Except String String := do
  let setup ← singleAttach pc2SenderName .sender pc2SenderDeliveryCount
    (some pc2SenderSource) (some pc2SenderTarget)
  let handle ← checkAttachIdentity setup pc2SenderName .sender
  let _ ← checkNullField setup.frame "snd-settle-mode"
  let _ ← checkNullField setup.frame "rcv-settle-mode"
  let _ ← checkTerminus setup.frame "source" pc2SenderSource
  let _ ← checkTerminus setup.frame "target" pc2SenderTarget
  let _ ← checkNullField setup.frame "unsettled"
  let _ ← checkNullField setup.frame "incomplete-unsettled"
  let _ ← checkUintField setup.frame "initial-delivery-count" pc2SenderDeliveryCount
  .ok s!"sender handle {handle} with source {pc2SenderSource} and target {pc2SenderTarget}"

/-- A configured receiver attach with both addresses: named receiver role and handle,
configured source and target composites, explicit null settlement placeholders at 4 and 5,
and no field 8, 9, or 10. -/
def configuredReceiverBothSteps : Except String String := do
  let setup ← singleAttach pc2ReceiverName .receiver 0
    (some pc2ReceiverSource) (some pc2ReceiverTarget)
  let handle ← checkAttachIdentity setup pc2ReceiverName .receiver
  let _ ← checkNullField setup.frame "snd-settle-mode"
  let _ ← checkNullField setup.frame "rcv-settle-mode"
  let _ ← checkTerminus setup.frame "source" pc2ReceiverSource
  let _ ← checkTerminus setup.frame "target" pc2ReceiverTarget
  let _ ← checkAbsentField setup.frame "unsettled"
  let _ ← checkAbsentField setup.frame "incomplete-unsettled"
  let _ ← checkAbsentField setup.frame "initial-delivery-count"
  .ok s!"receiver handle {handle} with both terminus composites"

/-- A receiver attach with only a source configured: the list stops at field 6, so field 7
and fields 8, 9, and 10 are absent, while fields 4 and 5 are explicit nulls. -/
def configuredReceiverSourceOnlySteps : Except String String := do
  let setup ← singleAttach pc2ReceiverName .receiver 0 (some pc2ReceiverSource) none
  let handle ← checkAttachIdentity setup pc2ReceiverName .receiver
  let _ ← checkNullField setup.frame "snd-settle-mode"
  let _ ← checkNullField setup.frame "rcv-settle-mode"
  let _ ← checkTerminus setup.frame "source" pc2ReceiverSource
  let _ ← checkAbsentField setup.frame "target"
  let _ ← checkAbsentField setup.frame "unsettled"
  let _ ← checkAbsentField setup.frame "incomplete-unsettled"
  let _ ← checkAbsentField setup.frame "initial-delivery-count"
  .ok s!"receiver handle {handle} with source only stopping at field 6"

/-- A receiver attach with only a target configured: field 6 is explicit null, field 7 is
the target composite, and fields 8, 9, and 10 are absent. -/
def configuredReceiverTargetOnlySteps : Except String String := do
  let setup ← singleAttach pc2ReceiverName .receiver 0 none (some pc2ReceiverTarget)
  let handle ← checkAttachIdentity setup pc2ReceiverName .receiver
  let _ ← checkNullField setup.frame "snd-settle-mode"
  let _ ← checkNullField setup.frame "rcv-settle-mode"
  let _ ← checkNullField setup.frame "source"
  let _ ← checkTerminus setup.frame "target" pc2ReceiverTarget
  let _ ← checkAbsentField setup.frame "unsettled"
  let _ ← checkAbsentField setup.frame "incomplete-unsettled"
  let _ ← checkAbsentField setup.frame "initial-delivery-count"
  .ok s!"receiver handle {handle} with null source and target only"

/-- Default sender and receiver attaches carry no address arguments; their emitted bytes
equal the frame writer's output for the declared existing attach bodies byte for byte,
with the receiver's list stopping after the role. -/
def defaultAttachSteps : Except String String := do
  let senderSetup ← singleAttach pc2SenderName .sender pc2SenderDeliveryCount none none
  let senderHandle ← checkAttachIdentity senderSetup pc2SenderName .sender
  let senderBody ← performativeBody "attach"
    [.string pc2SenderName, .uint senderHandle, roleField .sender,
     .null, .null, .null, .null, .null, .null, .uint pc2SenderDeliveryCount]
  let _ ← writerMatches (frameOn pc2Channel senderBody) senderSetup.octets
  let receiverSetup ← singleAttach pc2ReceiverName .receiver 0 none none
  let receiverHandle ← checkAttachIdentity receiverSetup pc2ReceiverName .receiver
  let _ ← checkAbsentField receiverSetup.frame "snd-settle-mode"
  let _ ← checkAbsentField receiverSetup.frame "rcv-settle-mode"
  let _ ← checkAbsentField receiverSetup.frame "source"
  let _ ← checkAbsentField receiverSetup.frame "target"
  let _ ← checkAbsentField receiverSetup.frame "unsettled"
  let _ ← checkAbsentField receiverSetup.frame "incomplete-unsettled"
  let _ ← checkAbsentField receiverSetup.frame "initial-delivery-count"
  let receiverBody ← performativeBody "attach"
    [.string pc2ReceiverName, .uint receiverHandle, roleField .receiver]
  let _ ← writerMatches (frameOn pc2Channel receiverBody) receiverSetup.octets
  .ok s!"sender handle {senderHandle} and receiver handle {receiverHandle} match the \
    writer's default attach octets"

/-- The configured attach and unchanged-default checks. -/
def configuredAttachFindings : List Finding :=
  [ checked "the configured sender attach emits source and target composites at fields 6 and 7 with null placeholders and initial-delivery-count"
      configuredSenderSteps,
    checked "the configured receiver attach emits source and target composites at fields 6 and 7 with null placeholders and no field 10"
      configuredReceiverBothSteps,
    checked "a receiver attach with only a source configured stops at field 6"
      configuredReceiverSourceOnlySteps,
    checked "a receiver attach with only a target configured emits a null source and the target composite at field 7"
      configuredReceiverTargetOnlySteps,
    checked "the default sender and receiver attach bytes equal the frame writer's output"
      defaultAttachSteps ]

/-- Every check the module makes, in the order the report names them. -/
def allFindings : List Finding :=
  lifecycleFindings ++ illegalTransitionFindings ++
  linkRoundTripFindings ++ remoteHandleReuseFindings ++ unattachedDetachFindings ++ emissionAgreementFindings ++ sessionStateFindings ++ identityFindings ++
  channelBoundaryFindings ++ receiveStateMatrixFindings ++ peerBeginMappingFindings ++
  peerEndMappingFindings ++
  peerEndedCompletionFindings ++ peerBeginRefusalFindings ++
  configuredAttachFindings

/-- Report every check, then the count, and fail the run if any check did not pass. -/
def report (findings : List Finding) : IO UInt32 := do
  for finding in findings do
    if finding.passed then IO.println s!"ok   {finding.label}"
    else IO.println s!"FAIL {finding.label}: {finding.detail}"
  let failures := findings.filter (fun finding => !finding.passed)
  if failures.isEmpty then
    IO.println s!"client session and link contracts: {findings.length} check(s) passed"
    return 0
  else
    IO.println s!"client session and link contracts: {failures.length} of {findings.length} check(s) failed"
    IO.Process.exit 1

def main : IO UInt32 := report allFindings

/-! ### The session and link representations stay sealed

These declarations are compiled rather than run: they use the observations a caller has,
and assert that the elaborator rejects a raw representation literal and a read of a field
the public type does not expose. The expected message is the toolchain's own, so a change
that re-exposes either representation stops this module from compiling. -/

/-- The observations and constructors a caller has of a session and a link table. -/
example (session : ClientSession) : Nat :=
  SpecAMQP.Client.Session.Session.channel session

example (session : ClientSession) : Option Nat :=
  SpecAMQP.Client.Session.Session.incomingChannel session

example (session : ClientSession) : ClientStatus :=
  SpecAMQP.Client.Session.Session.status session

example : Nat → Except ClientRefusal ClientSession :=
  SpecAMQP.Client.Session.Session.new

example (session : ClientSession) : ClientLink :=
  SpecAMQP.Client.Link.Link.new session

example (link : ClientLink) : List String :=
  SpecAMQP.Client.Link.Link.localNames link

example (link : ClientLink) : List String :=
  SpecAMQP.Client.Link.Link.peerNames link

/--
error: invalid {...} notation, constructor for `SpecAMQP.Client.Session.SessionImpl✝` is marked as private
-/
#guard_msgs in
def rawSessionValue : ClientSession :=
  fun _ => { channelNumber := 1, phase := .unmapped, incoming := none }

/--
error: Invalid field `channelNumber`: The environment does not contain `Function.channelNumber`, so it is not possible to project the field `channelNumber` from an expression
  session
of type
  SpecAMQP.Client.Session.SessionKey✝ → SpecAMQP.Client.Session.SessionImpl✝
-/
#guard_msgs in
def readSessionChannel (session : ClientSession) := session.channelNumber

/--
error: Invalid field `channelNumber`: The environment does not contain `Function.channelNumber`, so it is not possible to project the field `channelNumber` from an expression
  session
of type
  SpecAMQP.Client.Session.SessionKey✝ → SpecAMQP.Client.Session.SessionImpl✝
-/
#guard_msgs in
def readSessionChannelUnderUnfolding (session : ClientSession) := by
  with_unfolding_all exact session.channelNumber

/--
error: invalid {...} notation, constructor for `SpecAMQP.Client.Link.LinkImpl✝` is marked as private
-/
#guard_msgs in
def rawLinkValue : ClientLink :=
  fun _ => { channelNumber := 0, localLinks := [], peerLinks := [] }

/--
error: Invalid field `localLinks`: The environment does not contain `Function.localLinks`, so it is not possible to project the field `localLinks` from an expression
  link
of type
  SpecAMQP.Client.Link.LinkKey✝ → SpecAMQP.Client.Link.LinkImpl✝
-/
#guard_msgs in
def readLinkLocalNames (link : ClientLink) := link.localLinks

/--
error: Invalid field `peerLinks`: The environment does not contain `Function.peerLinks`, so it is not possible to project the field `peerLinks` from an expression
  link
of type
  SpecAMQP.Client.Link.LinkKey✝ → SpecAMQP.Client.Link.LinkImpl✝
-/
#guard_msgs in
def readLinkPeerNames (link : ClientLink) := link.peerLinks

end SpecAMQP.Client.Test.Session

/-- The module's entry point: `lean --run` looks for a root `main`. -/
def main : IO UInt32 := SpecAMQP.Client.Test.Session.main
