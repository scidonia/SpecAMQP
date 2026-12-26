import Client.Disposition
import Client.Link
import Client.Message
import Client.Session
import Client.Transfer
import Generated.Oasis.Types
import Spec.Codec
import Spec.Connection
import Spec.Frame
import Spec.Protocol
import Spec.Session

/-!
# The client's transfer, continuation, abort, and disposition frames

`main` drives what a downstream application observes from the client's outbound messaging
surface. A caller creates a session on a channel, begins it, attaches links through
`Client.Link`, and hands a message, a delivery identity, its own chunk lengths, and a
settlement decision to `Client.Transfer` and `Client.Disposition`.

Every observation is made on what the caller sees: the octets an operation wrote, or the
typed refusal its step returned. The octets are parsed with `Spec.Frame.readFrame`, and
each parsed field is bound to the request value it represents — the delivery id and tag,
the settled flag, the handle the link's own attach frame carried, and the payload slice
the caller's boundary named — and the message format is bound to the fixed AMQP 1.0 format
0 that `Client.Message` models. A message's payload slices concatenate back to
`Client.Message.encodeMessage`'s octets, so a frame that dropped, reordered, or resized a
chunk fails the check that names the relation.

The loopback peer is the specification's own session machine over the client's actual
attach and transfer octets, run in memory. Nothing here reads a socket, a clock, a random
source, or a file, and no check asserts on what a fake was told.
-/

namespace SpecAMQP.Client.Test.Transfer

open SpecAMQP.Client.State (Event Effect)
open SpecAMQP.Harness (Octets)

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

/-- The client session a downstream caller holds. -/
abbrev ClientSession := SpecAMQP.Client.Session.Session

/-- The client link table a downstream caller holds. -/
abbrev ClientLink := SpecAMQP.Client.Link.Link

/-- The client transfer engine a downstream caller holds. -/
abbrev ClientTransfer := SpecAMQP.Client.Transfer.Transfer

/-- The client disposition engine a downstream caller holds. -/
abbrev ClientDisposition := SpecAMQP.Client.Disposition.Disposition

/-- The delivery identity a caller supplies with a message. -/
abbrev Delivery := SpecAMQP.Client.Transfer.Delivery

/-- A link endpoint role, from the link layer's vocabulary. -/
abbrev LinkRole := SpecAMQP.Client.Link.Role

/-- The freeform message a caller transfers. -/
abbrev Message := SpecAMQP.Client.Message

/-- The refusal the client transfer layer reports. -/
abbrev TransferRefusal := SpecAMQP.Client.Transfer.Refusal

/-- The notification the client transfer layer emits. -/
abbrev TransferNotification := SpecAMQP.Client.Transfer.Notification

/-- The refusal the client disposition layer reports. -/
abbrev DispositionRefusal := SpecAMQP.Client.Disposition.Refusal

/-- The notification the client disposition layer emits. -/
abbrev DispositionNotification := SpecAMQP.Client.Disposition.Notification

/-- The specification's widened session endpoint, used as the loopback peer. -/
abbrev PeerSession := SpecAMQP.Spec.WidenedSession

/-- The request the transfer layer accepts. -/
abbrev TransferRequest := SpecAMQP.Client.Transfer.Request

/-- The request the disposition layer accepts. -/
abbrev DispositionRequest := SpecAMQP.Client.Disposition.Request

/-- One condition symbol from the generated choice table, read by the type that declares
it and the choice's name rather than typed here. -/
def declaredCondition (typeName choiceName : String) : String :=
  (SpecAMQP.Spec.Connection.choiceValue? typeName choiceName).getD
    s!"the declared surface names no {choiceName} choice of {typeName}"

/-- The `amqp-error` choice the artifact names `invalid-field`. -/
def invalidFieldCondition : String :=
  SpecAMQP.Client.Session.invalidFieldCondition

/-- The `amqp-error` choice the artifact names `illegal-state`. -/
def illegalStateCondition : String :=
  SpecAMQP.Client.Session.illegalStateCondition

/-- The `session-error` choice the artifact names `unattached-handle`. -/
def unattachedHandleCondition : String :=
  declaredCondition "session-error" "unattached-handle"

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

/-- The channel every operation in these checks runs on. -/
def transferChannel : Nat := SpecAMQP.Spec.Session.startChannel

/-- The links the transfer checks attach. -/
def outboundName : String := "outbound"
def inboundName : String := "inbound"
def absentName : String := "absent"

/-- The second channel a foreign session is created on. -/
def otherChannel : Nat := 3

/-- The `data` section's payload. -/
def messageBytes : Octets := #[0xde, 0xad, 0xbe, 0xef]

/-- The delivery identity the caller supplies: id 7 and a three-octet tag. The
message-format is not a caller input. -/
def deliveryId : Nat := 7
def deliveryTag : Octets := #[0x01, 0x02, 0x03]

/-- The message format the freeform message model carries: AMQP 1.0 format 0. It is a
protocol constant the transfer layer writes, not a value the caller chooses. -/
def amqpMessageFormat : Nat := 0

def outboundDelivery : Delivery :=
  { deliveryId := some deliveryId, deliveryTag := some deliveryTag }

/-- The delivery with a caller-chosen id. -/
def deliveryWithId (id : Nat) : Delivery :=
  { outboundDelivery with deliveryId := some id }

/-- The tag that exceeds the binary type's 32-octet bound. -/
def oversizedTag : Octets := (List.replicate 33 (0 : UInt8)).toArray

/-- The empty message: no sections, so no encoded octets, carried by one zero-length
chunk. -/
def emptyMessage : Message := { sections := [] }

/-- The message the caller transfers: one `data` section whose descriptor is read from the
declared surface. -/
def dataMessage : Except String Message := do
  let descriptor ← descriptorOf "data"
  .ok { sections := [.described descriptor (.binary messageBytes)] }

/-- The octets a caller computes for its own boundaries. -/
def encodedOf (message : Message) : Except String Octets :=
  match SpecAMQP.Client.encodeMessage message with
  | .ok bytes => .ok bytes
  | .error refusal => .error s!"the caller could not encode its message: {refusal.message}"

/-- One frame on a channel, as this endpoint writes it: no extended header, an AMQP
type, the performative as the body, and the chunk as the payload. -/
def frameOn (channel : Nat) (body : SpecAMQP.Spec.Codec.Value) (payload : Octets) :
    SpecAMQP.Spec.Frame.Frame :=
  { doff := 2
    frameType := .amqp
    channel := channel
    extended := #[]
    body := some body
    payload := payload }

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

/-- One binary field of a frame's performative body. -/
def parsedBinary (frame : SpecAMQP.Spec.Frame.Frame) (typeName fieldName : String) :
    Except String Octets :=
  (fieldOfFrame frame typeName fieldName).bind (fun value =>
    match value with
    | .binary bytes => .ok bytes
    | _ => .error s!"the {typeName} frame's {fieldName} field is not binary data")

/-- The `role` field's boolean for a link endpoint, read from the generated choice table
rather than typed: `sender` and `receiver` are the two choices the declared type names. -/
def roleBool (role : LinkRole) : Bool :=
  match role with
  | .sender =>
      (SpecAMQP.Spec.Connection.choiceValue? "role" "sender").getD "false" == "true"
  | .receiver =>
      (SpecAMQP.Spec.Connection.choiceValue? "role" "receiver").getD "true" == "true"

/-- A role's name, for a failure's detail. -/
def roleName : LinkRole → String
  | .sender => "sender"
  | .receiver => "receiver"

/-- The frame a check expects is the performative it names on the channel it names. -/
def frameShape (frame : SpecAMQP.Spec.Frame.Frame) (expectedType : String)
    (expectedChannel : Nat) : Except String String := do
  let name ← performativeName frame
  if name ≠ expectedType then
    .error s!"the frame carries {name}, and {expectedType} was expected"
  else if frame.channel ≠ expectedChannel then
    .error s!"the frame carries channel {frame.channel}, and {expectedChannel} was expected"
  else .ok s!"{name} on channel {frame.channel}"

/-- The frame's body, which is what the peer's step takes. -/
def frameBody (frame : SpecAMQP.Spec.Frame.Frame) :
    Except String SpecAMQP.Spec.Codec.Value :=
  match frame.body with
  | some body => .ok body
  | none => .error "the frame carries no performative body"

/-- The emitted octets of one operation are exactly the octets `Spec.Frame.writeFrame`
produces for the frame the operation's inputs describe. -/
def writerMatches (expected : SpecAMQP.Spec.Frame.Frame) (emitted : Octets) :
    Except String String := do
  let written ← writtenOctets expected
  if written == emitted then .ok s!"{written.size} octets"
  else
    .error s!"the emitted buffer is {emitted.size} octets, and the frame writer produces \
      {written.size} for the expected frame"

/-- The channel buffers one operation emitted, in order. -/
def buffersOf {Notification : Type} (effects : List (Effect Notification)) : List Octets :=
  effects.filterMap (fun effect =>
    match effect with
    | .octets data => some data
    | _ => none)

/-- The one channel buffer an operation emitted, which is the frame it wrote. -/
def singleFrame (buffers : List Octets) : Except String Octets :=
  match buffers with
  | [data] => .ok data
  | [] => .error "the request emitted no channel octets"
  | bytes =>
      .error s!"the request emitted {bytes.length} channel buffers, and one frame was \
        expected"

/-- The declared type a delivery state's descriptor names, refused unless that type
provides `delivery-state`. Reading the metadata rather than matching a fixed list keeps
every declared delivery state — including the transaction layer's — admissible. -/
def deliveryStateType (value : SpecAMQP.Spec.Codec.Value) : Except String String :=
  match value with
  | .described descriptor _ =>
      match SpecAMQP.Spec.Frame.typeOfDescriptor descriptor with
      | some declaration =>
          if declaration.provides.contains "delivery-state" then .ok declaration.name
          else
            .error s!"the described value is a {declaration.name}, whose declared type \
              does not provide delivery-state"
      | none => .error "the described value's descriptor names no declared type"
  | other =>
      .error s!"the value is a {SpecAMQP.Spec.Codec.typeName other}, and a delivery state \
        is a described value"

/-- Offer one request to a client link, as an application does, with the session that
owns it. -/
def offerLink (session : ClientSession) (link : ClientLink)
    (request : SpecAMQP.Client.Link.Request) :
    Except SpecAMQP.Client.Link.Refusal
      (ClientLink × List (Effect SpecAMQP.Client.Link.Notification)) :=
  SpecAMQP.Client.Link.Link.step session link (Event.request request)

/-- Offer one request to a client transfer engine, as an application does. -/
def offerTransfer (session : ClientSession) (link : ClientLink) (engine : ClientTransfer)
    (request : TransferRequest) :
    Except TransferRefusal (ClientTransfer × List (Effect TransferNotification)) :=
  SpecAMQP.Client.Transfer.Transfer.step session link engine (Event.request request)

/-- Offer one request to a client disposition engine, as an application does. -/
def offerDisposition (session : ClientSession) (engine : ClientDisposition)
    (request : DispositionRequest) :
    Except DispositionRefusal (ClientDisposition × List (Effect DispositionNotification)) :=
  SpecAMQP.Client.Disposition.Disposition.step session engine (Event.request request)

/-- Begin a session on the given channel. -/
def begunSession (channel : Nat) : Except String ClientSession := do
  let session ←
    match SpecAMQP.Client.Session.Session.new channel with
    | .ok session => .ok session
    | .error refusal => .error s!"the caller's session was refused: {refusal.message}"
  match SpecAMQP.Client.Session.Session.step session
      (Event.request (.begin 0 5000 5000)) with
  | .ok (begun, _) => .ok begun
  | .error refusal => .error s!"the begin request was refused: {refusal.message}"

/-- Attach a link under a name and role, and report the link table, the handle the
emitted attach frame carried, and that parsed frame. -/
def attachLink (session : ClientSession) (link : ClientLink) (name : String)
    (role : LinkRole) :
    Except String (ClientLink × Nat × SpecAMQP.Spec.Frame.Frame) := do
  let (attached, effects) ←
    match offerLink session link (.attach name role 0) with
    | .ok result => .ok result
    | .error refusal => .error s!"the attach request was refused: {refusal.message}"
  let octets ← singleFrame (buffersOf effects)
  let frame ← readOneFrame octets
  let handle ← parsedNat frame "attach" "handle"
  .ok (attached, handle, frame)

/-- What a transfer check holds after its setup: the session, the attached sender link
and the handle its attach frame carried, the engine, and the message with its encoded
octets. -/
structure TransferSetup where
  session : ClientSession
  link : ClientLink
  handle : Nat
  attachFrame : SpecAMQP.Spec.Frame.Frame
  engine : ClientTransfer
  message : Message
  encoded : Octets

/-- Begin a session, attach a sender link, and encode the message the caller transfers. -/
def senderSetup : Except String TransferSetup := do
  let session ← begunSession transferChannel
  let link := SpecAMQP.Client.Link.Link.new session
  let (attached, handle, attachFrame) ← attachLink session link outboundName .sender
  let message ← dataMessage
  let encoded ← encodedOf message
  .ok { session, link := attached, handle, attachFrame,
        engine := SpecAMQP.Client.Transfer.Transfer.new session, message, encoded }

/-- The expected transfer body for one chunk: `handle`, the delivery identity, the fixed
AMQP 1.0 message format, the settled flag, and `more` in their declared order, and — for
an abort — the nulls of the optional fields that precede `aborted` and the flag itself. -/
def expectedTransferBody (handle : Nat) (delivery : Delivery) (settled more aborted : Bool) :
    Except String SpecAMQP.Spec.Codec.Value := do
  let id ←
    match delivery.deliveryId with
    | some id => .ok id
    | none => .error "the delivery has no id"
  let tag ←
    match delivery.deliveryTag with
    | some tag => .ok tag
    | none => .error "the delivery has no tag"
  let items :=
    [.uint handle, .uint id, .binary tag, .uint amqpMessageFormat, .boolean settled,
     .boolean more]
  performativeBody "transfer"
    (if aborted then items ++ [.null, .null, .null, .boolean true] else items)

/-- The findings a caller makes about a transfer request it expects to be refused: the
refusal, the condition and reason class it names, and the absence of any emitted octets. -/
def transferRefusalFindings (label condition reasonClass : String)
    (result : Except TransferRefusal (ClientTransfer × List (Effect TransferNotification))) :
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
    checked s!"{label} is refused as {reasonClass}"
      (match result with
       | .error refusal =>
           if refusal.reasonClass == reasonClass then .ok refusal.reasonClass
           else .error s!"the refusal reason class is {refusal.reasonClass}, and \
             {reasonClass} was expected"
       | .ok _ =>
           .error "the request was accepted, so no refusal reason class was reported"),
    checked s!"{label} emits no channel octets"
      (match result with
       | .error _ => .ok "no effects"
       | .ok (_, effects) =>
           if (buffersOf effects).isEmpty then
             .error "the request was accepted, and a refusal was expected"
           else
             .error s!"{(buffersOf effects).length} channel buffer(s) were emitted") ]

/-- The findings a caller makes about a disposition request it expects to be refused. -/
def dispositionRefusalFindings (label condition reasonClass : String)
    (result : Except DispositionRefusal
      (ClientDisposition × List (Effect DispositionNotification))) : List Finding :=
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
    checked s!"{label} is refused as {reasonClass}"
      (match result with
       | .error refusal =>
           if refusal.reasonClass == reasonClass then .ok refusal.reasonClass
           else .error s!"the refusal reason class is {refusal.reasonClass}, and \
             {reasonClass} was expected"
       | .ok _ =>
           .error "the request was accepted, so no refusal reason class was reported"),
    checked s!"{label} emits no channel octets"
      (match result with
       | .error _ => .ok "no effects"
       | .ok (_, effects) =>
           if (buffersOf effects).isEmpty then
             .error "the request was accepted, and a refusal was expected"
           else
             .error s!"{(buffersOf effects).length} channel buffer(s) were emitted") ]

/-- A valid transfer's emission, observed through the same buffer detector the refusal
checks use. -/
def transferControlFinding (label : String)
    (result : Except TransferRefusal (ClientTransfer × List (Effect TransferNotification))) :
    Finding :=
  checked label
    (match result with
     | .error refusal =>
         .error s!"the control transfer was refused: {refusal.condition} {refusal.message}"
     | .ok (_, effects) =>
         match buffersOf effects with
         | [_] => .ok "1 frame"
         | buffers => .error s!"{buffers.length} frame(s) were emitted, and one was expected")

/-- A valid disposition's emission, observed through the same buffer detector the refusal
checks use. -/
def dispositionControlFinding (label : String)
    (result : Except DispositionRefusal
      (ClientDisposition × List (Effect DispositionNotification))) : Finding :=
  checked label
    (match result with
     | .error refusal =>
         .error s!"the control disposition was refused: {refusal.condition} \
           {refusal.message}"
     | .ok (_, effects) =>
         match buffersOf effects with
         | [_] => .ok "1 frame"
         | buffers => .error s!"{buffers.length} frame(s) were emitted, and one was expected")

/-- The transfer a control check sends: the whole message in one chunk on the attached
sender link. -/
def validTransfer (setup : TransferSetup) :
    Except TransferRefusal (ClientTransfer × List (Effect TransferNotification)) :=
  offerTransfer setup.session setup.link setup.engine
    (.transfer outboundName .sender outboundDelivery false setup.message [setup.encoded.size])

/-- A refused transfer check with its own session and link, plus the valid control that
runs in the same check and through the same detector. -/
def transferRefusalCase (label condition reasonClass : String)
    (request : TransferSetup →
      Except TransferRefusal (ClientTransfer × List (Effect TransferNotification))) :
    Except String (List Finding) := do
  let setup ← senderSetup
  let refused := request setup
  let control := validTransfer setup
  .ok (transferRefusalFindings label condition reasonClass refused
    ++ [transferControlFinding
          s!"a valid transfer in the same run emits one frame (control for {label})" control])

/-! ## The loopback peer: the specification's session machine over the emitted octets

The peer is the specification's own session in the state a begin exchange leaves, and it
is fed the client's actual attach and transfer frames. The client's begin is not replayed:
the peer's mapped state is the state that begin would have left, and its incoming channel
is the channel the scenario's session sends on.
-/

/-- The specification's peer session, in the state its own begin exchange leaves. -/
def peerMapped : PeerSession :=
  SpecAMQP.Spec.Protocol.sessionOf (SpecAMQP.Spec.Session.Session.atState .mapped)

/-- Hand one performative and its payload to the loopback peer. -/
def stepPeer (peer : PeerSession) (channel : Nat) (body : SpecAMQP.Spec.Codec.Value)
    (payload : Octets) : Except String PeerSession :=
  match SpecAMQP.Spec.Protocol.step peer false channel body payload with
  | .ok next => .ok next
  | .error refusal =>
      .error s!"the specification's peer refused the frame: {refusal.detail}"

/-- The peer's link for a name it received an attach for: the peer is the link's receiver,
so the received attach named this endpoint's peer's role. -/
def peerLinkOf (peer : PeerSession) (name : String) :
    Option SpecAMQP.Spec.WidenedLink :=
  peer.links { name := name, localRole := .receiver }

/-! ## A single transfer carries the whole message -/

/-- The transfer of a whole message: the frame's payload is the encoded octets, and every
metadata field is bound to the caller's input and to the handle the attach frame carried. -/
def singleTransferSteps : Except String (List Finding) := do
  let setup ← senderSetup
  let (_, effects) ←
    match validTransfer setup with
    | .ok result => .ok result
    | .error refusal => .error s!"the transfer request was refused: {refusal.message}"
  let octets ← singleFrame (buffersOf effects)
  let frame ← readOneFrame octets
  let expectedBody ← expectedTransferBody setup.handle outboundDelivery false false false
  let expected := frameOn transferChannel expectedBody setup.encoded
  .ok
    [ checked "a single-chunk transfer emits one frame buffer"
        (if octets.size > 0 then .ok s!"{octets.size} octets"
         else .error "the emitted frame buffer is empty"),
      checked "the emitted frame is a transfer performative on the caller's channel"
        (frameShape frame "transfer" transferChannel),
      checked "the transfer's payload is the whole encoded message"
        (if frame.payload == setup.encoded then .ok s!"{frame.payload.size} octets"
         else
           .error s!"the payload is {frame.payload.size} octets, and the encoded message \
             is {setup.encoded.size}"),
      checked "the transfer names the caller's delivery-id"
        (parsedNat frame "transfer" "delivery-id" |>.bind (fun id =>
          if id == deliveryId then .ok s!"delivery {id}"
          else .error s!"the frame names delivery {id}, and {deliveryId} was expected")),
      checked "the transfer names the caller's delivery-tag"
        (parsedBinary frame "transfer" "delivery-tag" |>.bind (fun tag =>
          if tag == deliveryTag then .ok s!"tag {tag.size} octet(s)"
          else
            .error s!"the frame's tag is {tag.size} octet(s), and {deliveryTag.size} were \
              expected")),
      checked "the transfer declares the AMQP 1.0 message-format 0"
        (parsedNat frame "transfer" "message-format" |>.bind (fun format =>
          if format == amqpMessageFormat then .ok s!"format {format}"
          else
            .error s!"the frame names format {format}, and {amqpMessageFormat} was               expected")),
      checked "the transfer carries the caller's settled flag"
        (parsedBool frame "transfer" "settled" |>.bind (fun settled =>
          if settled == false then .ok "settled false"
          else .error "the frame sets settled, and the caller asked for false")),
      checked "a final transfer does not set more"
        (parsedBool frame "transfer" "more" |>.bind (fun more =>
          if more then .error "the final transfer sets more"
          else .ok "more unset")),
      checked "the transfer names the handle the link's attach frame carried"
        (parsedNat frame "transfer" "handle" |>.bind (fun handle =>
          if handle == setup.handle then .ok s!"handle {handle}"
          else
            .error s!"the transfer names handle {handle}, and the attach frame names \
              {setup.handle}")),
      checked "the transfer's octets are the frame writer's octets for that frame"
        (writerMatches expected octets) ]

/-! ## A chunked transfer preserves the caller's boundaries, order, and continuation -/

/-- The three-chunk series: every frame's payload is the slice at its boundary, the slices
concatenate to the encoded message, `more` is set on every frame but the last, and the
delivery identity and handle are the ones the caller supplied on every frame. -/
def chunkedTransferSteps : Except String (List Finding) := do
  let setup ← senderSetup
  if setup.encoded.size < 3 then
    .error s!"the encoded message is {setup.encoded.size} octets, and this check needs at \
      least three to split"
  let boundaries := [1, 1, setup.encoded.size - 2]
  let (_, effects) ←
    match offerTransfer setup.session setup.link setup.engine
        (.transfer outboundName .sender outboundDelivery false setup.message boundaries) with
    | .ok result => .ok result
    | .error refusal => .error s!"the chunked transfer request was refused: {refusal.message}"
  let buffers := buffersOf effects
  let frames ← buffers.mapM readOneFrame
  let slices :=
    [setup.encoded.extract 0 1, setup.encoded.extract 1 2,
     setup.encoded.extract 2 setup.encoded.size]
  let expectedBodies ←
    [true, true, false].mapM (fun more =>
      expectedTransferBody setup.handle outboundDelivery false more false)
  let expectedFrames :=
    expectedBodies.zip slices |>.map (fun (body, payload) =>
      frameOn transferChannel body payload)
  let writerChecks :=
    expectedFrames.zip buffers |>.map (fun (expected, emitted) =>
      writerMatches expected emitted)
  let identified := frames.mapM (fun frame => do
    let id ← parsedNat frame "transfer" "delivery-id"
    let tag ← parsedBinary frame "transfer" "delivery-tag"
    let format ← parsedNat frame "transfer" "message-format"
    .ok (id, tag, format))
  let moreFlags := frames.mapM (fun frame => parsedBool frame "transfer" "more")
  let handles := frames.mapM (fun frame => parsedNat frame "transfer" "handle")
  let payloads := frames.map (fun frame => frame.payload)
  .ok
    [ checked "the chunked transfer emits one frame per requested boundary"
        (if frames.length == boundaries.length then .ok s!"{frames.length} frame(s)"
         else
           .error s!"{frames.length} frame(s) were emitted for {boundaries.length} \
             boundaries"),
      checked "every emitted frame is a transfer on the caller's channel"
        (frames.mapM (fun frame => frameShape frame "transfer" transferChannel) |>.map
          (fun details => s!"{details.length} frame(s)")),
      checked "each frame's payload length is the boundary the caller requested"
        (if payloads.map (fun payload => payload.size) == boundaries then
           .ok s!"sizes {boundaries}"
         else
           .error s!"the emitted payload sizes are {payloads.map (fun payload => payload.size)}, \
             and the boundaries are {boundaries}"),
      checked "each frame's payload is the slice at that boundary"
        (if payloads == slices then .ok s!"{slices.map (fun slice => slice.size)} octets"
         else
           .error s!"the emitted payloads are {payloads.map (fun slice => slice.size)} \
             octets, and the boundaries name {slices.map (fun slice => slice.size)}"),
      checked "the payload slices concatenate to the encoded message"
        (if payloads.foldl (· ++ ·) #[] == setup.encoded then
           .ok s!"{setup.encoded.size} octets"
         else .error "the emitted payloads do not concatenate to the encoded message"),
      checked "every non-final transfer sets more and the final one does not"
        (moreFlags.bind (fun flags =>
          if flags == [true, true, false] then .ok "more, more, then complete"
          else .error s!"the more flags are {flags}, and [true, true, false] was expected")),
      checked "every transfer names the caller's delivery identity"
        (identified.bind (fun entries =>
          if entries.all (fun entry => entry == (deliveryId, deliveryTag, amqpMessageFormat)) then
            .ok s!"delivery {deliveryId}, a {deliveryTag.size}-octet tag, format \
              {amqpMessageFormat}"
          else
            .error s!"the frames name {entries.length} entr(ies) that differ from delivery \
              {deliveryId}, the caller's tag, and format {amqpMessageFormat}")),
      checked "every transfer names the handle the link's attach frame carried"
        (handles.bind (fun entries =>
          if entries.all (fun entry => entry == setup.handle) then
            .ok s!"handle {setup.handle}"
          else .error s!"the frames name handles {entries}, and {setup.handle} was expected")),
      checked "every transfer's octets are the frame writer's octets for that frame"
        (writerChecks.mapM (fun check => check) |>.map
          (fun details => s!"{details.length} frame(s)")) ]

/-! ## A settled transfer series carries the caller's settlement on every frame -/

/-- A caller that settled its deliveries gets a series that says so on every frame: each
frame's `settled` field is the caller's decision, bound to the parsed field rather than to
a typed truth, and each frame's octets are the frame writer's for the body and boundary
the caller named. -/
def settledTransferSteps : Except String (List Finding) := do
  let setup ← senderSetup
  if setup.encoded.size < 2 then
    .error s!"the encoded message is {setup.encoded.size} octets, and this check needs \
      two to split"
  let boundaries := [1, setup.encoded.size - 1]
  let (_, effects) ←
    match offerTransfer setup.session setup.link setup.engine
        (.transfer outboundName .sender outboundDelivery true setup.message boundaries) with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the settled transfer request was refused: {refusal.condition} \
          {refusal.message}"
  let buffers := buffersOf effects
  let frames ← buffers.mapM readOneFrame
  let settledFlags := frames.mapM (fun frame => parsedBool frame "transfer" "settled")
  let slices :=
    [setup.encoded.extract 0 1, setup.encoded.extract 1 setup.encoded.size]
  let expectedBodies ←
    [true, false].mapM (fun more =>
      expectedTransferBody setup.handle outboundDelivery true more false)
  let expectedFrames :=
    expectedBodies.zip slices |>.map (fun (body, payload) =>
      frameOn transferChannel body payload)
  let writerChecks :=
    expectedFrames.zip buffers |>.map (fun (expected, emitted) =>
      writerMatches expected emitted)
  .ok
    [ checked "a settled two-chunk transfer emits one frame per requested boundary"
        (if frames.length == boundaries.length then .ok s!"{frames.length} frame(s)"
         else
           .error s!"{frames.length} frame(s) were emitted for {boundaries.length} \
             boundaries"),
      checked "every frame of a settled series carries the caller's settled flag"
        (settledFlags.bind (fun flags =>
          if flags.length == boundaries.length && flags.all (fun bit => bit) then
            .ok s!"{flags.length} settled frame(s)"
          else
            .error s!"the settled flags are {flags}, and every one of the \
              {boundaries.length} frames was expected to set settled")),
      checked "every settled frame's octets are the frame writer's octets for that frame"
        (writerChecks.mapM (fun check => check) |>.map
          (fun details => s!"{details.length} frame(s)")) ]

/-! ## An aborted delivery is terminated and discarded by the peer -/

/-- The first transfer leaves the delivery in progress at the in-memory peer, and the abort
frame clears it; the client reports the abort, and the abort frame names the same identity,
sets `aborted`, does not set `more`, and carries no payload. -/
def abortSteps : Except String (List Finding) := do
  let setup ← senderSetup
  if setup.encoded.size < 2 then
    .error s!"the encoded message is {setup.encoded.size} octets, and this check needs two \
      to split"
  let boundaries := [1, setup.encoded.size - 1]
  let (_, transferEffects) ←
    match offerTransfer setup.session setup.link setup.engine
        (.transfer outboundName .sender outboundDelivery false setup.message boundaries) with
    | .ok result => .ok result
    | .error refusal => .error s!"the transfer request was refused: {refusal.message}"
  let firstOctets ← singleFrame ((buffersOf transferEffects).take 1)
  let firstFrame ← readOneFrame firstOctets
  let attachBody ← frameBody setup.attachFrame
  let peerAfterAttach ← stepPeer peerMapped transferChannel attachBody #[]
  let firstBody ← frameBody firstFrame
  let peerAfterFirst ← stepPeer peerAfterAttach transferChannel firstBody firstFrame.payload
  let heldBefore :=
    (peerLinkOf peerAfterFirst outboundName).bind (fun link => link.delivery)
  let (_, abortEffects) ←
    match offerTransfer setup.session setup.link setup.engine
        (.abort outboundName .sender outboundDelivery false) with
    | .ok result => .ok result
    | .error refusal => .error s!"the abort request was refused: {refusal.message}"
  let abortOctets ← singleFrame (buffersOf abortEffects)
  let abortFrame ← readOneFrame abortOctets
  let abortBody ← frameBody abortFrame
  let peerAfterAbort ← stepPeer peerAfterFirst transferChannel abortBody abortFrame.payload
  let heldAfter := (peerLinkOf peerAfterAbort outboundName).bind (fun link => link.delivery)
  let expectedBody ← expectedTransferBody setup.handle outboundDelivery false false true
  let expected := frameOn transferChannel expectedBody #[]
  let abortedNotifications := abortEffects.filterMap (fun effect =>
    match effect with
    | .notification (.aborted id) => some id
    | _ => none)
  .ok
    [ checked "the peer accepts the client's actual attach"
        (if (peerLinkOf peerAfterAttach outboundName).isSome then .ok outboundName
         else .error "the peer holds no link for the attach"),
      checked "the first transfer leaves the delivery in progress at the peer"
        (match heldBefore with
         | some delivery =>
             if delivery.id == deliveryId then .ok s!"delivery {delivery.id}"
             else
               .error s!"the peer holds delivery {delivery.id}, and {deliveryId} was \
                 expected"
         | none => .error "the peer holds no delivery after the first transfer"),
      checked "the abort frame is a transfer on the caller's channel"
        (frameShape abortFrame "transfer" transferChannel),
      checked "the abort frame names the terminated delivery"
        (parsedNat abortFrame "transfer" "delivery-id" |>.bind (fun id =>
          if id == deliveryId then .ok s!"delivery {id}"
          else
            .error s!"the abort names delivery {id}, and {deliveryId} was expected")),
      checked "the abort frame sets aborted"
        (parsedBool abortFrame "transfer" "aborted" |>.bind (fun aborted =>
          if aborted then .ok "aborted"
          else .error "the abort frame does not set aborted")),
      checked "the abort frame does not set more"
        (parsedBool abortFrame "transfer" "more" |>.bind (fun more =>
          if more then .error "the abort frame sets more"
          else .ok "more unset")),
      checked "the abort frame carries no payload"
        (if abortFrame.payload.isEmpty then .ok "empty payload"
         else
           .error s!"the abort frame carries {abortFrame.payload.size} payload octet(s)"),
      checked "the abort frame's octets are the frame writer's octets for that frame"
        (writerMatches expected abortOctets),
      checked "the peer discards the aborted delivery"
        (match heldAfter with
         | none => .ok "no delivery in progress"
         | some delivery =>
             .error s!"the peer still holds delivery {delivery.id} after the abort"),
      checked "the client reports the aborted delivery"
        (if abortedNotifications == [deliveryId] then .ok s!"delivery {deliveryId}"
         else
           .error s!"the abort's notifications are {abortedNotifications}, and \
             [{deliveryId}] was expected") ]

/-! ## Boundary edge cases: an empty tag, an empty message, and a zero-length chunk -/

/-- An empty binary delivery-tag is accepted, and the frame carries that empty tag among
the caller's other identity fields. -/
def emptyTagSteps : Except String (List Finding) := do
  let setup ← senderSetup
  let emptyTagDelivery := { outboundDelivery with deliveryTag := some #[] }
  let (_, effects) ←
    match offerTransfer setup.session setup.link setup.engine
        (.transfer outboundName .sender emptyTagDelivery false setup.message
          [setup.encoded.size]) with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the empty-tag transfer was refused: {refusal.condition} {refusal.message}"
  let octets ← singleFrame (buffersOf effects)
  let frame ← readOneFrame octets
  let expectedBody ← expectedTransferBody setup.handle emptyTagDelivery false false false
  .ok
    [ checked "a transfer with an empty binary tag is accepted and emits one frame"
        (if octets.size > 0 then .ok s!"{octets.size} octets"
         else .error "the emitted frame buffer is empty"),
      checked "the frame's delivery-tag field is the caller's empty tag"
        (parsedBinary frame "transfer" "delivery-tag" |>.bind (fun tag =>
          if tag == #[] then .ok "0 octets"
          else
            .error s!"the frame's tag is {tag.size} octet(s), and the empty tag was \
              expected")),
      checked "the empty-tag frame's octets are the frame writer's octets for that frame"
        (writerMatches (frameOn transferChannel expectedBody setup.encoded) octets) ]

/-- An empty message encoded to no octets is carried by one zero-length chunk: one frame,
no payload, and `more` unset. -/
def emptyMessageChunkSteps : Except String (List Finding) := do
  let setup ← senderSetup
  let (_, effects) ←
    match offerTransfer setup.session setup.link setup.engine
        (.transfer outboundName .sender outboundDelivery false emptyMessage [0]) with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the zero-length chunk was refused: {refusal.condition} {refusal.message}"
  let octets ← singleFrame (buffersOf effects)
  let frame ← readOneFrame octets
  let expectedBody ← expectedTransferBody setup.handle outboundDelivery false false false
  .ok
    [ checked "an empty message with a zero-length chunk emits one transfer"
        (frameShape frame "transfer" transferChannel),
      checked "the zero-length chunk's frame carries no payload"
        (if frame.payload.isEmpty then .ok "0 octets"
         else
           .error s!"the frame carries {frame.payload.size} payload octet(s)"),
      checked "the zero-length chunk is the final transfer"
        (parsedBool frame "transfer" "more" |>.bind (fun more =>
          if more then .error "the zero-length final transfer sets more"
          else .ok "more unset")),
      checked "the zero-length chunk's frame is the frame writer's frame"
        (writerMatches (frameOn transferChannel expectedBody #[]) octets) ]

/-- A zero-length chunk followed by the whole message emits both frames in order: the empty
slice first with `more`, then the encoded octets without it. -/
def mixedZeroChunkSteps : Except String (List Finding) := do
  let setup ← senderSetup
  let (_, effects) ←
    match offerTransfer setup.session setup.link setup.engine
        (.transfer outboundName .sender outboundDelivery false setup.message
          [0, setup.encoded.size]) with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the mixed zero-length series was refused: {refusal.condition} \
          {refusal.message}"
  let buffers := buffersOf effects
  match buffers with
  | [firstOctets, secondOctets] => do
      let first ← readOneFrame firstOctets
      let second ← readOneFrame secondOctets
      let firstMore ← parsedBool first "transfer" "more"
      let secondMore ← parsedBool second "transfer" "more"
      .ok
        [ checked "the empty chunk is the first frame and carries no payload"
            (if first.payload.isEmpty then .ok "0 octets"
             else
               .error s!"the first frame carries {first.payload.size} payload octet(s)"),
          checked "the first frame sets more"
            (if firstMore then .ok "more"
             else .error "the empty non-final frame does not set more"),
          checked "the second frame carries the whole encoded message"
            (if second.payload == setup.encoded then
               .ok s!"{second.payload.size} octets"
             else
               .error s!"the second frame carries {second.payload.size} octets, and the \
                 encoded message is {setup.encoded.size}"),
          checked "the second frame does not set more"
            (if secondMore then .error "the final frame sets more"
             else .ok "more unset") ]
  | other =>
      .ok [ failed "a zero-length chunk mixed with the whole message emits two frames"
              s!"{other.length} frame(s) were emitted, and two were expected" ]

/-! ## A caller's chunk boundaries are checked before anything is written -/

/-- A delivery-tag longer than the binary type's 32 octets is refused as malformed. -/
def oversizedTagCase : Except String (List Finding) :=
  transferRefusalCase "the transfer with a 33-octet delivery-tag"
    invalidFieldCondition "malformed"
    (fun setup =>
      offerTransfer setup.session setup.link setup.engine
        (.transfer outboundName .sender
          { outboundDelivery with deliveryTag := some oversizedTag }
          false setup.message [setup.encoded.size]))

/-- A delivery-id outside the four-octet `uint` form is refused as malformed. -/
def outOfRangeDeliveryIdCase : Except String (List Finding) :=
  transferRefusalCase "the transfer with an out-of-range delivery-id"
    invalidFieldCondition "malformed"
    (fun setup =>
      offerTransfer setup.session setup.link setup.engine
        (.transfer outboundName .sender (deliveryWithId (2 ^ 32)) false setup.message
          [setup.encoded.size]))

/-- A transfer without a delivery-id is refused, because a delivery's first transfer must
carry one. -/
def missingDeliveryIdCase : Except String (List Finding) :=
  transferRefusalCase "the transfer with no delivery-id" invalidFieldCondition "malformed"
    (fun setup =>
      offerTransfer setup.session setup.link setup.engine
        (.transfer outboundName .sender { outboundDelivery with deliveryId := none }
          false setup.message [setup.encoded.size]))

/-- A transfer without a delivery-tag is refused. -/
def missingDeliveryTagCase : Except String (List Finding) :=
  transferRefusalCase "the transfer with no delivery-tag" invalidFieldCondition "malformed"
    (fun setup =>
      offerTransfer setup.session setup.link setup.engine
        (.transfer outboundName .sender { outboundDelivery with deliveryTag := none }
          false setup.message [setup.encoded.size]))

/-- An abort without a delivery-id is refused, because the abort frame names the delivery
it terminates. -/
def missingAbortIdCase : Except String (List Finding) :=
  transferRefusalCase "the abort with no delivery-id" invalidFieldCondition "malformed"
    (fun setup =>
      offerTransfer setup.session setup.link setup.engine
        (.abort outboundName .sender { outboundDelivery with deliveryId := none } false))

/-- A transfer whose boundary vector is empty is refused: it names no frame to write. -/
def noBoundariesCase : Except String (List Finding) :=
  transferRefusalCase "the transfer with no chunk boundaries" invalidFieldCondition "malformed"
    (fun setup =>
      offerTransfer setup.session setup.link setup.engine
        (.transfer outboundName .sender outboundDelivery false setup.message []))

/-- A boundary vector that sums to less than the encoded message is refused. -/
def boundaryShortfallCase : Except String (List Finding) :=
  transferRefusalCase "the transfer whose boundaries do not cover the message"
    invalidFieldCondition "malformed"
    (fun setup =>
      offerTransfer setup.session setup.link setup.engine
        (.transfer outboundName .sender outboundDelivery false setup.message
          [setup.encoded.size - 1]))

/-- A boundary vector that sums to more than the encoded message is refused. -/
def boundaryOvershootCase : Except String (List Finding) :=
  transferRefusalCase "the transfer whose boundaries overrun the message"
    invalidFieldCondition "malformed"
    (fun setup =>
      offerTransfer setup.session setup.link setup.engine
        (.transfer outboundName .sender outboundDelivery false setup.message
          [setup.encoded.size + 1]))

/-! ## The link a transfer names is resolved through the public link table -/

/-- A transfer on a link attached after another one names that link's own handle. The
first sender consumes the allocation's initial handle, so the target sender's attach frame
carries a nonzero handle; the request is then submitted through the public transfer
boundary. The target name belongs to this check alone, so no other check's attach can
satisfy the request. Both operands of the assertion are parsed fields: the handle the
emitted transfer frame names and the handle this link's attach frame carried. -/
def transferHandleCase : Except String (List Finding) := do
  let handleZeroName : String := "handle-zero-link"
  let lookupOnlyName : String := "lookup-only-link"
  let session ← begunSession transferChannel
  let link := SpecAMQP.Client.Link.Link.new session
  let (withHandleZero, _, _) ← attachLink session link handleZeroName .sender
  let (attached, _, attachFrame) ← attachLink session withHandleZero lookupOnlyName .sender
  let message ← dataMessage
  let encoded ← encodedOf message
  let engine := SpecAMQP.Client.Transfer.Transfer.new session
  let result := offerTransfer session attached engine
    (.transfer lookupOnlyName .sender outboundDelivery false message [encoded.size])
  let attachHandle := parsedNat attachFrame "attach" "handle"
  let emittedHandle : Except String Nat := do
    let (_, effects) ←
      match result with
      | .ok accepted => .ok accepted
      | .error refusal =>
          .error s!"the transfer request was refused: {refusal.condition} {refusal.message}"
    let octets ← singleFrame (buffersOf effects)
    let frame ← readOneFrame octets
    let _ ← frameShape frame "transfer" transferChannel
    parsedNat frame "transfer" "handle"
  .ok
    [ checked "the transfer names the nonzero handle its link's attach frame carried"
        (attachHandle.bind (fun attachedHandle =>
          emittedHandle.bind (fun transferHandle =>
            if transferHandle != attachedHandle then
              .error s!"the transfer names handle {transferHandle}, and the link's attach \
                frame names handle {attachedHandle}"
            else if transferHandle == 0 then
              .error "the transfer names handle 0, and the link's attach frame carried a \
                nonzero handle"
            else .ok s!"handle {transferHandle}"))) ]

/-- A transfer naming a receiver link as its sender is refused as an illegal state. -/
def receiverLinkCase : Except String (List Finding) := do
  let session ← begunSession transferChannel
  let link := SpecAMQP.Client.Link.Link.new session
  let (receiverLink, _, _) ← attachLink session link inboundName .receiver
  let (bothLinks, _, _) ← attachLink session receiverLink outboundName .sender
  let engine := SpecAMQP.Client.Transfer.Transfer.new session
  let message ← dataMessage
  let encoded ← encodedOf message
  let refused := offerTransfer session bothLinks engine
    (.transfer inboundName .receiver outboundDelivery false message [encoded.size])
  let control := offerTransfer session bothLinks engine
    (.transfer outboundName .sender outboundDelivery false message [encoded.size])
  .ok
    (transferRefusalFindings "the transfer naming a receiver link as the sender"
       illegalStateCondition "illegalState" refused
     ++ [transferControlFinding
           "a valid transfer on the same session's sender link emits one frame" control])

/-- A transfer naming a link attached in the other role is refused as an unattached
handle, because the caller has no link of that name in the sender role. -/
def otherRoleNameCase : Except String (List Finding) :=
  transferRefusalCase "the transfer naming a name attached in the other role"
    unattachedHandleCondition "illegalState"
    (fun setup =>
      offerTransfer setup.session setup.link setup.engine
        (.transfer outboundName .receiver outboundDelivery false setup.message
          [setup.encoded.size]))

/-- A transfer naming a link the caller never attached is refused as an unattached
handle. -/
def unattachedNameCase : Except String (List Finding) :=
  transferRefusalCase "the transfer naming a link that is not attached"
    unattachedHandleCondition "illegalState"
    (fun setup =>
      offerTransfer setup.session setup.link setup.engine
        (.transfer absentName .sender outboundDelivery false setup.message
          [setup.encoded.size]))

/-- A transfer naming a link its detach released is refused as an unattached handle. The
control transfer is emitted before the detach, in the same check. -/
def releasedLinkCase : Except String (List Finding) := do
  let setup ← senderSetup
  let control := validTransfer setup
  let (detached, _) ←
    match offerLink setup.session setup.link (.detach outboundName) with
    | .ok result => .ok result
    | .error refusal => .error s!"the detach was refused: {refusal.message}"
  let refused := offerTransfer setup.session detached setup.engine
    (.transfer outboundName .sender outboundDelivery false setup.message
      [setup.encoded.size])
  .ok
    (transferRefusalFindings "the transfer naming a link released by its detach"
       unattachedHandleCondition "illegalState" refused
     ++ [transferControlFinding
           "a valid transfer before the detach emits one frame" control,
         checked "the detach leaves the link with no handle for the released name"
           (match SpecAMQP.Client.Link.Link.handleFor detached outboundName .sender with
            | none => .ok "no handle"
            | some handle =>
                .error s!"the detached link still reports handle {handle}")])

/-- A transfer whose session is not the one the link belongs to is refused as an illegal
state; the same request on the link's own session emits a frame in the same check. -/
def foreignSessionCase : Except String (List Finding) := do
  let setup ← senderSetup
  let otherSession ← begunSession otherChannel
  let otherEngine := SpecAMQP.Client.Transfer.Transfer.new otherSession
  let refused := offerTransfer otherSession setup.link otherEngine
    (.transfer outboundName .sender outboundDelivery false setup.message
      [setup.encoded.size])
  let control := validTransfer setup
  .ok
    (transferRefusalFindings "the transfer supplied a session other than the link's"
       illegalStateCondition "illegalState" refused
     ++ [transferControlFinding
           "the same transfer on the link's own session emits one frame" control])

/-! ## A disposition carries the caller's role, range, settlement, and delivery state -/

/-- A begun session and a disposition engine on its channel. -/
def dispositionSetup : Except String (ClientSession × ClientDisposition) := do
  let session ← begunSession transferChannel
  .ok (session, SpecAMQP.Client.Disposition.Disposition.new session)

/-- The `accepted` delivery state: its declared descriptor and an empty body. -/
def acceptedState : Except String SpecAMQP.Spec.Codec.Value := do
  let descriptor ← descriptorOf "accepted"
  .ok (.described descriptor (.list []))

/-- A transaction layer delivery state: the `transactional-state` descriptor and its
mandatory `txn-id`. -/
def transactionalState : Except String SpecAMQP.Spec.Codec.Value := do
  let descriptor ← descriptorOf "transactional-state"
  .ok (.described descriptor (.list [.binary #[0x2a, 0x2b]]))

/-- A described value whose declared type does not provide `delivery-state`. -/
def nonDeliveryState : Except String SpecAMQP.Spec.Codec.Value := do
  let descriptor ← descriptorOf "data"
  .ok (.described descriptor (.binary #[1, 2, 3]))

/-- The `rejected` delivery state without an error: its declared descriptor and an empty
field list, which omits the outcome's optional `error` field. -/
def rejectedState : Except String SpecAMQP.Spec.Codec.Value := do
  let descriptor ← descriptorOf "rejected"
  .ok (.described descriptor (.list []))

/-- The `rejected` delivery state carrying one `error` composite built from the supplied
condition symbol and description string in that order, with the optional `info` map
omitted. -/
def rejectedWithErrorState (condition description : String) :
    Except String SpecAMQP.Spec.Codec.Value := do
  let rejected ← descriptorOf "rejected"
  let error ← descriptorOf "error"
  .ok (.described rejected
    (.list [.described error (.list [.symbol condition, .string description])]))

/-- Parse a rejected delivery state's error composite: require a described `rejected`
outcome with one described `error` field whose field list is exactly
`[.symbol condition, .string description]`, and return both strings. Wrong constructors,
wrong counts, a wrong field type, and a present third or `info` field are refused with
the observed shape. -/
def rejectedErrorFields (state : SpecAMQP.Spec.Codec.Value) :
    Except String (String × String) :=
  match state with
  | .described stateDescriptor (.list fields) =>
      match SpecAMQP.Spec.Frame.typeOfDescriptor stateDescriptor with
      | some declaration =>
          if declaration.name ≠ "rejected" then
            .error s!"the delivery state is a {declaration.name}, and rejected was expected"
          else
            match fields with
            | [error] =>
                match error with
                | .described errorDescriptor (.list errorFields) =>
                    match SpecAMQP.Spec.Frame.typeOfDescriptor errorDescriptor with
                    | some errorDeclaration =>
                        if errorDeclaration.name ≠ "error" then
                          .error s!"the rejected state's field is a \
                            {errorDeclaration.name}, and error was expected"
                        else
                          match errorFields with
                          | [.symbol condition, .string description] =>
                              .ok (condition, description)
                          | other =>
                              .error s!"the error composite's fields are {repr other}, \
                                and [condition symbol, description string] (with info \
                                omitted) was expected"
                    | none =>
                        .error "the rejected state's error descriptor names no declared type"
                | other =>
                    .error s!"the rejected state's field is a \
                      {SpecAMQP.Spec.Codec.typeName other}, and a described error was \
                      expected"
            | other =>
                .error s!"the rejected state carries {other.length} field(s), and exactly \
                  one error field was expected"
      | none => .error "the delivery-state descriptor names no declared type"
  | other =>
      .error s!"the delivery state is a {SpecAMQP.Spec.Codec.typeName other}, and a \
        described rejected state was expected"

/-- The parsed disposition state of a round trip, refusing a trip that did not succeed. -/
def parsedDispositionState
    (trip : Except String
      (SpecAMQP.Spec.Frame.Frame × Octets × SpecAMQP.Spec.Frame.Frame)) :
    Except String SpecAMQP.Spec.Codec.Value := do
  let (frame, _, _) ← trip
  fieldOfFrame frame "disposition" "state"

/-- The expected disposition body for the fields the caller supplied. -/
def expectedDispositionBody (role : LinkRole) (first last : Nat) (settled : Bool)
    (state : Option SpecAMQP.Spec.Codec.Value) :
    Except String SpecAMQP.Spec.Codec.Value :=
  performativeBody "disposition"
    ([.boolean (roleBool role), .uint first, .uint last, .boolean settled] ++
      match state with
      | none => []
      | some value => [value])

/-- The expected disposition frame and the parsed observation of the emitted one. -/
def dispositionRoundTrip (session : ClientSession) (engine : ClientDisposition)
    (role : LinkRole) (first last : Nat) (settled : Bool)
    (state : Option SpecAMQP.Spec.Codec.Value) :
    Except String
      (SpecAMQP.Spec.Frame.Frame × Octets × SpecAMQP.Spec.Frame.Frame) := do
  let (_, effects) ←
    match offerDisposition session engine (.disposition role first last settled state) with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the disposition was refused: {refusal.condition} {refusal.message}"
  let octets ← singleFrame (buffersOf effects)
  let frame ← readOneFrame octets
  let body ← expectedDispositionBody role first last settled state
  .ok (frame, octets, frameOn transferChannel body #[])

/-- The findings a disposition round trip produces: the performative, channel, role,
first and last delivery, settlement, the supplied state and its declared type, and the
frame writer's octets. -/
def dispositionFindings (label : String) (role : LinkRole) (first last : Nat)
    (settled : Bool) (state : SpecAMQP.Spec.Codec.Value)
    (trip : Except String
      (SpecAMQP.Spec.Frame.Frame × Octets × SpecAMQP.Spec.Frame.Frame)) : List Finding :=
  [ checked s!"the {label} disposition emits one frame buffer"
      (match trip with
       | .ok (_, octets, _) =>
           if octets.size > 0 then .ok s!"{octets.size} octets"
           else .error "the emitted frame buffer is empty"
       | .error message => .error message),
    checked s!"the {label} disposition is a disposition performative on the caller's channel"
      (match trip with
       | .ok (frame, _, _) => frameShape frame "disposition" transferChannel
       | .error message => .error message),
    checked s!"the {label} disposition names the caller's role"
      (match trip with
       | .ok (frame, _, _) =>
           parsedBool frame "disposition" "role" |>.bind (fun bit =>
             if bit == roleBool role then .ok (roleName role)
             else
               .error s!"the role bit is {bit}, and {roleName role} ({roleBool role}) was \
                 expected")
       | .error message => .error message),
    checked s!"the {label} disposition names the caller's first delivery"
      (match trip with
       | .ok (frame, _, _) =>
           parsedNat frame "disposition" "first" |>.bind (fun parsed =>
             if parsed == first then .ok s!"delivery {parsed}"
             else .error s!"the first delivery is {parsed}, and {first} was expected")
       | .error message => .error message),
    checked s!"the {label} disposition names the caller's last delivery"
      (match trip with
       | .ok (frame, _, _) =>
           parsedNat frame "disposition" "last" |>.bind (fun parsed =>
             if parsed == last then .ok s!"delivery {parsed}"
             else .error s!"the last delivery is {parsed}, and {last} was expected")
       | .error message => .error message),
    checked s!"the {label} disposition carries the caller's settled flag"
      (match trip with
       | .ok (frame, _, _) =>
           parsedBool frame "disposition" "settled" |>.bind (fun bit =>
             if bit == settled then .ok s!"settled {bit}"
             else .error s!"the settled flag is {bit}, and {settled} was expected")
       | .error message => .error message),
    checked s!"the {label} disposition carries the caller's delivery state"
      (match trip with
       | .ok (frame, _, _) =>
           fieldOfFrame frame "disposition" "state" |>.bind (fun parsed =>
             if parsed == state then .ok "the supplied state"
             else .error "the parsed state is not the supplied delivery state")
       | .error message => .error message),
    checked s!"the {label} disposition's state names a declared delivery-state type"
      (match trip with
       | .ok (frame, _, _) =>
           (fieldOfFrame frame "disposition" "state").bind deliveryStateType
       | .error message => .error message),
    checked s!"the {label} disposition's octets are the frame writer's octets"
      (match trip with
       | .ok (_, octets, expected) => writerMatches expected octets
       | .error message => .error message) ]

/-- An accepted state is written and parsed back for a sender's range: the role, first and
last, settlement, and the supplied state are bound to the parsed frame. -/
def acceptedDispositionSteps : Except String (List Finding) := do
  let (session, engine) ← dispositionSetup
  let state ← acceptedState
  let trip := dispositionRoundTrip session engine .sender 7 9 true (some state)
  .ok (dispositionFindings "accepted" .sender 7 9 true state trip)

/-- The transaction layer's `transactional-state` is written and parsed back for a
receiver's single-delivery range, proving the metadata admits a declared delivery state
beyond the messaging outcomes. -/
def transactionalDispositionSteps : Except String (List Finding) := do
  let (session, engine) ← dispositionSetup
  let state ← transactionalState
  let trip := dispositionRoundTrip session engine .receiver 11 11 false (some state)
  .ok (dispositionFindings "transactional" .receiver 11 11 false state trip)

/-- The error condition symbol a rejected-with-error disposition carries. -/
def rejectedDispositionCondition : String := "synthetic:disposition-condition"

/-- The error description a rejected-with-error disposition carries. -/
def rejectedDispositionDescription : String := "synthetic disposition description"

/-- A rejected-with-error state and the old empty rejected state are written and parsed
back for a receiver's single-delivery range, binding the nested error's condition symbol
and description string to the supplied inputs and proving the optional info map is absent. -/
def rejectedDispositionSteps : Except String (List Finding) := do
  let (session, engine) ← dispositionSetup
  let condition := rejectedDispositionCondition
  let description := rejectedDispositionDescription
  let state ← rejectedWithErrorState condition description
  let trip := dispositionRoundTrip session engine .receiver 71 71 true (some state)
  .ok
    (dispositionFindings "rejected-with-error" .receiver 71 71 true state trip
     ++
     [ checked "the rejected-with-error disposition state is described rejected with one \
         error field"
         (do
           let parsed ← parsedDispositionState trip
           match parsed with
           | .described descriptor (.list fields) =>
               match SpecAMQP.Spec.Frame.typeOfDescriptor descriptor with
               | some declaration =>
                   if declaration.name ≠ "rejected" then
                     .error s!"the state is a {declaration.name}, and rejected was expected"
                   else
                     match fields with
                     | [.described errorDescriptor (.list _)] =>
                         match SpecAMQP.Spec.Frame.typeOfDescriptor errorDescriptor with
                         | some errorDeclaration =>
                             if errorDeclaration.name = "error" then
                               .ok "rejected with one described error field"
                             else
                               .error s!"the rejected state's field is a \
                                 {errorDeclaration.name}, and error was expected"
                         | none =>
                             .error "the rejected state's error descriptor names no \
                               declared type"
                     | other =>
                         .error s!"the rejected state carries {other.length} field(s), \
                           and exactly one described error field was expected"
               | none => .error "the state descriptor names no declared type"
           | other =>
               .error s!"the state is a {SpecAMQP.Spec.Codec.typeName other}, and a \
                 described rejected state was expected"),
       checked "the rejected-with-error disposition error carries the supplied condition \
           symbol"
         (do
           let parsed ← parsedDispositionState trip
           let (condition, _) ← rejectedErrorFields parsed
           if condition == rejectedDispositionCondition then
             .ok s!"condition {condition}"
           else
             .error s!"the rejected error's condition symbol is {repr condition}, and \
               {repr rejectedDispositionCondition} was supplied"),
       checked "the rejected-with-error disposition error carries the supplied description \
           string"
         (do
           let parsed ← parsedDispositionState trip
           let (_, description) ← rejectedErrorFields parsed
           if description == rejectedDispositionDescription then
             .ok s!"description {description}"
           else
             .error s!"the rejected error's description string is {repr description}, \
               and {repr rejectedDispositionDescription} was supplied"),
       checked "the rejected-with-error disposition error omits the optional info map"
         (do
           let parsed ← parsedDispositionState trip
           match parsed with
           | .described stateDescriptor (.list [error]) =>
               match SpecAMQP.Spec.Frame.typeOfDescriptor stateDescriptor with
               | some stateDeclaration =>
                   if stateDeclaration.name ≠ "rejected" then
                     .error s!"the state is a {stateDeclaration.name}, and rejected was \
                       expected"
                   else
                     match error with
                     | .described errorDescriptor (.list errorFields) =>
                         match SpecAMQP.Spec.Frame.typeOfDescriptor errorDescriptor with
                         | some errorDeclaration =>
                             if errorDeclaration.name ≠ "error" then
                               .error s!"the rejected state's field is a \
                                 {errorDeclaration.name}, and error was expected"
                             else
                               match errorFields with
                               | [.symbol condition, .string description] =>
                                   if condition == rejectedDispositionCondition &&
                                       description == rejectedDispositionDescription then
                                     .ok "the error composite carries exactly the \
                                       supplied condition symbol and description string \
                                       with info omitted"
                                   else
                                     .error s!"the rejected error carries condition \
                                       {repr condition} and description {repr description}, \
                                       and {repr rejectedDispositionCondition} with \
                                       {repr rejectedDispositionDescription} was supplied"
                               | other =>
                                   .error s!"the error composite's fields are {repr other}, \
                                     and exactly [condition symbol, description string] \
                                     (with info omitted) was expected"
                         | none =>
                             .error "the rejected state's error descriptor names no \
                               declared type"
                     | other =>
                         .error s!"the rejected state's field is a \
                           {SpecAMQP.Spec.Codec.typeName other}, and a described error \
                           was expected"
               | none => .error "the state descriptor names no declared type"
           | other =>
               .error s!"the state is {repr other}, and a described rejected state \
                 carrying one described error field was expected") ])

/-- The old empty rejected state is written and parsed back for a receiver's
single-delivery range, keeping the empty rejected field list and the writer's octets. -/
def rejectedNoErrorDispositionSteps : Except String (List Finding) := do
  let (session, engine) ← dispositionSetup
  let state ← rejectedState
  let trip := dispositionRoundTrip session engine .receiver 72 72 true (some state)
  .ok
    (dispositionFindings "rejected-no-error" .receiver 72 72 true state trip
     ++
     [ checked "the rejected-no-error disposition state is described rejected with an \
         empty field list"
         (do
           let parsed ← parsedDispositionState trip
           match parsed with
           | .described descriptor (.list fields) =>
               match SpecAMQP.Spec.Frame.typeOfDescriptor descriptor with
               | some declaration =>
                   if declaration.name = "rejected" && fields.isEmpty then
                     .ok "rejected with an empty field list"
                   else
                     .error s!"the state is a {declaration.name} with {fields.length} \
                       field(s), and rejected with an empty field list was expected"
               | none => .error "the state descriptor names no declared type"
           | other =>
               .error s!"the state is a {SpecAMQP.Spec.Codec.typeName other}, and a \
                 described rejected state was expected") ])

/-- A refused disposition check with its own session, plus the valid control that runs in
the same check and through the same detector. -/
def dispositionRefusalCase (label condition reasonClass : String)
    (request : ClientSession → ClientDisposition →
      Except DispositionRefusal
        (ClientDisposition × List (Effect DispositionNotification))) :
    Except String (List Finding) := do
  let (session, engine) ← dispositionSetup
  let refused := request session engine
  let state ← acceptedState
  let control := offerDisposition session engine
    (.disposition .sender 1 1 true (some state))
  .ok
    (dispositionRefusalFindings label condition reasonClass refused
     ++ [dispositionControlFinding
           s!"a valid disposition in the same run emits one frame (control for {label})"
           control])

/-- A string is not a described delivery state, so a disposition carrying one is refused
and emits nothing. -/
def stringStateCase : Except String (List Finding) :=
  dispositionRefusalCase "the disposition whose state is a string"
    invalidFieldCondition "malformed"
    (fun session engine =>
      offerDisposition session engine
        (.disposition .sender 1 1 true (some (.string "accepted"))))

/-- A described value whose declared type does not provide `delivery-state` is refused. -/
def nonDeliveryStateCase : Except String (List Finding) := do
  let state ← nonDeliveryState
  dispositionRefusalCase "the disposition whose state is not a declared delivery state"
    invalidFieldCondition "malformed"
    (fun session engine =>
      offerDisposition session engine (.disposition .sender 1 1 true (some state)))

/-- A range whose first delivery number is above its last is refused. -/
def reversedRangeCase : Except String (List Finding) := do
  let state ← acceptedState
  dispositionRefusalCase "the disposition with a reversed range"
    invalidFieldCondition "malformed"
    (fun session engine =>
      offerDisposition session engine (.disposition .sender 9 7 true (some state)))

/-- A delivery number outside the four-octet `uint` form is refused, for both bounds. -/
def outOfRangeRangeCase : Except String (List Finding) := do
  let state ← acceptedState
  dispositionRefusalCase "the disposition with an out-of-range bound"
    invalidFieldCondition "malformed"
    (fun session engine =>
      offerDisposition session engine (.disposition .sender (2 ^ 32) (2 ^ 32) true
        (some state)))

/-! ## A caller composes the public transfer and disposition inputs

This section exercises the transfer and disposition layers from a downstream caller's own
vocabulary: it names a settlement decision and an outbound message, builds the public
requests from them, and emits through the public API. `Client.Settlement` now exists as
the settlement policy boundary. The transfer's message-format is the fixed AMQP 1.0
format 0 that `Client.Message` models, and the check binds the emitted field to it. -/

/-- A settlement policy's decision, in the shape `Client.Settlement` hands downstream: the role whose
deliveries it is about, the range, the settlement, and the delivery state it chose. -/
structure SettlementDecision where
  role : LinkRole
  first : Nat
  last : Nat
  settled : Bool
  state : SpecAMQP.Spec.Codec.Value

/-- The public disposition request a settlement decision builds. -/
def dispositionRequest (decision : SettlementDecision) : DispositionRequest :=
  .disposition decision.role decision.first decision.last decision.settled
    (some decision.state)

/-- An outbound message as a caller holds it: the delivery identity it assigned, the
message, and the chunk boundaries it chose. The message-format is not here: it is the
fixed AMQP 1.0 format 0 that `Client.Message` models. -/
structure Outbound where
  delivery : Delivery
  message : Message
  boundaries : List Nat

/-- The public transfer request an outbound message builds. -/
def transferRequest (linkName : String) (outbound : Outbound) : TransferRequest :=
  .transfer linkName .sender outbound.delivery false outbound.message outbound.boundaries

/-- The E5-shaped caller emits one transfer and one disposition through the public API,
and the transfer's emitted message-format is the fixed AMQP 1.0 format 0. -/
def interfaceSteps : Except String (List Finding) := do
  let setup ← senderSetup
  let outbound : Outbound :=
    { delivery := outboundDelivery, message := setup.message,
      boundaries := [setup.encoded.size] }
  let transferResult := offerTransfer setup.session setup.link setup.engine
    (transferRequest outboundName outbound)
  let (session, engine) ← dispositionSetup
  let accepted ← acceptedState
  let decision : SettlementDecision :=
    { role := .sender, first := deliveryId, last := deliveryId, settled := false,
      state := accepted }
  let dispositionResult := offerDisposition session engine (dispositionRequest decision)
  let transferFrame : Except String SpecAMQP.Spec.Frame.Frame :=
    match transferResult with
    | .ok (_, effects) => (singleFrame (buffersOf effects)).bind readOneFrame
    | .error refusal =>
        .error s!"the E5-shaped transfer was refused: {refusal.condition} {refusal.message}"
  let transferNotes : List TransferNotification :=
    match transferResult with
    | .ok (_, effects) =>
        effects.filterMap (fun effect =>
          match effect with
          | .notification notification => some notification
          | _ => none)
    | .error _ => []
  let dispositionNotes : List DispositionNotification :=
    match dispositionResult with
    | .ok (_, effects) =>
        effects.filterMap (fun effect =>
          match effect with
          | .notification notification => some notification
          | _ => none)
    | .error _ => []
  .ok
    [ checked "an E5-shaped caller's transfer request emits one frame"
        (match transferResult with
         | .ok (_, effects) =>
             (match buffersOf effects with
              | [_] => .ok "1 frame"
              | buffers => .error s!"{buffers.length} frame(s) were emitted")
         | .error refusal =>
             .error s!"the E5-shaped transfer was refused: {refusal.condition} \
               {refusal.message}"),
      checked "the E5-shaped transfer declares the fixed AMQP 1.0 message-format 0"
        (transferFrame.bind (fun frame =>
          parsedNat frame "transfer" "message-format" |>.bind (fun format =>
            if format == amqpMessageFormat then .ok s!"format {format}"
            else
              .error s!"the frame names format {format}, and {amqpMessageFormat} was \
                expected"))),
      checked "the E5-shaped transfer reports the delivery it wrote"
        (if transferNotes == [.transferred deliveryId false] then
           .ok s!"delivery {deliveryId}"
         else
           .error s!"the transfer notifications are {repr transferNotes}, and delivery \
             {deliveryId} was expected"),
      checked "an E5-shaped caller's disposition request emits one frame"
        (match dispositionResult with
         | .ok (_, effects) =>
             (match buffersOf effects with
              | [_] => .ok "1 frame"
              | buffers => .error s!"{buffers.length} frame(s) were emitted")
         | .error refusal =>
             .error s!"the E5-shaped disposition was refused: {refusal.condition} \
               {refusal.message}"),
      checked "the E5-shaped disposition reports the range it wrote"
        (if dispositionNotes == [.disposed deliveryId deliveryId] then
           .ok s!"deliveries {deliveryId} to {deliveryId}"
         else
           .error s!"the disposition notifications are {repr dispositionNotes}, and \
             deliveries {deliveryId} to {deliveryId} were expected") ]

/-- Every check the module makes, in the order the report names them. -/
def allFindings : List Finding :=
  (match singleTransferSteps with
   | .ok findings => findings
   | .error message => [failed "the single transfer carries the whole message" message])
  ++
  (match settledTransferSteps with
   | .ok findings => findings
   | .error message => [failed "a settled transfer series carries the caller's settlement" message])
  ++
  (match chunkedTransferSteps with
   | .ok findings => findings
   | .error message => [failed "the chunked transfer preserves the caller's boundaries" message])
  ++
  (match abortSteps with
   | .ok findings => findings
   | .error message => [failed "the aborted delivery is discarded by the peer" message])
  ++
  (match emptyTagSteps with
   | .ok findings => findings
   | .error message => [failed "an empty delivery-tag is accepted" message])
  ++
  (match emptyMessageChunkSteps with
   | .ok findings => findings
   | .error message => [failed "an empty message is one zero-length chunk" message])
  ++
  (match mixedZeroChunkSteps with
   | .ok findings => findings
   | .error message => [failed "a zero-length chunk precedes the whole message" message])
  ++
  (match oversizedTagCase with
   | .ok findings => findings
   | .error message => [failed "a 33-octet delivery-tag is refused" message])
  ++
  (match outOfRangeDeliveryIdCase with
   | .ok findings => findings
   | .error message => [failed "an out-of-range delivery-id is refused" message])
  ++
  (match missingDeliveryIdCase with
   | .ok findings => findings
   | .error message => [failed "a transfer with no delivery-id is refused" message])
  ++
  (match missingDeliveryTagCase with
   | .ok findings => findings
   | .error message => [failed "a transfer with no delivery-tag is refused" message])
  ++
  (match missingAbortIdCase with
   | .ok findings => findings
   | .error message => [failed "an abort with no delivery-id is refused" message])
  ++
  (match noBoundariesCase with
   | .ok findings => findings
   | .error message => [failed "a transfer with no boundaries is refused" message])
  ++
  (match boundaryShortfallCase with
   | .ok findings => findings
   | .error message => [failed "boundaries that do not cover the message are refused" message])
  ++
  (match boundaryOvershootCase with
   | .ok findings => findings
   | .error message => [failed "boundaries that overrun the message are refused" message])
  ++
  (match transferHandleCase with
   | .ok findings => findings
   | .error message =>
       [failed "a transfer names the handle its link's attach frame carried" message])
  ++
  (match receiverLinkCase with
   | .ok findings => findings
   | .error message => [failed "a receiver link cannot send a transfer" message])
  ++
  (match otherRoleNameCase with
   | .ok findings => findings
   | .error message => [failed "a name attached in the other role is refused" message])
  ++
  (match unattachedNameCase with
   | .ok findings => findings
   | .error message => [failed "a name that is not attached is refused" message])
  ++
  (match releasedLinkCase with
   | .ok findings => findings
   | .error message => [failed "a released link's name is refused" message])
  ++
  (match foreignSessionCase with
   | .ok findings => findings
   | .error message => [failed "a transfer on a foreign session is refused" message])
  ++
  (match acceptedDispositionSteps with
   | .ok findings => findings
   | .error message => [failed "an accepted disposition is written and parsed back" message])
  ++
  (match transactionalDispositionSteps with
   | .ok findings => findings
   | .error message =>
       [failed "a transactional-state disposition is written and parsed back" message])
  ++
  (match rejectedDispositionSteps with
   | .ok findings => findings
   | .error message =>
       [failed "a rejected-with-error disposition is written and parsed back" message])
  ++
  (match rejectedNoErrorDispositionSteps with
   | .ok findings => findings
   | .error message =>
       [failed "a rejected-no-error disposition keeps the empty rejected state and bytes"
         message])
  ++
  (match stringStateCase with
   | .ok findings => findings
   | .error message => [failed "a string delivery state is refused" message])
  ++
  (match nonDeliveryStateCase with
   | .ok findings => findings
   | .error message => [failed "a non-delivery-state value is refused" message])
  ++
  (match reversedRangeCase with
   | .ok findings => findings
   | .error message => [failed "a reversed delivery range is refused" message])
  ++
  (match outOfRangeRangeCase with
   | .ok findings => findings
   | .error message => [failed "an out-of-range delivery number is refused" message])
  ++
  (match interfaceSteps with
   | .ok findings => findings
   | .error message => [failed "an E5-shaped caller composes the public inputs" message])

/-- Report every check, then the count, and fail the run if any check did not pass. -/
def report (findings : List Finding) : IO UInt32 := do
  for finding in findings do
    if finding.passed then IO.println s!"ok   {finding.label}"
    else IO.println s!"FAIL {finding.label}: {finding.detail}"
  let failures := findings.filter (fun finding => !finding.passed)
  if failures.isEmpty then
    IO.println s!"client transfer and disposition checks: {findings.length} check(s) passed"
    return 0
  else
    IO.println s!"client transfer and disposition checks: {failures.length} of \
      {findings.length} check(s) failed"
    IO.Process.exit 1

def main : IO UInt32 := report allFindings

end SpecAMQP.Client.Test.Transfer

/-- The module's entry point: `lean --run` looks for a root `main`. -/
def main : IO UInt32 := SpecAMQP.Client.Test.Transfer.main
