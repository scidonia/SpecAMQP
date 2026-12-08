import Client.Link
import Client.Message
import Client.Session
import Generated.Oasis.Types
import Spec.Codec
import Spec.Connection
import Spec.Frame

/-!
# The client transfer emitter

A transfer is how a sender's link carries a message: one performative names the link's
handle and the delivery, and the frame's payload is a slice of the message's octets. A
message too large for one frame is carried by a series of transfers — the first begins the
delivery, each later one continues it, and every transfer but the last leaves `more` set.
This module is the client side of that move: it turns a message and the chunk boundaries
the caller chose into the transfer frames the wire takes, and it emits the aborted
transfer that terminates a delivery.

The input and output vocabulary is `Client.State`'s, as in `Client.Session` and
`Client.Link`: a request arrives as `Event.request`, what the engine emits is an ordered
list of `Effect` values, and a refusal is the function's `Except` error because no frame
is written for it.

## What the caller supplies, and what this layer does not decide

The delivery identity — its delivery-id and delivery-tag — is the caller's, and so is the
settled flag: this layer neither allocates delivery numbers nor chooses a settlement
policy. The message is `Client.Message.Message`, the freeform value E1 models, which is
AMQP 1.0 message format 0, and this layer encodes it with
`Client.Message.encodeMessage`. The `message-format` field is therefore the one format
that model has: every transfer this layer writes declares format 0, and a caller cannot
select another, because no other message-format encoder exists. The chunk
boundaries are the caller's too: a list of octet lengths that must sum to the encoded
message's size, which is what lets the caller keep a frame under its own size limit rather
than having this layer invent one. The boundaries are validated before anything is
emitted, and the encoded octets are sliced at exactly those offsets, so each frame's
payload is the slice the caller asked for.

The link is named by its name and role, and the handle is the one `Client.Link` allocated
for it: the request is first offered to the link engine as a tick, which refuses a link
that belongs to another session's channel, and then `Link.handleFor` reports the handle
only for a link this endpoint attached. A name the caller never attached, a name attached
in the other role, and a link whose role is not the sender's are refused rather than
emitted.

What this layer deliberately does not do: it does not allocate delivery ids or tags, split
or reassemble a message's meaning (it slices the encoded octets at the caller's
boundaries), receive transfers, grant or spend credit, enforce a negotiated settlement
mode, apply a frame-size policy, or touch a socket, clock, or random source. A peer's
octets, a transport close, and a tick leave the state unchanged and emit nothing, because
receive-transfer belongs to the receive layer. Disposition state is supplied by E5 and is
not this layer's to choose.

## Frames

One operation builds one `Spec.Frame.Frame` per chunk and returns the octets
`Spec.Frame.writeFrame` produces for it: `doff` is two (no extended header), the type is
`.amqp`, the channel is the one the session was constructed on, the extended header is
empty, and the body is the described `transfer` performative with the chunk as the frame's
payload. The performative's descriptor is read from `Generated.Oasis.Types` by the
declared type's name, and its fields are written in their declared order: `handle`,
`delivery-id`, `delivery-tag`, `message-format`, `settled`, `more`. The first transfer of
a delivery carries its identity, and so does every continuation — a continuation may omit
those fields, and writing them on each frame keeps the delivery's identity visible on the
wire and identical across the series. The `message-format` is the fixed AMQP 1.0 format
`Client.Message` models, so it is written as 0 rather than taken from the request.

An aborted transfer carries `aborted` set and `more` set to false, with the identity the caller
named. The optional fields between `more` and `aborted` are written as nulls so `aborted`
sits at the position the generated field table declares.
-/

namespace SpecAMQP.Client.Transfer

open SpecAMQP.Client.State
open SpecAMQP.Generated.Oasis (types)
open SpecAMQP.Harness (Octets)
open SpecAMQP.Spec.Codec (Value typeName)
open SpecAMQP.Spec.Connection (choiceValue?)
open SpecAMQP.Spec.Frame (Frame)

/-- A refusal of a transfer request: the AMQP error condition that classifies it, the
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

/-- The `session-error` choice the artifact names `unattached-handle`: the condition a
transfer naming a link this endpoint does not have attached is refused under. -/
private def unattachedHandleCondition : String :=
  (choiceValue? "session-error" "unattached-handle").getD
    "the session-error choice declares no unattached-handle"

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

/-- A link endpoint's role, from `Client.Link`'s vocabulary: the end that sends transfers,
or the end that receives them. -/
abbrev Role := SpecAMQP.Client.Link.Role

/-- The delivery identity a transfer series carries: its delivery-id and delivery-tag.

Each is optional because the wire makes each optional on a continuation transfer: the
first transfer of a delivery MUST carry them, and this layer refuses a request that would
begin a delivery without one. Encoding what the wire calls optional as optional keeps a
caller from inventing a value for a field its own message does not have. The
`message-format` is not here: `Client.Message` carries AMQP 1.0 format 0, which this layer
writes on every transfer, and no caller-selectable format exists. -/
structure Delivery where
  /-- The delivery's `delivery-id`. -/
  deliveryId : Option Nat
  /-- The delivery's `delivery-tag`. -/
  deliveryTag : Option Octets
deriving Repr, BEq, DecidableEq

/-- The requests the transfer layer accepts from the application.

A transfer request carries the link's name and role, the delivery identity, the caller's
settled decision, the message, and the octet lengths of the chunks to write. An abort
request names the delivery it terminates; it writes the one transfer that sets `aborted`. -/
inductive Request where
  /-- Write the message as a series of transfers on the named link, one per boundary. -/
  | transfer (linkName : String) (role : Role) (delivery : Delivery) (settled : Bool)
      (message : SpecAMQP.Client.Message) (boundaries : List Nat)
  /-- Terminate the named delivery with an aborted transfer. -/
  | abort (linkName : String) (role : Role) (delivery : Delivery) (settled : Bool)
deriving Repr, BEq

/-- The notifications the transfer layer emits to its application: the progress of a
request that was taken. A refusal is not a notification; it is the step's `Except` error. -/
inductive Notification where
  /-- A transfer was written for this delivery; `more` is set unless it completed one. -/
  | transferred (deliveryId : Nat) (more : Bool)
  /-- An aborted transfer was written for this delivery. -/
  | aborted (deliveryId : Nat)
deriving Repr, BEq, DecidableEq

/-- The key a transfer engine's representation is held behind. Its only value is declared
here, and the public `Transfer` is a function from it, so a caller outside this module can
write no application of that function: the sealed type has no public eliminator. -/
private inductive TransferKey where
  | key

/-- The transfer engine's representation. Private to this module: the channel is fixed at
construction and there is no other state to forge. -/
private structure TransferImpl where
  /-- The session channel every frame this engine writes carries. -/
  channelNumber : Nat

/-- A transfer engine on one session's channel.

The public type is a function from a key of this module's own to the representation. The
key is constructible in this module alone, so the representation is sealed: unfolding the
type yields only a function whose argument no caller can produce. Every observation and
every transition goes through the operations below, and a caller cannot move the engine to
another session's channel. -/
def Transfer : Type := TransferKey → TransferImpl

namespace Transfer

/-- Build a public transfer engine from its representation. -/
private def wrap (impl : TransferImpl) : Transfer := fun _ => impl

/-- The representation of a public transfer engine. The module's own key is what makes the
sealed function applicable, and it is applicable here and nowhere else. -/
private def unwrap (transfer : Transfer) : TransferImpl := transfer .key

/-- The greatest value a four-octet `uint`-shaped field carries: the width of a `handle`
and a `delivery-id`. -/
private def uintMax : Nat := 2 ^ 32 - 1

/-- The greatest length a `delivery-tag` may carry: the binary type's 32-octet bound. -/
private def deliveryTagLimit : Nat := 32

/-- A transfer engine on the given session's channel. The channel is fixed at
construction: every frame in this engine belongs to that session. -/
def new (session : SpecAMQP.Client.Session.Session) : Transfer :=
  wrap { channelNumber := SpecAMQP.Client.Session.Session.channel session }

/-- The delivery identity a request was resolved to: the values the first transfer of a
delivery MUST carry, with the optional inputs checked. The message-format is not part of
it: `Client.Message` is AMQP 1.0 format 0, which the body writes as a constant. -/
private structure Identity where
  deliveryId : Nat
  deliveryTag : Octets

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

/-- One frame on this engine's channel: no extended header, an AMQP type, the
performative this operation wrote as the body, and the chunk as the payload. -/
private def frameOf (impl : TransferImpl) (body : Value) (payload : Octets) : Frame :=
  { doff := 2
    frameType := .amqp
    channel := impl.channelNumber
    extended := #[]
    body := some body
    payload := payload }

/-- The octets `Spec.Frame.writeFrame` produces for a frame. The inputs this module builds
have already been checked, so a writer refusal is reported as an internal error with the
writer's own class rather than discarded. -/
private def octetsOf (frame : Frame) : Except Refusal Octets :=
  match SpecAMQP.Spec.Frame.writeFrame frame with
  | .ok octets => .ok octets
  | .error failure =>
      .error { condition := internalErrorCondition, reasonClass := failure.reasonClass,
               message := failure.message }

/-- Refuse a field value the four-octet `uint` form cannot carry. -/
private def checkUint (field : String) (value : Nat) : Except Refusal Unit :=
  if value ≤ uintMax then .ok ()
  else
    .error (refusal invalidFieldCondition "malformed"
      s!"{field} {value} does not fit the uint field: the greatest value is {uintMax}")

/-- Resolve a request's delivery identity to the values a delivery's first transfer MUST
carry. A missing delivery-id or delivery-tag is refused because the transfer this layer
writes begins a delivery, and the artifact requires each on that transfer; a tag longer
than the binary type's 32 octets, and an id outside the `uint` width, are refused rather
than truncated. The message-format is not resolved from the request: it is the fixed AMQP
1.0 format `Client.Message` models. -/
private def resolveDelivery (delivery : Delivery) : Except Refusal Identity := do
  let deliveryId ←
    match delivery.deliveryId with
    | some id => pure id
    | none =>
        .error (refusal invalidFieldCondition "malformed"
          "the first transfer of a delivery MUST carry its delivery-id, and the request \
            supplies none")
  let deliveryTag ←
    match delivery.deliveryTag with
    | some tag => pure tag
    | none =>
        .error (refusal invalidFieldCondition "malformed"
          "the first transfer of a delivery MUST carry its delivery-tag, and the request \
            supplies none")
  checkUint "delivery-id" deliveryId
  if deliveryTag.size ≤ deliveryTagLimit then .ok ()
  else
    .error (refusal invalidFieldCondition "malformed"
      s!"the delivery-tag carries {deliveryTag.size} octets, and a binary field carries at \
        most {deliveryTagLimit}")
  return { deliveryId, deliveryTag }

/-- Refuse chunk boundaries that do not describe the encoded message: an empty list names
no frame, and lengths that do not sum to the encoded size do not cover it. A zero length
is a legal boundary — it names a zero-payload transfer, which is how an empty message is
carried. The check precedes any frame construction, so a refused request emits nothing. -/
private def checkBoundaries (boundaries : List Nat) (size : Nat) : Except Refusal Unit :=
  if boundaries.isEmpty then
    .error (refusal invalidFieldCondition "malformed"
      "the request supplies no chunk boundaries, and a transfer carries at least one chunk")
  else
    let total := boundaries.foldl (fun sum length => sum + length) 0
    if total == size then .ok ()
    else
      .error (refusal invalidFieldCondition "malformed"
        s!"the chunk boundaries sum to {total} octets, and the encoded message is \
          {size} octets")

/-- The encoded message sliced at the caller's boundaries, in order. The boundary check
has already established that the lengths cover the octets, so the recursion stops exactly
at the end; a zero length yields an empty slice without moving the offset. The checks here
report a caller that bypassed the preceding gate rather than answering with a short or
overlong slice. -/
private def sliceChunks (bytes : Octets) (offset : Nat) :
    List Nat → Except Refusal (List Octets)
  | [] =>
      if offset == bytes.size then .ok []
      else
        .error (refusal invalidFieldCondition "malformed"
          s!"the chunk boundaries leave {bytes.size - offset} octet(s) of the encoded \
            message uncovered")
  | length :: rest =>
      if offset + length > bytes.size then
        .error (refusal invalidFieldCondition "malformed"
          s!"a chunk boundary of {length} octets runs past the {bytes.size} encoded octets")
      else
        (sliceChunks bytes (offset + length) rest).map
          (fun tail => bytes.extract offset (offset + length) :: tail)

/-- The transfer body: `handle`, `delivery-id`, `delivery-tag`, `message-format`,
`settled`, and `more` in their declared order, and — for an abort — the nulls of the
optional fields that precede `aborted` and the flag itself. -/
private def transferBody (handle : Nat) (identity : Identity) (settled : Bool)
    (more : Bool) (aborted : Bool) : Except Refusal Value := do
  let descriptor ← descriptorOf "transfer"
  let items :=
    [.uint handle, .uint identity.deliveryId, .binary identity.deliveryTag,
     .uint 0, .boolean settled, .boolean more]
  let items :=
    if aborted then items ++ [.null, .null, .null, .boolean true] else items
  return .described descriptor (.list items)

/-- The effects one transfer frame produces: the octets, then the notification that
reports the chunk. Every frame in a series but the last sets `more`. -/
private def transferEffects (impl : TransferImpl) (handle : Nat) (identity : Identity)
    (settled : Bool) : List Octets → Except Refusal (List (Effect Notification))
  | [] => .ok []
  | [chunk] => do
      let body ← transferBody handle identity settled false false
      let octets ← octetsOf (frameOf impl body chunk)
      return [Effect.octets octets, Effect.notification (.transferred identity.deliveryId false)]
  | chunk :: rest => do
      let body ← transferBody handle identity settled true false
      let octets ← octetsOf (frameOf impl body chunk)
      let tail ← transferEffects impl handle identity settled rest
      return Effect.octets octets ::
        Effect.notification (.transferred identity.deliveryId true) :: tail

/-- The effects an aborted transfer produces: one frame with `aborted` set and an empty
payload, then the notification that the delivery was terminated. -/
private def abortEffects (impl : TransferImpl) (handle : Nat) (identity : Identity)
    (settled : Bool) : Except Refusal (List (Effect Notification)) := do
  let body ← transferBody handle identity settled false true
  let octets ← octetsOf (frameOf impl body #[])
  return [Effect.octets octets, Effect.notification (.aborted identity.deliveryId)]

/-- Resolve the link a request names to the handle its attach allocated.

The request is first offered to the link engine as a tick: that step's only work is the
session/link pairing check, so a link created on another session's channel is refused
here with the link layer's own condition. `Link.handleFor` then reports the handle for a
link this endpoint attached under the request's name and role; a name it never attached,
a name attached in the other role, and a link that is not the sender's are refused rather
than written. -/
private def resolveHandle (session : SpecAMQP.Client.Session.Session)
    (link : SpecAMQP.Client.Link.Link) (name : String) (role : Role) :
    Except Refusal Nat := do
  match SpecAMQP.Client.Link.Link.step session link (.tick 0) with
  | .error reason =>
      .error { condition := reason.condition, reasonClass := reason.reasonClass,
               message := reason.message }
  | .ok _ => pure ()
  let handle ←
    match SpecAMQP.Client.Link.Link.handleFor link name role with
    | some handle => pure handle
    | none =>
        .error (refusal unattachedHandleCondition "illegalState"
          s!"the link {name} is not attached in this session with the requested role, so \
            there is no handle to name")
  if role == .sender then pure handle
  else
    .error (refusal illegalStateCondition "illegalState"
      "a transfer is the sender's frame, and this request names a receiver link")

/-- Refuse a transfer unless the supplied session may send: `beginSent` or `mapped`. A
transfer before the begin, after a local end, and after a peer end is the typed
illegal-state refusal rather than a frame. -/
private def checkActive (session : SpecAMQP.Client.Session.Session) : Except Refusal Unit :=
  match SpecAMQP.Client.Session.Session.status session with
  | .beginSent | .mapped => .ok ()
  | .unmapped =>
      .error (refusal illegalStateCondition "illegalState"
        "a transfer requires a begun session, and this session has not begun")
  | .endSent =>
      .error (refusal illegalStateCondition "illegalState"
        "a transfer cannot be answered by a session that has ended")
  | .endRcvd =>
      .error (refusal illegalStateCondition "illegalState"
        "a transfer cannot be answered by a session that has received its peer's end")

/-- Consume one engine event on behalf of the supplied session and link.

The session must be the one the engine was constructed on, and the link must be one that
session carries. A request is answered while the session may send; the link is resolved to
its handle, the delivery identity and chunk boundaries are checked, the message is
encoded and sliced, and only then are frames built. Any refusal therefore returns before
an effect exists. A peer's octets, a transport close, and a tick leave the state unchanged
and emit nothing. -/
def step (session : SpecAMQP.Client.Session.Session)
    (link : SpecAMQP.Client.Link.Link) (transfer : Transfer) (event : Event Request) :
    Except Refusal (Transfer × List (Effect Notification)) :=
  let impl := unwrap transfer
  let answer : Except Refusal (TransferImpl × List (Effect Notification)) := do
    if SpecAMQP.Client.Session.Session.channel session == impl.channelNumber then pure ()
    else
      .error (refusal illegalStateCondition "illegalState"
        s!"the transfer engine belongs to channel {impl.channelNumber}, and the supplied \
          session is on channel {SpecAMQP.Client.Session.Session.channel session}")
    match event with
    | Event.request request =>
        checkActive session
        match request with
        | .transfer linkName role delivery settled message boundaries =>
            let handle ← resolveHandle session link linkName role
            let identity ← resolveDelivery delivery
            let encoded ←
              match SpecAMQP.Client.encodeMessage message with
              | .ok bytes => pure bytes
              | .error reason =>
                  .error { condition := invalidFieldCondition,
                           reasonClass := reason.reasonClass, message := reason.message }
            checkBoundaries boundaries encoded.size
            let chunks ← sliceChunks encoded 0 boundaries
            pure (impl, ← transferEffects impl handle identity settled chunks)
        | .abort linkName role delivery settled =>
            let handle ← resolveHandle session link linkName role
            let identity ← resolveDelivery delivery
            pure (impl, ← abortEffects impl handle identity settled)
    | Event.octets _ | Event.channelClosed | Event.tick _ => .ok (impl, [])
  match answer with
  | .ok (next, effects) => .ok (wrap next, effects)
  | .error reason => .error reason

end Transfer

end SpecAMQP.Client.Transfer
