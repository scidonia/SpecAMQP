import Client.Session
import Generated.Oasis.Types
import Spec.Codec
import Spec.Connection
import Spec.Frame

/-!
# The client link emitter: attach and detach

A link is one directional flow of messages over a session. This module is the client side
of its first and last moves: the attach that creates it, with the handle the session uses
to name it, and the detach that releases it. It also answers the peer's attach and detach
frames, which arrive as octets on the peer channel the supplied session's received begin
mapped — not on the channel this link's own frames carry — so that the handle table it
allocates is the one both ends agree on.

The input and output vocabulary is `Client.State`'s, as in `Client.Session`: a request
arrives as `Event.request`, what the engine emits is an ordered list of `Effect` values,
and a refusal is the function's `Except` error because no frame is written for it. A
request the link's state does not permit, or a peer frame that reuses a handle already
bound to a link, is refused rather than emitted.

The link engine is created from a session and keeps only that session's channel. Attach
and detach frames this endpoint writes carry that channel; the session's own begin and
end are the session layer's business, and its state is not re-modeled here, but every
step is given the session the caller currently holds. A session on another channel is
refused, a local attach or detach is answered once that session has written its begin —
while it is `beginSent`, and also once the peer's begin has answered it (`mapped`) — and
an inbound attach or detach is answered only on the peer channel that session's received
begin mapped. What this module owns is the handle table: the handles this endpoint
allocates for its own links, and the handles the peer allocated for the links it
attached.

## Handles

A handle is "used by the peer as a shorthand to refer to the link in all frames that
reference the link", and `attach/field:handle.1` states that "the handle MUST NOT be used
for other open links". The two directions have separate numbers: this endpoint allocates
the output handle its own attach carries, and the input handle a received frame names is
the one the peer allocated.

The allocation is the smallest natural number not currently bound to one of this
endpoint's links, so a handle a detach released is the one the next attach reuses. Its
bound is the `handle-max` this endpoint's begin announces. The begin this client writes
carries no `handle-max` field, so the generated field table's declared default is the
bound; reading it from the table rather than typing it keeps the allocation consistent
with what the begin announces. A caller does not allocate or choose a handle; it names
one of its links by the name and role it attached it under, and `Link.handleFor` reports
the handle that attach was given, or none when this endpoint has no such link attached.
That observation is what a later emitter — a transfer naming its link — needs, and it
exposes nothing else: the read cannot report a peer's handle, a released handle, or a
handle the caller did not attach.

A peer attach that names a handle already bound to another link is answered with the
`handle-in-use` session error and the connection's close, per `attach/field:handle.2`.
`Refusal.closesChannel` reports that consequence; the refusal is returned instead of a
new state, so the link that already held the handle stays in place rather than being
silently replaced.

## Frames

One operation builds one `Spec.Frame.Frame` and returns the octets
`Spec.Frame.writeFrame` produces for it: `doff` is two (no extended header), the type is
`.amqp`, the channel is the one the session was constructed on, the extended header and
the payload are empty, and the body is a described performative. The performative's
descriptor is read from `Generated.Oasis.Types` by the declared type's name, and its
fields are read and written by name through the generated field table, so a regenerated
table moves this module with it.

The attach carries its three mandatory fields in their declared order — `name`, `handle`,
and `role` — and configured terminus addresses are emitted at the generated `source` and
`target` fields as described composites whose address is terminus field 1. A sender's
attach reaches its mandatory `initial-delivery-count` at the position the table declares,
with unconfigured optional fields left null. A receiver's attach stops after the role when
neither address is configured, which leaves the optional fields that follow it null; when
an address is configured it writes explicit null `snd-settle-mode` and `rcv-settle-mode`
placeholders and stops at the last configured terminus field, never emitting fields 8, 9,
or 10. The detach carries its one mandatory field, `handle`; `closed` and `error` are
omitted, so a detach this layer writes never claims the link was closed with an error.
The role's boolean is the generated `role` choice the declared name names, not a typed
truth value.

## Inbound frames

A peer's attach or detach arrives as octets and is answered only when it is a complete
frame whose performative this module owns. Its channel is read from the parsed frame and
checked against the peer channel the supplied session's received begin mapped —
`Session.incomingChannel` — not against this table's own outgoing channel, because the
peer speaks on the channel its begin claimed. A session with no mapping, or a frame
carrying another channel, is refused with the non-closing `framing-error` and the
`illegalState` reason class; only a matching frame is then checked against the session
states that may receive link frames, and a state that may not is refused with
`amqp:illegal-state`. Both gates run before the handle table is touched, so a refused
frame leaves every live link, local and remote, as it was, and the refusal is returned
instead of a new table.

## Why this module does not import the session machine

`Spec.Session` answers a whole session, including its link rules, but it imports
`Spec.Message`, which imports `Harness.Runner`. A production client emitter stays inside
the IO-free closure `Client.State` already inhabits, so this module reads the frame
writer, the generated tables, and the low-level field helpers directly and does not take
the peer's state machine with it.

What this module deliberately does not do: it does not send a begin or an end, run a
flow or a transfer, track delivery counts or credit, answer a peer's begin, or touch a
socket, clock, or random source. Those belong to the session layer, later link layers,
the connection layer, and the runtime, in that order. An inbound performative this module
does not own, a transport closing, and a tick leave the link table unchanged and emit
nothing.
-/

namespace SpecAMQP.Client.Link

open SpecAMQP.Client.State
open SpecAMQP.Generated.Oasis (types)
open SpecAMQP.Harness (Octets)
open SpecAMQP.Spec.Codec (Value)
open SpecAMQP.Spec.Connection (choiceValue? fieldDefault fieldValue valueNat)
open SpecAMQP.Spec.Frame (Frame)

/-- A refusal of a link request: the AMQP error condition that classifies it, the reason
class the corpus vocabulary reads, the message a caller sees, and whether the condition's
consequence is the connection's close.

The conditions are symbols resolved from the generated choice tables rather than typed
here, so a table that renames one changes what a caller observes. `closesChannel` is
`attach/field:handle.2`'s consequence — "MUST be responded to with an immediate «close»"
— and is the link layer's report of it: the close itself is the connection layer's frame
to write. -/
structure Refusal where
  /-- The AMQP error condition the refusal is classified by. -/
  condition : String
  /-- The reason class, in the corpus vocabulary's spelling. -/
  reasonClass : String
  /-- The class-led message a caller sees. -/
  message : String
  /-- Whether the connection must be closed with this condition. -/
  closesChannel : Bool
deriving Repr, BEq, DecidableEq

/-- The `session-error` choice the artifact names `handle-in-use`: the condition an attach
that reuses a handle already bound to a link is answered with. -/
def handleInUseCondition : String :=
  (choiceValue? "session-error" "handle-in-use").getD
    "the session-error choice declares no handle-in-use"

/-- The `session-error` choice the artifact names `unattached-handle`: the condition a
frame names when it refers to a link this endpoint does not have. -/
def unattachedHandleCondition : String :=
  (choiceValue? "session-error" "unattached-handle").getD
    "the session-error choice declares no unattached-handle"

/-- The `amqp-error` choice the artifact names `illegal-state`: the condition a link
request that the session's state does not permit is refused under. The symbol is the
session layer's, so both layers report the same generated condition. -/
private def illegalStateCondition : String :=
  SpecAMQP.Client.Session.illegalStateCondition

/-- The `connection-error` choice the artifact names `framing-error`: the condition an
octet buffer whose frame cannot be read is refused under. -/
private def framingErrorCondition : String :=
  (choiceValue? "connection-error" "framing-error").getD
    "the connection-error choice declares no framing-error"

/-- The `amqp-error` choice the artifact names `internal-error`: the condition a frame
this module could not write or an exhausted allocation is reported under. -/
private def internalErrorCondition : String :=
  (choiceValue? "amqp-error" "internal-error").getD
    "the amqp-error choice declares no internal-error"

/-- A refusal of a given class, with the class-led message the session layer's refusals
carry, which leaves the connection open. -/
private def refusal (condition reasonClass prose : String) : Refusal :=
  { condition, reasonClass, message := s!"{reasonClass}: {prose}", closesChannel := false }

/-- A refusal whose consequence is the connection's close. -/
private def closingRefusal (condition reasonClass prose : String) : Refusal :=
  { condition, reasonClass, message := s!"{reasonClass}: {prose}", closesChannel := true }

/-- The role a link endpoint attaches as: the end that sends transfers, or the end that
receives them. It is the link's directionality, not a settlement policy. -/
inductive Role where
  | sender
  | receiver
deriving Repr, BEq, DecidableEq

/-- The boolean the generated `role` choice gives a role. The field is a restricted
boolean whose two choices the artifact names `sender` and `receiver`; reading the choice
rather than typing the bit keeps a regenerated table in charge of the encoding. -/
private def roleValue (role : Role) : Bool :=
  match role with
  | .sender => (choiceValue? "role" "sender").getD "false" == "true"
  | .receiver => (choiceValue? "role" "receiver").getD "true" == "true"

/-- The role a received attach's `role` field names. A boolean that the generated choices
do not distinguish names no role at all, and is `none` rather than a guess. -/
private def roleOfValue (value : Value) : Option Role :=
  match value with
  | .boolean bit =>
    let sender := (choiceValue? "role" "sender").getD "false" == "true"
    let receiver := (choiceValue? "role" "receiver").getD "true" == "true"
    if bit == sender && bit != receiver then some .sender
    else if bit == receiver && bit != sender then some .receiver
    else none
  | _ => none

/-- The requests the link layer accepts from the application.

The attach carries the link's name and role, plus the initial delivery-count a sender's
attach must declare. A receiver's attach does not carry that field, so the value is
unused when the role is receiver. Optional source and target terminus addresses, when
configured, are emitted as described composites at the attach's `source` and `target`
fields. -/
inductive Request where
  /-- Attach a locally initiated link under this name and role, with optional configured
  source and target terminus addresses. -/
  | attach (name : String) (role : Role) (initialDeliveryCount : Nat)
      (source : Option String := none) (target : Option String := none)
  /-- Detach the locally attached link with this name. -/
  | detach (name : String)
deriving Repr, BEq, DecidableEq

/-- The notifications the link layer emits to its application: the progress of a request
that was taken. A refusal is not a notification; it is the step's `Except` error, and a
peer's frame is not a request. -/
inductive Notification where
  /-- The attach was written and the link is bound to an allocated handle. -/
  | attached (name : String)
  /-- The detach was written and the link's handle was released. -/
  | detached (name : String)
deriving Repr, BEq, DecidableEq

/-- A link this endpoint attached: the name the caller gave it, the output handle it was
allocated, and the role it attached as. The `LocalLink` representation stays private;
`handleFor` exposes only its allocated handle when selected by name and role. -/
private structure LocalLink where
  name : String
  handle : Nat
  role : Role

/-- A link the peer attached: the name the peer gave it, the input handle it allocated,
and the role it attached as. -/
private structure PeerLink where
  name : String
  handle : Nat
  role : Role

/-- The key a link table's representation is held behind. Its only value is declared
here, and the public `Link` is a function from it, so a caller outside this module can
write no application of that function: the sealed type has no public eliminator. -/
private inductive LinkKey where
  | key

/-- The link engine's representation. Private to this module: a caller reads the attached
names through `Link.localNames` and `Link.peerNames`, and the handle one of its own
attaches was given through `Link.handleFor`, and cannot construct a table that binds one
handle to two links or skips the allocation. -/
private structure LinkImpl where
  /-- The session channel every frame this table writes carries. -/
  channelNumber : Nat
  /-- The links this endpoint attached, newest first. -/
  localLinks : List LocalLink
  /-- The links the peer attached, newest first. -/
  peerLinks : List PeerLink

/-- A link table on one session's channel.

The public type is a function from a key of this module's own to the representation. The
key is constructible in this module alone, so the representation is sealed: unfolding the
type yields only a function whose argument no caller can produce, and applying it reaches
the state exactly where this module does. `handleFor` exposes only the handle of an attached
local link selected by name and role; the `LocalLink` representation and the rest of the
table remain private. No caller can forge a handle binding or a state that skips an attach. -/
def Link : Type := LinkKey → LinkImpl

namespace Link

/-- Build a public link table from its representation. -/
private def wrap (impl : LinkImpl) : Link := fun _ => impl

/-- The representation of a public link table. The module's own key is what makes the
sealed function applicable, and it is applicable here and nowhere else. -/
private def unwrap (link : Link) : LinkImpl := link .key

/-- The greatest value a four-octet `uint` field carries: the width of a `handle` and of
a sender attach's `initial-delivery-count`. -/
private def uintMax : Nat := 2 ^ 32 - 1

/-- The greatest handle this endpoint's begin announced. The begin this client writes
omits `handle-max`, so this is the generated field table's declared default; allocation
is bounded by it rather than by a number typed here. -/
private def handleMax : Nat := (fieldDefault "begin" "handle-max").getD 0

/-- An empty link table on a session's channel. The channel is fixed at construction:
every link in the table belongs to that session, and no later call can move it. -/
def new (session : SpecAMQP.Client.Session.Session) : Link :=
  wrap { channelNumber := SpecAMQP.Client.Session.Session.channel session,
         localLinks := [], peerLinks := [] }

/-- The names of the links this endpoint attached, newest first. A caller names its link
when it detaches it; the corresponding local handle is exposed separately through
`handleFor` for a matching attached name and role. -/
def localNames (link : Link) : List String :=
  (unwrap link).localLinks.map (fun entry => entry.name)

/-- The names of the links the peer attached, newest first. -/
def peerNames (link : Link) : List String :=
  (unwrap link).peerLinks.map (fun entry => entry.name)

/-- The handle this endpoint's attach allocated for the link with this name and role, or
`none` when no such link is attached. A later frame on the link names this value in its
`handle` field, so an emitter reads it here rather than reconstructing an allocation.

The name and role select one of the caller's own attached links: a name it attached in the
other role, a name it never attached, and a handle a detach released are all `none`. The
read reports only a local handle — never a peer's input handle — and cannot construct,
move, or reuse one. -/
def handleFor (link : Link) (name : String) (role : Role) : Option Nat :=
  ((unwrap link).localLinks.find? (fun entry => entry.name == name && entry.role == role)).map
    (fun entry => entry.handle)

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

/-- One frame on this table's channel: no extended header, an AMQP type, and the
performative this operation wrote as the body. -/
private def frameOf (link : LinkImpl) (body : Value) : Frame :=
  { doff := 2
    frameType := .amqp
    channel := link.channelNumber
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
               message := failure.message, closesChannel := false }

/-- A terminus composite for one optional configured address: the generated type's
descriptor with a field list holding the address at terminus field 1 and no trailing
terminus fields, or `.null` when the address is unconfigured. -/
private def terminusOf (typeName : String) : Option String → Except Refusal Value
  | none => .ok .null
  | some address => do
      let descriptor ← descriptorOf typeName
      return .described descriptor (.list [.string address])

/-- The attach body: `name`, `handle`, and `role` in their declared order, optional
source and target terminus composites at the generated `source` and `target` fields, and
a sender's mandatory `initial-delivery-count` at the position the generated field table
declares. A receiver's attach with neither address configured stops after the role,
leaving the optional fields that follow it null; with an address configured it writes
explicit null settle-mode placeholders and stops at the last configured terminus field. -/
private def attachBody (name : String) (handle : Nat) (role : Role)
    (initialDeliveryCount : Nat) (source : Option String) (target : Option String) :
    Except Refusal Value := do
  let descriptor ← descriptorOf "attach"
  let sourceValue ← terminusOf "source" source
  let targetValue ← terminusOf "target" target
  let items :=
    match role with
    | .sender =>
        [.string name, .uint handle, .boolean (roleValue .sender),
         .null, .null, sourceValue, targetValue, .null, .null,
         .uint initialDeliveryCount]
    | .receiver =>
        match source, target with
        | none, none =>
            [.string name, .uint handle, .boolean (roleValue .receiver)]
        | some _, none =>
            [.string name, .uint handle, .boolean (roleValue .receiver),
             .null, .null, sourceValue]
        | none, some _ =>
            [.string name, .uint handle, .boolean (roleValue .receiver),
             .null, .null, .null, targetValue]
        | some _, some _ =>
            [.string name, .uint handle, .boolean (roleValue .receiver),
             .null, .null, sourceValue, targetValue]
  return .described descriptor (.list items)

/-- The detach body: its one mandatory field, `handle`. The optional `closed` and `error`
fields are omitted, so the detach does not claim the link was closed with an error. -/
private def detachBody (handle : Nat) : Except Refusal Value := do
  let descriptor ← descriptorOf "detach"
  return .described descriptor (.list [.uint handle])

/-- The smallest natural number not among `used`, scanning at most one candidate past the
number of used handles: with `n` handles in use, one of `0 … n` is free. -/
private def firstFree (used : List Nat) : Nat → Nat → Option Nat
  | _, 0 => none
  | candidate, fuel + 1 =>
      if used.contains candidate then firstFree used (candidate + 1) fuel
      else some candidate

/-- The output handle for a new local link: the smallest one not bound to another link,
within the range this endpoint's begin announced. A handle a detach released is free
again, so a later attach reuses it. -/
private def allocateHandle (link : LinkImpl) : Except Refusal Nat :=
  let used := link.localLinks.map (fun entry => entry.handle)
  match firstFree used 0 (used.length + 1) with
  | some handle =>
      if handle ≤ handleMax then .ok handle
      else
        .error (refusal internalErrorCondition "limit"
          s!"the session announced handle-max {handleMax}, and no free handle is inside \
            that range")
  | none =>
      .error (refusal internalErrorCondition "limit"
        "no free handle could be allocated inside the announced range")

/-- The link table without the first entry whose handle is `handle`, or unchanged when no
entry names it. A received detach naming a handle this endpoint does not have is
admitted and releases nothing. -/
private def withoutFirstHandle (handle : Nat) : List PeerLink → List PeerLink
  | [] => []
  | entry :: rest =>
      if entry.handle == handle then rest else entry :: withoutFirstHandle handle rest

/-- The link table without the first local entry with `name`, or unchanged when none
does. Allocation guarantees the handle is bound to one entry, and the caller names the
entry it just detached. -/
private def withoutFirstName (name : String) : List LocalLink → List LocalLink
  | [] => []
  | entry :: rest =>
      if entry.name == name then rest else entry :: withoutFirstName name rest

/-- Refuse a field value the four-octet `uint` form cannot carry. -/
private def checkUint (field : String) (value : Nat) : Except Refusal Unit :=
  if value ≤ uintMax then .ok ()
  else
    .error (refusal SpecAMQP.Client.Session.invalidFieldCondition "malformed"
      s!"{field} {value} does not fit the uint field: the greatest value is {uintMax}")

/-- The attach operation: allocate a handle, write the attach, and bind the link to the
handle under the caller's name.

The name identifies the link to the caller from here on, the role decides whether the
sender's `initial-delivery-count` field is written, and optional source and target
addresses are emitted as terminus composites. -/
private def attach (link : LinkImpl) (name : String) (role : Role)
    (initialDeliveryCount : Nat) (source : Option String) (target : Option String) :
    Except Refusal (LinkImpl × List (Effect Notification)) := do
  if link.localLinks.any (fun entry => entry.name == name && entry.role == role) then
    .error (refusal illegalStateCondition "illegalState"
      s!"a link named {name} is already attached with this role in this session: one \
        active link is identified by its name and its local role")
  let _ ←
    if role == .sender then checkUint "initial-delivery-count" initialDeliveryCount
    else pure ()
  let handle ← allocateHandle link
  let body ← attachBody name handle role initialDeliveryCount source target
  let octets ← octetsOf (frameOf link body)
  return ({ link with localLinks := { name, handle, role } :: link.localLinks },
    [Effect.octets octets, Effect.notification (.attached name)])

/-- The detach operation: release the local link with this name and write its detach.

A name that is not currently attached has no handle to name, so the request is refused
with the artifact's `unattached-handle` session error and no frame is written. The
emitted detach carries the handle the link's attach allocated, and the handle becomes
free for the next attach. -/
private def detach (link : LinkImpl) (name : String) :
    Except Refusal (LinkImpl × List (Effect Notification)) := do
  let entry ←
    match link.localLinks.find? (fun entry => entry.name == name) with
    | some entry => pure entry
    | none =>
        .error (refusal unattachedHandleCondition "illegalState"
          s!"the link {name} is not attached in this session, so there is no handle to \
            detach")
  let body ← detachBody entry.handle
  let octets ← octetsOf (frameOf link body)
  return ({ link with localLinks := withoutFirstName name link.localLinks },
    [Effect.octets octets, Effect.notification (.detached name)])

/-- The performative name a body carries, when its descriptor names a declared type. -/
private def performativeOf (body : Value) : Option String :=
  match body with
  | .described descriptor _ =>
      (SpecAMQP.Spec.Frame.typeOfDescriptor descriptor).map
        (fun declaration => declaration.name)
  | _ => none

/-- Read one complete frame from an octet buffer. The emitted buffers this layer's peer
exchanges carry one frame, so a reader that stops short of the buffer leaves trailing
octets the session would never see, and the buffer is refused at the frame boundary
rather than accepted on its valid prefix. -/
private def frameOfOctets (octets : Octets) : Except Refusal Frame := do
  let (frame, consumed) ←
    match SpecAMQP.Spec.Frame.readFrame octets with
    | .ok result => pure result
    | .error failure =>
        .error { condition := framingErrorCondition,
                 reasonClass := failure.reasonClass, message := failure.message,
                 closesChannel := true }
  if consumed ≠ octets.size then
    .error (refusal framingErrorCondition "malformed"
      s!"the frame reader consumed {consumed} of the {octets.size} octets, leaving \
        {octets.size - consumed} unconsumed; one complete frame was expected")
  return frame

/-- A received attach binds the peer's handle to a new entry, unless that handle is
already associated with a link. The reuse is `attach/field:handle.2`'s rule: an attach
using a handle already associated with a link is answered with the connection's close
carrying `handle-in-use`, and the link that held the handle stays in place because the
refusal returns no new table. -/
private def receiveAttach (link : LinkImpl) (body : Value) : Except Refusal LinkImpl := do
  let name ←
    match fieldValue "attach" "name" body with
    | some (.string name) => pure name
    | some _ =>
        .error (refusal SpecAMQP.Client.Session.invalidFieldCondition "malformed"
          "the attach's name field is not a string")
    | none =>
        .error (refusal SpecAMQP.Client.Session.invalidFieldCondition "malformed"
          "the attach carries no name")
  let handle ←
    match (fieldValue "attach" "handle" body).bind valueNat with
    | some handle => pure handle
    | none =>
        .error (refusal SpecAMQP.Client.Session.invalidFieldCondition "malformed"
          "the attach's handle field is not an integer")
  let role ←
    match (fieldValue "attach" "role" body).bind roleOfValue with
    | some role => pure role
    | none =>
        .error (refusal SpecAMQP.Client.Session.invalidFieldCondition "malformed"
          "the attach's role field is not one of the values the declared role type names")
  if handle > handleMax then
    .error (closingRefusal framingErrorCondition "limit"
      s!"handle {handle} is outside the range {handleMax} this endpoint's begin declared \
        it would accept")
  if link.peerLinks.any (fun entry => entry.handle == handle) then
    .error (closingRefusal handleInUseCondition "illegalState"
      s!"handle {handle} is already associated with a link, and a handle MUST NOT be \
        used for other open links")
  return { link with peerLinks := { name, handle, role } :: link.peerLinks }

/-- A received detach releases the link whose input handle it names. A detach naming a
handle this endpoint does not have is admitted and releases nothing: the links section
excepts the detach from its rule that input for a detached link endpoint is refused, and
the specification's own session machine admits it for the same reason. -/
private def receiveDetach (link : LinkImpl) (body : Value) : Except Refusal LinkImpl := do
  let handle ←
    match (fieldValue "detach" "handle" body).bind valueNat with
    | some handle => pure handle
    | none =>
        .error (refusal SpecAMQP.Client.Session.invalidFieldCondition "malformed"
          "the detach's handle field is not an integer")
  return { link with peerLinks := withoutFirstHandle handle link.peerLinks }

/-- Refuse an inbound link performative whose frame is not on the peer channel the
supplied session's received begin mapped. The mapping is the session layer's fact and
this layer's gate: a frame is this table's to answer only on that channel, so a session
with no mapping, or a frame carrying another channel, is refused at the link boundary
rather than silently ignored or applied to this table. The refused frame is the
non-closing framing error, because the buffer was read completely and classified before
the refusal. -/
private def checkIncomingChannel (session : SpecAMQP.Client.Session.Session)
    (frame : Frame) : Except Refusal Unit :=
  match SpecAMQP.Client.Session.Session.incomingChannel session with
  | some mapped =>
      if frame.channel == mapped then .ok ()
      else
        .error (refusal framingErrorCondition "illegalState"
          s!"an inbound link frame carries channel {frame.channel}, and this session's \
            incoming channel is {mapped}")
  | none =>
      .error (refusal framingErrorCondition "illegalState"
        "an inbound link frame arrived when this session has no incoming channel mapped")

/-- Refuse an inbound link performative in a session state that does not receive link
frames. A locally initiated session receives them once the peer's begin has mapped its
channel — `mapped` — and while an end it sent waits for the peer's end — `endSent`,
which retains the mapping. The states that receive nothing hold no mapping and are
refused by the channel gate first; this check still names every state so receive
permission stays its own rule rather than falling out of which states happen to hold a
mapping. -/
private def checkReceiveState (session : SpecAMQP.Client.Session.Session) :
    Except Refusal Unit :=
  match SpecAMQP.Client.Session.Session.status session with
  | .mapped | .endSent => .ok ()
  | .unmapped =>
      .error (refusal illegalStateCondition "illegalState"
        "an inbound attach or detach cannot be answered by a session that has not begun")
  | .beginSent =>
      .error (refusal illegalStateCondition "illegalState"
        "an inbound attach or detach cannot be answered before the peer's begin has \
          mapped the session's channel")
  | .endRcvd =>
      .error (refusal illegalStateCondition "illegalState"
        "an inbound attach or detach cannot be answered by a session that has received \
          its peer's end")

/-- Consume one inbound octet buffer: read its frame and answer an attach or a detach.
The complete frame's channel is gated against the supplied session's incoming mapping and
then against the states that may receive link frames, both before the table changes, so a
refused frame leaves every live link in place. A performative this layer does not own
leaves the table unchanged — the session and connection layers answer their own frames —
and neither case emits an effect, because a peer's frame is not this endpoint's
application request. -/
private def receive (session : SpecAMQP.Client.Session.Session) (link : LinkImpl)
    (octets : Octets) :
    Except Refusal (LinkImpl × List (Effect Notification)) := do
  let frame ← frameOfOctets octets
  let body ←
    match frame.body with
    | some body => pure body
    | none =>
        .error (refusal framingErrorCondition "malformed"
          "the frame carries no performative body")
  match performativeOf body with
  | some "attach" =>
      checkIncomingChannel session frame
      checkReceiveState session
      return (← receiveAttach link body, [])
  | some "detach" =>
      checkIncomingChannel session frame
      checkReceiveState session
      return (← receiveDetach link body, [])
  | _ => return (link, [])

/-- Dispatch one request of this layer's alphabet. -/
private def handle (link : LinkImpl) (request : Request) :
    Except Refusal (LinkImpl × List (Effect Notification)) :=
  match request with
  | .attach name role initialDeliveryCount source target =>
      attach link name role initialDeliveryCount source target
  | .detach name => detach link name

/-- Refuse a step offered a session other than the one the link belongs to. The channel
is what binds the two: the link was created on that session's channel, and an operation
answered on another session's behalf would cross sessions. -/
private def checkSession (session : SpecAMQP.Client.Session.Session) (link : LinkImpl) :
    Except Refusal Unit :=
  if SpecAMQP.Client.Session.Session.channel session == link.channelNumber then .ok ()
  else
    .error (refusal illegalStateCondition "illegalState"
      s!"the link belongs to channel {link.channelNumber}, and the supplied session is on \
        channel {SpecAMQP.Client.Session.Session.channel session}")

/-- Refuse a local attach or detach unless the supplied session is in `beginSent` or
`mapped`. A link exists inside a session once its begin has been written, and it stays
attachable after the peer's begin has mapped the channel: the attach or detach this
endpoint writes still carries its own outgoing channel. Before the begin, and after a
local end or a peer end has closed the lifecycle, the request is the typed illegal-state
refusal rather than a frame, and nothing is allocated or emitted. -/
private def checkActive (session : SpecAMQP.Client.Session.Session) : Except Refusal Unit :=
  match SpecAMQP.Client.Session.Session.status session with
  | .beginSent | .mapped => .ok ()
  | .unmapped =>
      .error (refusal illegalStateCondition "illegalState"
        "a local attach or detach requires a begun session, and this session has not \
          begun")
  | .endSent =>
      .error (refusal illegalStateCondition "illegalState"
        "a local attach or detach cannot be answered by a session that has ended")
  | .endRcvd =>
      .error (refusal illegalStateCondition "illegalState"
        "a local attach or detach cannot be answered by a session that has received its \
          peer's end")

/-- Consume one engine event on behalf of the session the caller currently holds.

The supplied session must be the one the link belongs to, so a session on another
channel is refused before any event is answered. A local attach or detach is then
answered while that session is `beginSent` or `mapped`; before the begin and after the
end it is the same typed refusal, with no allocation, state change, or frame. An inbound
octet buffer is this layer's to answer when it carries a peer attach or detach on the
peer channel the supplied session's received begin mapped, and only while that session
may receive link frames; a transport close and a tick are not, so those events leave the
state unchanged and emit nothing. The function is total over the event alphabet because
the engine's input type is. -/
def step (session : SpecAMQP.Client.Session.Session) (link : Link)
    (event : Event Request) :
    Except Refusal (Link × List (Effect Notification)) :=
  let impl := unwrap link
  let answer : Except Refusal (LinkImpl × List (Effect Notification)) := do
    checkSession session impl
    match event with
    | Event.request request =>
        checkActive session
        handle impl request
    | Event.octets data => receive session impl data
    | Event.channelClosed | Event.tick _ => .ok (impl, [])
  match answer with
  | .ok (next, effects) => .ok (wrap next, effects)
  | .error refusal => .error refusal

end Link

end SpecAMQP.Client.Link
