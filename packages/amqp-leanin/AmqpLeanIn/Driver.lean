import AmqpLeanIn.Auth
import AmqpLeanIn.Channel
import AmqpLeanIn.Error
import Client.Connection
import Client.Disposition
import Client.Link
import Client.Message
import Client.Session
import Client.Settlement
import Client.State
import Client.Transfer
import Generated.Oasis.Types
import LeanIn.Runtime.Basic
import LeanIn.Runtime.Time
import LeanIn.Task.Basic
import LeanIn.Task.Error
import LeanIn.Task.Sync
import Spec.Codec
import Spec.Connection
import Spec.Frame
import Spec.Session

/-!
# The LeanIn client driver

This module is the runtime side of the client: one connection owner, one reader, one
writer gate, and the mailboxes that connect them. It drives the pure engines the root
package provides — `Client.Connection`, `Client.Session`, `Client.Link`,
`Client.Transfer`, `Client.Disposition`, `Client.Settlement` — and never reimplements
what those engines decide.

The security layer runs before all of them: `connectOnce` performs the SASL exchange the
environment selects on the channel `Channel.connect` returned, and only after it
establishes does the computation create the owner, reader, and writer and begin the AMQP
header exchange. A failed exchange closes that channel and reports the typed failure; it
does not retry.

## Ownership

The owner is a single long-lived computation on the carrier loop. Every mutable field of
the driver's state is touched only by an owner step: the connect handshake, the owner
loop, and the command handlers it dispatches. A public caller never touches the channel
or an engine; it hands a command to the owner's command mailbox and waits for the reply
that the owner resolves. The caller and the owner are separate computations on the same
loop, so the hand-off is a `Task.Sync.Channel` send: when the owner is parked on an empty
mailbox, the send wakes it through the runtime's shared inject, which is the same
cross-thread delivery a `Runtime.Handle.spawn` performs.

The reader is spawned from the connect step and owns every read. It splits the byte
stream into complete frames and posts each frame to the owner. The writer is spawned
from the same step and owns every write, including the close; a write is a message to
its mailbox carrying the cell its completion lands in. Nothing else writes the socket.

## Receive

The landed engines emit transfers and dispositions but do not receive them, so this
module supplies the minimal inbound path the receive side needs. Attach and detach are
still validated by `Client.Link`; only after that step accepts a peer attach does the
driver retain the peer's handle and role, because a transfer routes by the handle the
peer allocated and the link engine does not expose peer handles. The retained table is a
routing observation, not a second link state.

An inbound transfer is assembled by its handle and delivery-id until its `more` flag is
clear, then decoded with the message codec. A sender-settled delivery needs no answer;
an unsettled one is accepted through `Client.Settlement`, whose receiver-settle-mode
default settles it immediately. The decoded message is posted to the receive mailbox.

Two credit ledgers are kept, and neither is read as the other's permission:

* The client's receiver link. After the attach, the driver writes one flow granting the
  peer a fixed link credit of 8. The grant is debited once per new inbound delivery, not
  once per transfer frame; inbound transfer frames are separately accounted against the
  announced incoming window. There is no replenishment.
* The client's sender link. A peer flow naming the peer's receiver endpoint sets the
  sender's credit limit to that flow's `delivery-count` plus `link-credit`; the client's
  own delivery count is incremented once per accepted new delivery, and remaining credit
  is the limit minus that count. A send with no remaining credit is refused and writes
  nothing. The client's own flow grant never authorizes its sends.

The session's window arithmetic is the specification's own `SpecAMQP.Spec.Session.Windows`
value, used only as arithmetic: it is initialized by this client's Begin (0/64/64), the
accepted peer Begin supplies the peer's next-outgoing-id and windows, every peer Flow
updates it regardless of link handle, the receiver flow advertises
`windows.nextIncomingId`, each sent transfer calls `afterSendingTransfer`, and each
received transfer calls `afterReceivingTransfer`. A send is refused when the peer's
incoming session window is exhausted, independently of link credit.

This is the minimum the receive and send paths need, not a flow-control engine: no
replenishment, drain, echo, available policy, or second session machine.

## Close and accounting

Every accepted send is recorded in the client's ledger with the exact delivery-tag its
transfer carries. A receiver-role disposition from the peer's receiving endpoint updates
the records its inclusive delivery-number range names with the exact outcome state it
carries, including an explicit null; an absent state preserves the record's previous
outcome. Only a settled disposition moves those records from outstanding to settled, so
outcome and settlement stay independent. A disposition for another role, a range with
`first > last`, or a range matching no record leaves the ledger unchanged.

`drain` stops accepting sends and reports the ledger. `close` detaches the links, ends
the session, closes the connection, closes the channel through the writer, closes both
mailboxes, answers commands buffered behind it with `Error.closed`, and terminates the
owner; the caller awaits that termination before it sees the answer. After a fatal
failure the command mailbox stays open so `close` can still be submitted: that close
closes through the writer and channel, closes the mailboxes, terminates the owner, and
reports the original stored failure rather than a cleanup failure. A close never implies
a settlement the peer did not send.
-/

namespace AmqpLeanIn.Client

open SpecAMQP.Harness (Octets)
open SpecAMQP.Spec.Connection (choiceValue? fieldValue valueNat)

/-- The client's freeform message model: the root package's AMQP 1.0 format-0 message. -/
abbrev Message := SpecAMQP.Client.Message

/-- Options for one connection.

`caFile`, `timeout`, `stop`, and `clock` are handed to `AmqpLeanIn.Channel.connect` and
its operations unchanged. The protocol shape is fixed by this driver rather than by a
caller: one session on channel 0, one sender link, one receiver link, session windows of
64, and one receiver link-credit grant of 8. -/
structure Options where
  /-- CA bundle added to the platform's default trust roots. -/
  caFile : Option System.FilePath := none
  /-- A budget for the connection attempt, as `AmqpLeanIn.Channel` reads it. -/
  timeout : Option Std.Time.Millisecond.Offset := none
  /-- A stop that cancels the connection attempt. -/
  stop : Option (LeanIn.Task.Task Unit) := none
  /-- The clock the channel's read and write races use. -/
  clock : Option LeanIn.Runtime.Clock := none

/-- The container id the client's `open` declares. -/
private def containerId : String := "amqp-leanin-client"

/-- The one session channel this client uses. -/
private def sessionChannel : Nat := 0

/-- The name of the link the client sends on. -/
private def sendLinkName : String := "send"

/-- The name of the link the client receives on. -/
private def receiveLinkName : String := "receive"

/-- The session window the client announces in both directions. -/
private def sessionWindow : Nat := 64

/-- The receiver link credit the client grants the peer once. -/
private def linkCreditGrant : Nat := 8

/-- What a client operation reports instead of a diagnostic string.

A transport failure is the channel's typed error. `closed` is the client's own terminal
state: the command mailbox or the receive mailbox ended. `authentication` is the security
layer's failure, naming only the SASL mechanism and the outcome the peer or the layer
reported — never a credential. `config` is the environment's policy pair being
incomplete or empty; it carries no value at all, so its fixed rendering is the whole
diagnostic. `protocol` is a refusal from an engine or from the driver's inbound path,
carrying the same condition, reason class, and message the engine names. -/
inductive Error where
  | transport (error : AmqpLeanIn.Error)
  | closed
  /-- The SASL dialogue did not establish: only its mechanism and outcome are carried. -/
  | authentication (mechanism outcome : String)
  /-- The environment's policy name/key pair is incomplete or empty. No payload. -/
  | config
  | protocol (condition : String) (reasonClass : String) (message : String)

/-- A message the peer delivered on the client's receiver link.

`deliveryId` is the delivery-number the transfer carried; the client answers an
unsettled delivery with a disposition naming it. -/
structure Received where
  /-- The decoded message, sections in wire order. -/
  message : Message
  /-- The delivery-number the transfer carried. -/
  deliveryId : Nat

/-- One accepted delivery as the ledger reports it.

`deliveryTag` is the exact tag the transfer carried. `outcome` is the peer's
disposition `state` value exactly as decoded, including an explicit null, or `none` when
no disposition has supplied one. Settlement and outcome are independent: an unsettled
disposition may carry an outcome, and a state's presence does not settle anything. -/
structure AccountingEntry where
  /-- The delivery-number the transfer carried. -/
  deliveryId : Nat
  /-- The exact delivery-tag the transfer carried. -/
  deliveryTag : Octets
  /-- The peer's disposition state, when one was supplied. -/
  outcome : Option SpecAMQP.Spec.Codec.Value

/-- The client's unsettled-delivery accounting at one moment.

`settled` lists the accepted deliveries a settled peer disposition has confirmed;
`outstanding` lists those still awaiting one. Both are ascending by delivery-number, so
two reports of the same ledger are the same lists. -/
structure Accounting where
  /-- Peer-confirmed deliveries, ascending by delivery-number. -/
  settled : List AccountingEntry
  /-- Accepted deliveries still unsettled, ascending by delivery-number. -/
  outstanding : List AccountingEntry

/-! ## The owner's vocabulary and state -/

/-- What a public caller asks the owner to do. The reply cell is where the owner's
answer lands; the caller waits on it, and nothing else resolves it. -/
private inductive Command where
  | send (message : Message) (reply : LeanIn.Task.Join (Except Error Nat))
  | accounting (reply : LeanIn.Task.Join (Except Error Accounting))
  | drain (reply : LeanIn.Task.Join (Except Error Accounting))
  | close (reply : LeanIn.Task.Join (Except Error Accounting))

/-- What the owner consumes: a caller command, a complete inbound frame, or a failure
the reader observed. -/
private inductive Event where
  | command (command : Command)
  | inbound (bytes : ByteArray)
  | failed (error : Error)

/-- What one writer message carries: a complete buffer, or the channel's single close.
The completion cell reports the operation's outcome to the owner. -/
private inductive WriteOp where
  | write (bytes : ByteArray) (done : LeanIn.Task.Join (Except Error Unit))
  | close (done : LeanIn.Task.Join (Except Error Unit))

/-- The key a client's representation is held behind. Its only value is declared here,
so no caller outside this module can apply the public handle's function and reach the
mailboxes. -/
private inductive ClientKey where
  | key

/-- The mailboxes a public caller holds. A caller can submit commands and receive
deliveries; it cannot reach the owner's state, the channel, or an engine. -/
private structure ClientImpl where
  /-- The owner's command and inbound-event mailbox. -/
  events : LeanIn.Task.Sync.Channel Event
  /-- The messages the owner has decoded for public receive. -/
  deliveries : LeanIn.Task.Sync.Channel (Except Error Received)
  /-- The first transport cause the owner recorded for this connection. A receive that
  finds the drained and closed mailbox reports it instead of a plain close. -/
  transportCause : IO.Ref (Option Error)
  /-- The owner computation, awaited by a public close after its command is answered so
  the caller observes termination rather than a still-running owner. -/
  ownerTask : LeanIn.Task.Task Unit

/-- A connected client. The public type is a function from a key this module alone can
produce, so unfolding it yields no reachable representation: a caller cannot construct
one, and every operation the façade exposes is a request to the owner. -/
def Client : Type := ClientKey → ClientImpl

/-- The client's lifecycle as the owner sees it. `connecting` lasts until the handshake
has exchanged the protocol header, both opens, and both begins; `draining` refuses new
sends after `drain`; `closed` is terminal. -/
private inductive Phase where
  | connecting
  | open
  | draining
  | closed

/-- The routing observation for one peer-attached link: the handle the peer allocated,
the name it attached under, and the role of its endpoint. It is recorded only after
`Client.Link` accepts the peer attach and is removed when that link accepts the detach. -/
private structure PeerRoute where
  handle : Nat
  name : String
  role : SpecAMQP.Client.Link.Role
  /-- The sender's `initial-delivery-count` when the peer attached as sender; a
  receiver endpoint's attach carries none. It is retained, not interpreted. -/
  initialDeliveryCount : Option Nat

/-- One accepted send that has not been settled by a peer disposition. -/
private structure Outstanding where
  deliveryId : Nat
  deliveryTag : Octets
  role : SpecAMQP.Client.Link.Role
  linkName : String
  outcome : Option SpecAMQP.Spec.Codec.Value

/-- One inbound delivery being assembled across transfers. -/
private structure Assembly where
  handle : Nat
  deliveryId : Nat
  settledBySender : Bool
  payload : Octets

/-- The owner's state. Every field is touched only by an owner step, so a plain
reference is sufficient; no lock protects it because no other computation reads it. -/
private structure State where
  connection : SpecAMQP.Client.Connection.Engine
  session : SpecAMQP.Client.Session.Session
  link : SpecAMQP.Client.Link.Link
  transfer : SpecAMQP.Client.Transfer.Transfer
  settlement : SpecAMQP.Client.Settlement.Settlement
  phase : Phase
  closedOk : Bool
  failure : Option Error
  nextDelivery : Nat
  peerRoutes : List PeerRoute
  outstanding : List Outstanding
  settled : List AccountingEntry
  assembly : Option Assembly
  sendLink : String
  receiveLink : String
  channelNumber : Nat
  /-- The number of new deliveries the peer has started on the client's receiver link.
  It is added to the peer sender attach's initial delivery count in the one receiver
  flow this client emits. -/
  receivedDeliveries : Nat
  /-- The number of inbound transfer frames the peer has written, continuations
  included. It is accounted against the announced incoming window. -/
  receivedTransfers : Nat
  /-- The credit limit a peer flow granted the client's sender link: its `delivery-count`
  plus its `link-credit`, so a later flow is an update to the limit rather than a fresh
  spendable balance. Zero before the first such flow. -/
  senderCreditLimit : Nat
  /-- The client's sender delivery count: one more after each accepted new delivery.
  Remaining credit is `senderCreditLimit - senderDeliveryCount`, floored at zero. -/
  senderDeliveryCount : Nat
  /-- The specification's session flow-control arithmetic, kept for the session fields
  the driver must advertise and enforce. It is arithmetic only: no second session
  machine is instantiated. -/
  windows : SpecAMQP.Spec.Session.Windows

/-- What the owner holds: the socket it writes and reads, the two mailboxes it fills and
drains, and the state reference. -/
private structure Owner where
  socket : AmqpLeanIn.Channel.Channel
  events : LeanIn.Task.Sync.Channel Event
  writes : LeanIn.Task.Sync.Channel WriteOp
  deliveries : LeanIn.Task.Sync.Channel (Except Error Received)
  /-- The first transport cause the owner recorded for this connection. -/
  transportCause : IO.Ref (Option Error)
  state : IO.Ref State

/-! ## Sequencing helpers -/

/-- Lift one `IO` action into a failing computation. The standard lift is only
available for `EAsync IO.Error`, so the driver's own error type needs this bridge. -/
private def io {α : Type} (act : IO α) : LeanIn.Task.EAsync Error α :=
  LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.ofIO act)

/-- Map the channel's error carrier into the client's. -/
private def transportError {α : Type} (work : LeanIn.Task.EAsync AmqpLeanIn.Error α) :
    LeanIn.Task.EAsync Error α :=
  ⟨fun k ctx => work.step (fun result ctx' => k (result.mapError Error.transport) ctx') ctx⟩

/-- Map the security layer's failure into the client's typed error. The security layer
carries only a mechanism and an outcome for a failed dialogue and no value for an
incomplete configuration, so no environment value can reach a caller through this map. -/
private def authenticationFailure : AmqpLeanIn.Auth.Failure → Error
  | .config => .config
  | .authentication mechanism outcome => .authentication mechanism outcome
  | .transport error => .transport error

/-- A security-layer computation with its failure carried into the client's. -/
private def authentication {α : Type}
    (work : LeanIn.Task.EAsync AmqpLeanIn.Auth.Failure α) :
    LeanIn.Task.EAsync Error α :=
  ⟨fun k ctx => work.step (fun result ctx' =>
    k (result.mapError authenticationFailure) ctx') ctx⟩

/-- Wait on a reply or completion cell. A cell that already holds its value resumes the
waiter in-step rather than parking it. -/
private def awaitCell {α : Type} (cell : LeanIn.Task.Join (Except Error α)) :
    LeanIn.Task.EAsync Error α :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady cell ctx (fun result ctx' => k result ctx')⟩

/-- Resolve a reply or completion cell from the resolving step's own route. -/
private def resolveCell {α : Type} (cell : LeanIn.Task.Join (Except Error α))
    (result : Except Error α) : LeanIn.Task.EAsync Error Unit := do
  let push ← LeanIn.Task.EAsync.ofAsync (ε := Error) LeanIn.Task.Async.push
  io (LeanIn.Task.Join.resolve cell push result)

/-- Run one teardown step and report the failure it hit rather than aborting the rest of
the teardown. The first such failure is what close reports. -/
private def attempt (step : LeanIn.Task.EAsync Error Unit) :
    LeanIn.Task.EAsync Error (Option Error) := do
  try
    step
    pure (none : Option Error)
  catch failure =>
    pure (some failure)

/-- The failure a caller sees for an engine refusal or a driver-level protocol failure. -/
private def protocolError (condition reasonClass message : String) : Error :=
  .protocol condition reasonClass message

/-- The `amqp-error` choice the artifact names `internal-error`: the condition a driver
path that the declared surface leaves unreachable is reported under. -/
private def internalErrorCondition : String :=
  (choiceValue? "amqp-error" "internal-error").getD
    "the amqp-error choice declares no internal-error"

/-- The `connection-error` choice the artifact names `framing-error`: the condition a
frame or message that cannot be read is reported under. -/
private def framingErrorCondition : String :=
  SpecAMQP.Spec.Connection.framingError

/-- The `amqp-error` choice the artifact names `illegal-state`: the condition a request
the client's lifecycle does not permit is refused under. -/
private def illegalStateCondition : String :=
  SpecAMQP.Client.Session.illegalStateCondition

/-- Insert one ledger entry into a delivery-number-ordered list. -/
private def insertEntry (entry : AccountingEntry) :
    List AccountingEntry → List AccountingEntry
  | [] => [entry]
  | head :: tail =>
      if entry.deliveryId ≤ head.deliveryId then entry :: head :: tail
      else head :: insertEntry entry tail

/-- Order a ledger list by delivery-number so a report does not depend on arrival
order. Immutable lists are short here, and an insertion sort keeps the definition
structural. -/
private def sortEntries : List AccountingEntry → List AccountingEntry
  | [] => []
  | head :: tail => insertEntry head (sortEntries tail)

/-- The ledger record for one outstanding delivery. -/
private def Outstanding.toEntry (entry : Outstanding) : AccountingEntry :=
  { deliveryId := entry.deliveryId, deliveryTag := entry.deliveryTag,
    outcome := entry.outcome }

/-- The ledger as a caller sees it. -/
private def accountingOf (state : State) : Accounting :=
  { settled := sortEntries state.settled
    outstanding := sortEntries (state.outstanding.map (fun entry => entry.toEntry)) }

/-- The role a received attach's `role` field names, or `none` for a boolean the
generated choices do not distinguish. -/
private def roleOfBit (bit : Bool) : Option SpecAMQP.Client.Link.Role :=
  let sender := (choiceValue? "role" "sender").getD "false" == "true"
  let receiver := (choiceValue? "role" "receiver").getD "true" == "true"
  if bit == sender && bit != receiver then some .sender
  else if bit == receiver && bit != sender then some .receiver
  else none

/-- A performative's declared name, when the frame body is a described value whose
descriptor the generated table declares. -/
private def performativeOf (body : SpecAMQP.Spec.Codec.Value) : Option String :=
  match body with
  | .described descriptor _ =>
      (SpecAMQP.Spec.Frame.typeOfDescriptor descriptor).map (fun declaration => declaration.name)
  | _ => none

/-- The peer route a received attach declares, read only after `Client.Link` accepted
the frame, so the fields are present and typed. -/
private def peerRouteOf (body : SpecAMQP.Spec.Codec.Value) : Option PeerRoute := do
  let name ←
    match fieldValue "attach" "name" body with
    | some (.string text) => some text
    | _ => none
  let handle ← (fieldValue "attach" "handle" body).bind valueNat
  let role ←
    match fieldValue "attach" "role" body with
    | some (.boolean bit) => roleOfBit bit
    | _ => none
  let initialDeliveryCount :=
    (fieldValue "attach" "initial-delivery-count" body).bind valueNat
  return { handle, name, role, initialDeliveryCount }

/-! ## The writer -/

/-- Write one buffer through the writer's mailbox and wait for its completion. -/
private def writeBytes (owner : Owner) (bytes : ByteArray) : LeanIn.Task.EAsync Error Unit := do
  let done ← io (LeanIn.Task.Join.new (α := Except Error Unit))
  let mailboxResult ← LeanIn.Task.EAsync.ofAsync
    (LeanIn.Task.Sync.Channel.send owner.writes (.write bytes done))
  match mailboxResult with
  | .sent => awaitCell done
  | .closed => throw Error.closed
  | .full =>
      throw (protocolError internalErrorCondition "unsupported"
        "a blocking write-mailbox send reported a full channel")

/-- Write one engine buffer, converting the codec's `Array UInt8` view to the channel's
`ByteArray` without copying (`ByteArray.mk` and `.data` are inverse). -/
private def writeOctets (owner : Owner) (octets : Octets) : LeanIn.Task.EAsync Error Unit :=
  writeBytes owner (ByteArray.mk octets)

/-- Close the channel through the writer. A mailbox already closed means the writer has
completed its single close, so the close is already done. -/
private def closeThroughWriter (owner : Owner) : LeanIn.Task.EAsync Error Unit := do
  let done ← io (LeanIn.Task.Join.new (α := Except Error Unit))
  let mailboxResult ← LeanIn.Task.EAsync.ofAsync
    (LeanIn.Task.Sync.Channel.send owner.writes (.close done))
  match mailboxResult with
  | .sent => awaitCell done
  | .closed => pure ()
  | .full =>
      throw (protocolError internalErrorCondition "unsupported"
        "a blocking close-mailbox send reported a full channel")

/-- Write the octets of an engine effect list, in order. A notification is the engine's
report to its own application and has no wire action; a close request is one no engine
in this path emits, so it is reported rather than silently obeyed. -/
private def writeEffects (owner : Owner) {ν : Type}
    (effects : List (SpecAMQP.Client.State.Effect ν)) : LeanIn.Task.EAsync Error Unit :=
  match effects with
  | [] => pure ()
  | effect :: rest =>
      match effect with
      | .octets data => do
          writeOctets owner data
          writeEffects owner rest
      | .notification _ => writeEffects owner rest
      | .closeChannel =>
          throw (protocolError internalErrorCondition "unsupported"
            "an engine asked for the channel to close, and the driver closes the channel only when the caller does")

/-- Resolve every write still queued behind the channel's close with the terminal
failure, so no caller waits on a cell the writer never reaches. -/
private def failQueuedWrites (push : LeanIn.Task.Item → BaseIO Unit) :
    List WriteOp → LeanIn.Task.Async Unit
  | [] => pure ()
  | .write _ done :: rest => do
      LeanIn.Task.Async.ofIO (LeanIn.Task.Join.resolve done push (.error Error.closed))
      failQueuedWrites push rest
  | .close done :: rest => do
      LeanIn.Task.Async.ofIO (LeanIn.Task.Join.resolve done push (.error Error.closed))
      failQueuedWrites push rest

/-- The writer: one computation, one socket write path. It takes a buffer or the close,
performs it, and resolves the operation's cell with the channel's typed outcome. The
close is the writer's last operation; anything still queued behind it fails closed. -/
private partial def writerLoop (owner : Owner) : LeanIn.Task.Async Unit := do
  let operation ← LeanIn.Task.Sync.Channel.recv owner.writes
  match operation with
  | .closed => pure ()
  | .empty => writerLoop owner
  | .value writeOp =>
      match writeOp with
      | .write bytes done => do
          let outcome : Except Error Unit ← transportError (AmqpLeanIn.Channel.write owner.socket bytes {})
          let push ← LeanIn.Task.Async.push
          match outcome with
          | .ok () => LeanIn.Task.Async.ofIO (LeanIn.Task.Join.resolve done push (.ok ()))
          | .error failure =>
              LeanIn.Task.Async.ofIO (LeanIn.Task.Join.resolve done push (.error failure))
          writerLoop owner
      | .close done => do
          let outcome : Except Error Unit ← transportError (AmqpLeanIn.Channel.close owner.socket)
          let push ← LeanIn.Task.Async.push
          match outcome with
          | .ok () => LeanIn.Task.Async.ofIO (LeanIn.Task.Join.resolve done push (.ok ()))
          | .error failure =>
              LeanIn.Task.Async.ofIO (LeanIn.Task.Join.resolve done push (.error failure))
          LeanIn.Task.Async.ofIO (LeanIn.Task.Sync.Channel.close owner.writes)
          let rest ← LeanIn.Task.Sync.Channel.drain owner.writes
          failQueuedWrites push rest

/-! ## The reader -/

/-- The big-endian number the frame header's first four octets carry. -/
private def be32 (bytes : ByteArray) (start : Nat) : Nat :=
  (bytes.data.extract start (start + 4)).foldl (fun acc byte => acc * 256 + byte.toNat) 0

/-- Whether the octets start with the AMQP protocol header's magic, which is how the
one-time header exchange is told apart from a frame header. -/
private def looksLikeHeader (bytes : ByteArray) : Bool :=
  bytes.size >= 8 &&
    bytes.data.extract 0 4 == (#[65, 77, 81, 80] : Array UInt8)

/-- Read exactly `count` bytes from the socket. -/
private def readExact (owner : Owner) (count : Nat) : LeanIn.Task.EAsync Error ByteArray :=
  transportError (AmqpLeanIn.Channel.readExact owner.socket count {})

/-- Post one reader failure to the owner and stop reading. A closed mailbox means the
owner has already finished, so the failure has nowhere to go. -/
private def postFailure (owner : Owner) (failure : Error) : LeanIn.Task.Async Unit := do
  let _ ← LeanIn.Task.Sync.Channel.send owner.events (.failed failure)
  pure ()

/-- The reader: split the byte stream into the one-time protocol header and complete
frames, and post each to the owner. The frame's declared SIZE decides how many further
octets to read, so a frame is never handed on in pieces or joined with its neighbour. -/
private partial def readerLoop (owner : Owner) : LeanIn.Task.Async Unit := do
  let first : Except Error ByteArray ← readExact owner 8
  match first with
  | .error failure => postFailure owner failure
  | .ok octets =>
      if looksLikeHeader octets then
        let _ ← LeanIn.Task.Sync.Channel.send owner.events (.inbound octets)
        readerLoop owner
      else do
        let size := be32 octets 0
        if size < 8 then
          postFailure owner (protocolError framingErrorCondition "malformed"
            s!"a frame header declares {size} octets, below the 8-octet frame header")
        else do
          let rest : Except Error ByteArray ← readExact owner (size - 8)
          match rest with
          | .error failure => postFailure owner failure
          | .ok tail =>
              let _ ← LeanIn.Task.Sync.Channel.send owner.events (.inbound (octets ++ tail))
              readerLoop owner

/-! ## Engine steps -/

/-- Apply one inbound buffer to the connection engine and write whatever the layer
wrote in answer (only a failed header negotiation writes here). -/
private def stepConnectionOctets (owner : Owner) (octets : Octets) :
    LeanIn.Task.EAsync Error Unit := do
  let state ← io owner.state.get
  match SpecAMQP.Client.Connection.step state.connection
      (SpecAMQP.Client.State.Event.octets octets) with
  | .error reason =>
      throw (protocolError reason.condition reason.reasonClass reason.detail)
  | .ok (connection, effects) => do
      io (owner.state.set { state with connection := connection })
      writeEffects owner effects

/-- Offer one connection request to the engine and write its frame. -/
private def stepConnectionRequest (owner : Owner)
    (request : SpecAMQP.Client.Connection.Request) : LeanIn.Task.EAsync Error Unit := do
  let state ← io owner.state.get
  match SpecAMQP.Client.Connection.step state.connection
      (SpecAMQP.Client.State.Event.request request) with
  | .error reason =>
      throw (protocolError reason.condition reason.reasonClass reason.detail)
  | .ok (connection, effects) => do
      io (owner.state.set { state with connection := connection })
      writeEffects owner effects

/-- Answer one inbound session frame with the session engine. -/
private def stepSessionOctets (owner : Owner) (octets : Octets) :
    LeanIn.Task.EAsync Error Unit := do
  let state ← io owner.state.get
  match SpecAMQP.Client.Session.Session.step state.session
      (SpecAMQP.Client.State.Event.octets octets) with
  | .error reason =>
      throw (protocolError reason.condition reason.reasonClass reason.message)
  | .ok (session, effects) => do
      io (owner.state.set { state with session := session })
      writeEffects owner effects

/-- Offer one session request to the engine and write its frame. -/
private def stepSessionRequest (owner : Owner)
    (request : SpecAMQP.Client.Session.Request) : LeanIn.Task.EAsync Error Unit := do
  let state ← io owner.state.get
  match SpecAMQP.Client.Session.Session.step state.session
      (SpecAMQP.Client.State.Event.request request) with
  | .error reason =>
      throw (protocolError reason.condition reason.reasonClass reason.message)
  | .ok (session, effects) => do
      io (owner.state.set { state with session := session })
      writeEffects owner effects

/-- Offer one link request to the engine and write its frame. -/
private def stepLinkRequest (owner : Owner)
    (request : SpecAMQP.Client.Link.Request) : LeanIn.Task.EAsync Error Unit := do
  let state ← io owner.state.get
  match SpecAMQP.Client.Link.Link.step state.session state.link
      (SpecAMQP.Client.State.Event.request request) with
  | .error reason =>
      throw (protocolError reason.condition reason.reasonClass reason.message)
  | .ok (link, effects) => do
      io (owner.state.set { state with link := link })
      writeEffects owner effects

/-- Grant the peer one link-credit window on the client's receiver link. The flow is
emitted only after `Client.Link` accepted the peer sender attach for that link, and its
`delivery-count` starts at that attach's mandatory `initial-delivery-count` plus the
new deliveries received so far. The handle is this client's local receiver handle; the
credit is the one fixed grant. -/
private def sendReceiverFlow (owner : Owner) (initialCount : Nat) :
    LeanIn.Task.EAsync Error Unit := do
  let state ← io owner.state.get
  let handle ←
    match SpecAMQP.Client.Link.Link.handleFor state.link state.receiveLink .receiver with
    | some handle => pure handle
    | none =>
        throw (protocolError internalErrorCondition "illegalState"
          s!"the receiver link {state.receiveLink} has no local handle to grant credit on")
  let descriptor : SpecAMQP.Spec.Codec.Value ←
    match SpecAMQP.Generated.Oasis.descriptorOf "flow" with
    | some declaration =>
        pure (.ulong (declaration.domain * 2 ^ 32 + declaration.code))
    | none =>
        throw (protocolError internalErrorCondition "unsupported"
          "the declared surface defines no flow performative")
  let body : SpecAMQP.Spec.Codec.Value :=
    .described descriptor (.list
      [ .uint state.windows.nextIncomingId
      , .uint state.windows.incomingWindow
      , .uint state.windows.nextOutgoingId
      , .uint state.windows.outgoingWindow
      , .uint handle
      , .uint (initialCount + state.receivedDeliveries)
      , .uint linkCreditGrant ])
  let frame : SpecAMQP.Spec.Frame.Frame :=
    { doff := 2, frameType := .amqp, channel := state.channelNumber,
      extended := #[], body := some body, payload := #[] }
  match SpecAMQP.Spec.Frame.writeFrame frame with
  | .error reason =>
      throw (protocolError internalErrorCondition reason.reasonClass reason.message)
  | .ok octets => writeOctets owner octets

/-! ## Inbound link, transfer, disposition, and flow -/

/-- Apply an accepted peer Begin's mandatory session fields to the driver's window
arithmetic. The begin must already have been accepted by `Client.Session` (the session is
mapped); a begin in any other state is not this client's to apply. -/
private def applyPeerBegin (owner : Owner) (body : SpecAMQP.Spec.Codec.Value) :
    LeanIn.Task.EAsync Error Unit := do
  let state ← io owner.state.get
  if SpecAMQP.Client.Session.Session.status state.session != .mapped then
    pure ()
  else
    let field (name : String) : Except Error Nat :=
      match (fieldValue "begin" name body).bind valueNat with
      | some value => .ok value
      | none =>
          .error (protocolError SpecAMQP.Client.Session.invalidFieldCondition "malformed"
            s!"the peer begin does not carry a numeric {name}")
    let nextOutgoing ←
      match field "next-outgoing-id" with
      | .ok value => pure value
      | .error failure => throw failure
    let incoming ←
      match field "incoming-window" with
      | .ok value => pure value
      | .error failure => throw failure
    let outgoing ←
      match field "outgoing-window" with
      | .ok value => pure value
      | .error failure => throw failure
    io (owner.state.set
      { state with
        windows := SpecAMQP.Spec.Session.Windows.afterReceivingBegin
          state.windows nextOutgoing incoming outgoing })

/-- Answer an inbound attach through `Client.Link`, then retain the peer's handle for
transfer routing. The route is recorded only after the link engine accepted the frame. -/
private def handleAttach (owner : Owner) (octets : Octets)
    (body : SpecAMQP.Spec.Codec.Value) : LeanIn.Task.EAsync Error Unit := do
  let state ← io owner.state.get
  match SpecAMQP.Client.Link.Link.step state.session state.link
      (SpecAMQP.Client.State.Event.octets octets) with
  | .error reason =>
      throw (protocolError reason.condition reason.reasonClass reason.message)
  | .ok (link, effects) =>
      match peerRouteOf body with
      | none =>
          throw (protocolError framingErrorCondition "malformed"
            "a peer attach accepted by the link engine carries no routable handle")
      | some route => do
          let next : State :=
            { state with link := link, peerRoutes := route :: state.peerRoutes }
          if route.role == .sender && route.name == state.receiveLink then
            match route.initialDeliveryCount with
            | none =>
                throw (protocolError framingErrorCondition "malformed"
                  s!"the peer sender attach for {state.receiveLink} carries no initial-delivery-count")
            | some initialCount => do
                io (owner.state.set next)
                writeEffects owner effects
                sendReceiverFlow owner initialCount
          else do
            io (owner.state.set next)
            writeEffects owner effects

/-- Answer an inbound detach through `Client.Link`, then drop the routing observation
for the handle it releases. -/
private def handleDetach (owner : Owner) (octets : Octets)
    (body : SpecAMQP.Spec.Codec.Value) : LeanIn.Task.EAsync Error Unit := do
  let state ← io owner.state.get
  match SpecAMQP.Client.Link.Link.step state.session state.link
      (SpecAMQP.Client.State.Event.octets octets) with
  | .error reason =>
      throw (protocolError reason.condition reason.reasonClass reason.message)
  | .ok (link, effects) => do
      let released := (fieldValue "detach" "handle" body).bind valueNat
      let routes :=
        match released with
        | some handle => state.peerRoutes.filter (fun route => route.handle != handle)
        | none => state.peerRoutes
      io (owner.state.set { state with link := link, peerRoutes := routes })
      writeEffects owner effects

/-- The route a transfer's handle names, or a protocol failure when no peer-attached
sender endpoint holds it. -/
private def routeOfHandle (state : State) (handle : Nat) :
    Except Error PeerRoute :=
  match state.peerRoutes.find? (fun route => route.handle == handle) with
  | some route =>
      if route.role == .sender then .ok route
      else
        .error (protocolError SpecAMQP.Client.Link.unattachedHandleCondition "illegalState"
          s!"handle {handle} names a link endpoint that is not the sender's, and a transfer is the sender's frame")
  | none =>
      .error (protocolError SpecAMQP.Client.Link.unattachedHandleCondition "illegalState"
        s!"handle {handle} is not bound to any link the peer attached")

/-- Read a boolean field, with the declared default applied when the wire leaves it
unset. A value of another type is refused. -/
private def booleanField (typeName fieldName : String) (body : SpecAMQP.Spec.Codec.Value) :
    Except Error Bool :=
  match fieldValue typeName fieldName body with
  | none => .ok false
  | some .null => .ok false
  | some (.boolean bit) => .ok bit
  | some _ =>
      .error (protocolError framingErrorCondition "malformed"
        s!"the {fieldName} field of the {typeName} is not a boolean")

/-- Accept one assembled inbound delivery through the settlement policy, which writes
the disposition that reports this receiver endpoint's acceptance. The disposition names
the issuing endpoint's role, `receiver`, per the wire reading the driver follows. -/
private def settleInbound (owner : Owner) (deliveryId : Nat) :
    LeanIn.Task.EAsync Error Unit := do
  let state ← io owner.state.get
  let delivery : SpecAMQP.Client.Settlement.Delivery :=
    { role := .receiver, deliveryNumber := deliveryId }
  match SpecAMQP.Client.Settlement.Settlement.step state.session state.settlement
      (SpecAMQP.Client.State.Event.request
        (SpecAMQP.Client.Settlement.Request.accept delivery)) with
  | .error reason =>
      throw (protocolError reason.condition reason.reasonClass reason.message)
  | .ok (settlement, effects) => do
      io (owner.state.set { state with settlement := settlement })
      writeEffects owner effects

/-- Post one decoded inbound message to the receive mailbox. A closed mailbox means the
client is closing, so the delivery is no longer observable. -/
private def deliverInbound (owner : Owner) (received : Received) :
    LeanIn.Task.EAsync Error Bool := do
  let mailboxResult ← LeanIn.Task.EAsync.ofAsync
    (LeanIn.Task.Sync.Channel.send owner.deliveries (.ok received))
  match mailboxResult with
  | .sent => pure true
  | .closed => pure false
  | .full =>
      throw (protocolError internalErrorCondition "unsupported"
        "a blocking receive-mailbox send reported a full channel")

/-- Finish the delivery currently under assembly: decode its payload with the message
codec, post it, and answer it when the sender left it unsettled. -/
private def finishAssembly (owner : Owner) : LeanIn.Task.EAsync Error Unit := do
  let state ← io owner.state.get
  match state.assembly with
  | none => pure ()
  | some assembly => do
      io (owner.state.set { state with assembly := none })
      match SpecAMQP.Client.decodeMessage assembly.payload with
      | .error reason =>
          throw (protocolError framingErrorCondition reason.reasonClass reason.message)
      | .ok message => do
          let posted ← deliverInbound owner
            { message := message, deliveryId := assembly.deliveryId }
          if !posted then pure ()
          else if assembly.settledBySender then pure ()
          else settleInbound owner assembly.deliveryId

/-- Consume one inbound transfer: route it by the peer's handle, continue or start its
delivery, and finish it when `more` is clear. An aborted transfer discards the delivery
it names. -/
private def handleTransfer (owner : Owner) (frame : SpecAMQP.Spec.Frame.Frame) :
    LeanIn.Task.EAsync Error Unit := do
  let body ←
    match frame.body with
    | some body => pure body
    | none =>
        throw (protocolError framingErrorCondition "malformed"
          "the transfer frame carries no performative body")
  let state ← io owner.state.get
  let handle ←
    match (fieldValue "transfer" "handle" body).bind valueNat with
    | some handle => pure handle
    | none =>
        throw (protocolError framingErrorCondition "malformed"
          "the transfer names no handle")
  match routeOfHandle state handle with
  | .ok _ => pure ()
  | .error failure => throw failure
  let more ←
    match booleanField "transfer" "more" body with
    | .ok bit => pure bit
    | .error failure => throw failure
  let aborted ←
    match booleanField "transfer" "aborted" body with
    | .ok bit => pure bit
    | .error failure => throw failure
  let settledBySender ←
    match booleanField "transfer" "settled" body with
    | .ok bit => pure bit
    | .error failure => throw failure
  let deliveryId? := (fieldValue "transfer" "delivery-id" body).bind valueNat
  let payload := frame.payload
  if state.receivedTransfers >= state.windows.incomingWindow then
    throw (protocolError illegalStateCondition "limit"
      s!"the peer has written {state.receivedTransfers} inbound transfers, and this client's incoming window is {state.windows.incomingWindow}")
  else pure ()
  let advanced : State :=
    { state with
      receivedTransfers := state.receivedTransfers + 1
      windows := SpecAMQP.Spec.Session.Windows.afterReceivingTransfer
        state.windows state.windows.nextIncomingId false }
  match state.assembly with
  | none =>
      match deliveryId? with
      | none =>
          throw (protocolError framingErrorCondition "malformed"
            "the first transfer of a delivery carries no delivery-id")
      | some deliveryId =>
          if aborted then
            io (owner.state.set advanced)
          else do
            if state.receivedDeliveries >= linkCreditGrant then
              throw (protocolError illegalStateCondition "limit"
                s!"the peer started delivery {deliveryId} after {state.receivedDeliveries} deliveries, and the link credit this client granted is {linkCreditGrant}")
            else pure ()
            let next : State :=
              { advanced with
                receivedDeliveries := state.receivedDeliveries + 1
                assembly := some { handle, deliveryId, settledBySender, payload } }
            io (owner.state.set next)
            if more then pure () else finishAssembly owner
  | some current =>
      if current.handle != handle then
        throw (protocolError framingErrorCondition "illegalState"
          s!"a transfer for handle {handle} arrived while the delivery under assembly belongs to handle {current.handle}")
      else do
        match deliveryId? with
        | some deliveryId =>
            if deliveryId != current.deliveryId then
              throw (protocolError framingErrorCondition "malformed"
                s!"a continuation transfer carries delivery-id {deliveryId}, and the delivery under assembly is {current.deliveryId}")
            else pure ()
        | none => pure ()
        if aborted then
          io (owner.state.set { advanced with assembly := none })
        else do
          let assembled : Assembly := { current with payload := current.payload ++ payload }
          io (owner.state.set { advanced with assembly := some assembled })
          if more then pure () else finishAssembly owner

/-- Consume one inbound disposition. A receiver-role disposition updates the ledger
records its inclusive delivery-number range names with the exact outcome state it
carries (an absent state preserves the previous outcome); only `settled=true` moves
those records from outstanding to settled. A disposition for any other role, an
out-of-range range, or a range matching no record leaves the ledger unchanged. -/
private def handleDisposition (owner : Owner) (body : SpecAMQP.Spec.Codec.Value) :
    LeanIn.Task.EAsync Error Unit := do
  let role ←
    match fieldValue "disposition" "role" body with
    | some (.boolean bit) =>
        match roleOfBit bit with
        | some role => pure role
        | none =>
            throw (protocolError framingErrorCondition "malformed"
              "the disposition's role is not one of the values the declared role type names")
    | _ =>
        throw (protocolError framingErrorCondition "malformed"
          "the disposition carries no role")
  let first ←
    match (fieldValue "disposition" "first" body).bind valueNat with
    | some first => pure first
    | none =>
        throw (protocolError framingErrorCondition "malformed"
          "the disposition carries no first delivery-number")
  let last ←
    match fieldValue "disposition" "last" body with
    | none => pure first
    | some .null => pure first
    | some value =>
        match valueNat value with
        | some last => pure last
        | none =>
            throw (protocolError framingErrorCondition "malformed"
              "the disposition's last delivery-number is not an integer")
  if first ≤ last then pure ()
  else
    throw (protocolError SpecAMQP.Client.Session.invalidFieldCondition "malformed"
      s!"the disposition's range runs from delivery {first} to {last}, which is not a range")
  let settled ←
    match booleanField "disposition" "settled" body with
    | .ok bit => pure bit
    | .error failure => throw failure
  if role != .receiver then
    pure ()
  else do
    -- The peer's receiving endpoint dispositions the deliveries the client sent. Its
    -- outcome state is retained exactly as decoded, including an explicit null, and an
    -- absent state preserves the record's previous outcome. Settlement and outcome are
    -- independent: only settled=true moves a record from outstanding to settled.
    let state ← io owner.state.get
    let newOutcome := fieldValue "disposition" "state" body
    let inRange := fun entry : Outstanding =>
      entry.role == .sender && first ≤ entry.deliveryId && entry.deliveryId ≤ last
    let updated := state.outstanding.map (fun entry =>
      if inRange entry then
        { entry with
          outcome := (match newOutcome with
            | some value => some value
            | none => entry.outcome) }
      else entry)
    let matched := updated.filter inRange
    if matched.isEmpty then
      pure ()
    else do
      let kept := updated.filter (fun entry => !inRange entry)
      let settledNow :=
        if settled then state.settled ++ matched.map (fun entry => entry.toEntry)
        else state.settled
      let outstandingNow := if settled then kept else updated
      io (owner.state.set
        { state with outstanding := outstandingNow, settled := settledNow })

/-- Consume one inbound flow. A valid session-only flow, or one naming a retained peer
link, updates the driver's session windows. Malformed handle shapes and numeric handles
that no retained peer attachment owns are refused before any window or credit mutation.
Only a flow naming the peer's receiver endpoint for the client's sender link also changes
sender credit: its `delivery-count` plus `link-credit` becomes the sender credit limit.
The receiver credit this client grants is separate local state and is never taken from a
peer flow. -/
private def handleFlow (owner : Owner) (body : SpecAMQP.Spec.Codec.Value) :
    LeanIn.Task.EAsync Error Unit := do
  let sessionField (name : String) : Except Error Nat :=
    match (fieldValue "flow" name body).bind valueNat with
    | some value => .ok value
    | none =>
        .error (protocolError SpecAMQP.Client.Session.invalidFieldCondition "malformed"
          s!"the flow does not carry a numeric {name}")
  let nextOutgoing ←
    match sessionField "next-outgoing-id" with
    | .ok value => pure value
    | .error failure => throw failure
  let incoming ←
    match sessionField "incoming-window" with
    | .ok value => pure value
    | .error failure => throw failure
  let outgoing ←
    match sessionField "outgoing-window" with
    | .ok value => pure value
    | .error failure => throw failure
  let nextIncoming ←
    match (fieldValue "flow" "next-incoming-id" body).bind valueNat with
    | some value => pure value
    | none =>
        throw (protocolError SpecAMQP.Client.Session.invalidFieldCondition "malformed"
          "the flow does not carry a numeric next-incoming-id, which is mandatory after the peer's begin has arrived")
  let current ← io owner.state.get
  -- Routing is validated before Windows or credit changes. A raw absent/null handle is
  -- session-only only when every link-specific field is unset; a present nonnumeric
  -- handle and a numeric handle with no retained peer attachment are refused; a mapped
  -- sender or receiver route is valid and updates Windows.
  let handleValue? := fieldValue "flow" "handle" body
  let handleSet := SpecAMQP.Spec.Connection.fieldSet "flow" "handle" body
  let linkFieldSet (name : String) : Bool :=
    SpecAMQP.Spec.Connection.fieldSet "flow" name body
  let linkFieldsSet :=
    linkFieldSet "delivery-count" || linkFieldSet "link-credit" ||
    linkFieldSet "available" || linkFieldSet "drain" || linkFieldSet "properties"
  let routePlan : Except Error (Option PeerRoute) :=
    if !handleSet then
      if linkFieldsSet then
        .error (protocolError SpecAMQP.Client.Session.invalidFieldCondition "malformed"
          "the flow has no handle but carries link-specific fields")
      else .ok none
    else
      match handleValue? with
      | some value =>
          match valueNat value with
          | none =>
              .error (protocolError SpecAMQP.Client.Session.invalidFieldCondition "malformed"
                "the flow's handle is not an integer")
          | some handle =>
              match current.peerRoutes.find? (fun route : PeerRoute =>
                  route.handle == handle) with
              | none =>
                  .error (protocolError SpecAMQP.Client.Link.unattachedHandleCondition
                    "illegalState"
                    s!"flow handle {handle} is not bound to any link the peer attached")
              | some route => .ok (some route)
      | none => .ok none
  let receiverRoute :=
    match routePlan with
    | .ok (some route) =>
        if route.role == SpecAMQP.Client.Link.Role.receiver then some route else none
    | _ => none
  let creditUpdate ←
    match routePlan with
    | .error failure => throw failure
    | .ok _ =>
        match receiverRoute with
        | none => pure none
        | some _ => do
            let peerCount ←
              match (fieldValue "flow" "delivery-count" body).bind valueNat with
              | some count => pure count
              | none =>
                  throw (protocolError SpecAMQP.Client.Session.invalidFieldCondition
                    "malformed"
                    "the flow for the peer receiver endpoint does not carry a numeric delivery-count")
            let credit? ←
              match fieldValue "flow" "link-credit" body with
              | none => pure none
              | some .null => pure none
              | some value =>
                  match valueNat value with
                  | some credit => pure (some credit)
                  | none =>
                      throw (protocolError SpecAMQP.Client.Session.invalidFieldCondition
                        "malformed"
                        "the flow's link-credit field is not an integer")
            pure (some (peerCount, credit?))
  let nextState :=
    { current with
      windows := SpecAMQP.Spec.Session.Windows.afterReceivingFlow
        current.windows nextOutgoing incoming outgoing (some nextIncoming) }
  match creditUpdate with
  | some (peerCount, some credit) =>
      io (owner.state.set { nextState with senderCreditLimit := peerCount + credit })
  | _ => io (owner.state.set nextState)

/-- Drop the ledger and the receive mailbox into their terminal state. Once the client
is closed, a late reader failure is not a new failure: the close already decided the
outcome. -/
private def markClosed (owner : Owner) (ok : Bool) : LeanIn.Task.EAsync Error Unit := do
  let state ← io owner.state.get
  io (owner.state.set { state with phase := .closed, closedOk := ok })
  io (LeanIn.Task.Sync.Channel.close owner.deliveries)

/-- Record a failure and close the receive mailbox, keeping the first failure observed.
The error itself is offered to a waiting receiver, but only when the mailbox has room;
a full mailbox is closed instead, so the first transport cause is also retained for a
later receive to report rather than a plain close.

`readerFailure` says where the failure came from. Only the reader's own failure is the
read-side loss the stored cause describes: it is retained when it is the first failure
and the client is not already cleanly closed. A command failure, and an inbound frame
the owner could not process, still close the client but never record the cause. A clean
peer close is finalized by `handlePeerClose` instead. -/
private def markFailure (owner : Owner) (failure : Error) (readerFailure : Bool) :
    LeanIn.Task.Async Unit := do
  let state ← LeanIn.Task.Async.ofIO owner.state.get
  match state.phase, state.closedOk with
  | .closed, true => pure ()
  | _, _ => do
      let kept ←
        match state.failure with
        | some existing => pure (some existing)
        | none => pure (some failure)
      LeanIn.Task.Async.ofIO (owner.state.set { state with phase := .closed, failure := kept })
      -- A protocol, authentication, or configuration failure, and a clean close, never
      -- records a cause, and neither does a failure that is not the reader's. The cell
      -- is written before the mailbox closes, so a receive that sees the closed mailbox
      -- also sees the cause.
      match failure with
      | .transport _ =>
          if readerFailure && state.failure.isNone then
            LeanIn.Task.Async.ofIO (owner.transportCause.set (some failure))
          else pure ()
      | _ => pure ()
      let reported := kept.getD failure
      let push ← LeanIn.Task.Async.push
      let _ ← LeanIn.Task.Async.ofIO
        (LeanIn.Task.Sync.Channel.trySend owner.deliveries (.error reported) push)
      LeanIn.Task.Async.ofIO (LeanIn.Task.Sync.Channel.close owner.deliveries)

/-- Answer a peer close: write the answering close when the table asks for one, close
the channel through the writer, and close the receive mailbox.

A parsed clean peer close is terminal and records no connection cause: a failure in
these local cleanup steps — the answering write, or the channel teardown — happens
after the peer has already closed the connection, so it is not reported to
`markFailure`, and a receive still reports a plain close. The first such failure is kept
in the owner's state, though, so a later `close` reports that typed failure instead of
accounting. -/
private def handlePeerClose (owner : Owner) : LeanIn.Task.EAsync Error Unit := do
  let state ← io owner.state.get
  match state.phase with
  | .closed => pure ()
  | _ => do
      let answered ←
        if state.connection.endpoint.state == .closeRcvd then
          attempt (stepConnectionRequest owner .close)
        else pure (none : Option Error)
      let teardown ← attempt (closeThroughWriter owner)
      markClosed owner true
      let first :=
        match answered with
        | some failure => some failure
        | none => teardown
      match first with
      | none => pure ()
      | some failure => do
          let current ← io owner.state.get
          match current.failure with
          | some _ => pure ()
          | none => io (owner.state.set { current with failure := some failure })

/-- Refuse an inbound session frame that does not arrive on the channel this session's
received begin mapped. This mirrors `Client.Link.checkIncomingChannel`: a frame for
another session is a wire-level refusal, never a record applied to this client. -/
private def checkIncomingChannel (state : State) (frame : SpecAMQP.Spec.Frame.Frame) :
    Except Error Unit :=
  match SpecAMQP.Client.Session.Session.incomingChannel state.session with
  | some mapped =>
      if frame.channel == mapped then .ok ()
      else
        .error (protocolError framingErrorCondition "illegalState"
          s!"an inbound frame carries channel {frame.channel}, and this session's incoming channel is {mapped}")
  | none =>
      .error (protocolError framingErrorCondition "illegalState"
        "an inbound session frame arrived when this session has no incoming channel mapped")

/-- Consume one complete inbound buffer. The connection layer judges the frame's
legality first; then the layer that owns the performative answers it. A frame received
after the connection entered DISCARDING or END is not dispatched. -/
private def processFrame (owner : Owner) (bytes : ByteArray) :
    LeanIn.Task.EAsync Error Unit := do
  let state ← io owner.state.get
  match state.phase with
  | .closed => pure ()
  | _ =>
      if looksLikeHeader bytes then
        stepConnectionOctets owner bytes.data
      else do
        stepConnectionOctets owner bytes.data
        let state ← io owner.state.get
        match state.connection.endpoint.state with
        | .discarding | .end => pure ()
        | _ =>
            match SpecAMQP.Spec.Frame.readFrame bytes.data with
            | .error reason =>
                throw (protocolError framingErrorCondition reason.reasonClass reason.message)
            | .ok (frame, consumed) =>
                if consumed != bytes.size then
                  throw (protocolError framingErrorCondition "malformed"
                    s!"the frame reader consumed {consumed} of the {bytes.size} octets, leaving {bytes.size - consumed} unconsumed")
                else
                  match frame.body with
                  | none => pure ()
                  | some body =>
                      match performativeOf body with
                      | some "begin" => do
                          stepSessionOctets owner bytes.data
                          applyPeerBegin owner body
                      | some "end" => stepSessionOctets owner bytes.data
                      | some "attach" => handleAttach owner bytes.data body
                      | some "detach" => handleDetach owner bytes.data body
                      | some "transfer" =>
                          match checkIncomingChannel state frame with
                          | .error failure => throw failure
                          | .ok () => handleTransfer owner frame
                      | some "disposition" =>
                          match checkIncomingChannel state frame with
                          | .error failure => throw failure
                          | .ok () => handleDisposition owner body
                      | some "flow" =>
                          match checkIncomingChannel state frame with
                          | .error failure => throw failure
                          | .ok () => handleFlow owner body
                      | some "close" => handlePeerClose owner
                      | _ => pure ()

/-! ## Commands -/

/-- Send one message: resolve the message's octets, allocate the delivery identity, ask
the transfer engine for its frame, write it, and record the delivery as outstanding.

The peer's credit gates the send. The engine does not track credit, so the driver keeps
the bounded credit state its flow parsing produced; a send with no credit writes nothing
and reports the refusal to the caller. An accepted send is recorded only after its frame
has been written. -/
private def sendMessage (owner : Owner) (message : Message) :
    LeanIn.Task.EAsync Error Nat := do
  let state ← io owner.state.get
  match state.failure with
  | some failure => throw failure
  | none => pure ()
  match state.phase with
  | .open => pure ()
  | _ => throw Error.closed
  let remaining :=
    if state.senderCreditLimit ≥ state.senderDeliveryCount then
      state.senderCreditLimit - state.senderDeliveryCount
    else 0
  if remaining == 0 then
    throw (protocolError illegalStateCondition "illegalState"
      "the peer has granted no remaining sender link credit, so no transfer may be written")
  else pure ()
  if state.windows.remoteIncomingWindow == 0 then
    throw (protocolError illegalStateCondition "limit"
      "the peer's incoming session window is exhausted, so no transfer may be written")
  else pure ()
  let encoded ←
    match SpecAMQP.Client.encodeMessage message with
    | .ok bytes => pure bytes
    | .error reason =>
        throw (protocolError SpecAMQP.Client.Session.invalidFieldCondition
          reason.reasonClass reason.message)
  let deliveryId := state.nextDelivery
  if deliveryId > 2 ^ 32 - 1 then
    throw (protocolError SpecAMQP.Client.Session.invalidFieldCondition "limit"
      s!"delivery-number {deliveryId} does not fit the uint field")
  else pure ()
  let tag : Octets :=
    #[UInt8.ofNat ((deliveryId / 2 ^ 24) % 256),
      UInt8.ofNat ((deliveryId / 2 ^ 16) % 256),
      UInt8.ofNat ((deliveryId / 2 ^ 8) % 256),
      UInt8.ofNat (deliveryId % 256)]
  let delivery : SpecAMQP.Client.Transfer.Delivery :=
    { deliveryId := some deliveryId, deliveryTag := some tag }
  let request :=
    SpecAMQP.Client.Transfer.Request.transfer state.sendLink .sender delivery false message
      [encoded.size]
  match SpecAMQP.Client.Transfer.Transfer.step state.session state.link state.transfer
      (SpecAMQP.Client.State.Event.request request) with
  | .error reason =>
      throw (protocolError reason.condition reason.reasonClass reason.message)
  | .ok (transfer, effects) => do
      io (owner.state.set
        { state with transfer := transfer, nextDelivery := deliveryId + 1 })
      writeEffects owner effects
      let current ← io owner.state.get
      let entry : Outstanding :=
        { deliveryId := deliveryId, deliveryTag := tag, role := .sender,
          linkName := state.sendLink, outcome := none }
      io (owner.state.set
        { current with
          senderDeliveryCount := state.senderDeliveryCount + 1
          windows := SpecAMQP.Spec.Session.Windows.afterSendingTransfer
            state.windows false
          outstanding := entry :: current.outstanding })
      pure deliveryId

/-- Stop accepting sends and report the ledger. A closed client reports the failure that
closed it; a client the peer closed cleanly reports the ledger unless a local teardown
failure was retained, which it reports instead. -/
private def drainClient (owner : Owner) : LeanIn.Task.EAsync Error Accounting := do
  let state ← io owner.state.get
  match state.phase with
  | .closed =>
      match state.failure with
      | some failure => throw failure
      | none => pure (accountingOf state)
  | .open => do
      io (owner.state.set { state with phase := .draining })
      pure (accountingOf state)
  | .connecting | .draining => pure (accountingOf state)

/-- The first failure in teardown order. -/
private def firstFailure : List (Option Error) → Option Error
  | [] => none
  | some failure :: _ => some failure
  | none :: rest => firstFailure rest

/-- Close the client: refuse new work, detach both links, end the session, close the
connection, and close the channel through the writer. Every step is attempted, so a
refusal in one layer does not leave the socket open; the first failure is reported. The
ledger is never altered by close: an outstanding delivery stays outstanding until a peer
disposition settles it. -/
private def closeClient (owner : Owner) : LeanIn.Task.EAsync Error Accounting := do
  let state ← io owner.state.get
  match state.phase with
  | .closed => do
      -- A client whose outcome is already decided still closes through the writer
      -- before reporting. Its cleanup failure is deliberately secondary: the stored
      -- failure — a fatal one, or a teardown failure a peer close retained — is what
      -- the caller must see.
      let _ ← attempt (closeThroughWriter owner)
      io (LeanIn.Task.Sync.Channel.close owner.deliveries)
      match state.failure with
      | some failure => throw failure
      | none => pure (accountingOf state)
  | _ => do
      io (owner.state.set { state with phase := .closed })
      let detachedSend ← attempt (stepLinkRequest owner (.detach state.sendLink))
      let detachedReceive ← attempt (stepLinkRequest owner (.detach state.receiveLink))
      let ended ← attempt (stepSessionRequest owner .end_)
      let closed ← attempt (stepConnectionRequest owner .close)
      let socketClosed ← attempt (closeThroughWriter owner)
      let failures := [detachedSend, detachedReceive, ended, closed, socketClosed]
      let first := firstFailure failures
      let current ← io owner.state.get
      io (owner.state.set
        { current with
          closedOk := first.isNone,
          failure := (match current.failure, first with
            | some failure, _ => some failure
            | none, some failure => some failure
            | none, none => none) })
      io (LeanIn.Task.Sync.Channel.close owner.deliveries)
      match first with
      | some failure => throw failure
      | none => pure (accountingOf current)

/-- Answer one command. The handler resolves the command's reply cell on success; the
owner's failure path resolves it on a refusal. -/
private def handleCommand (owner : Owner) : Command → LeanIn.Task.EAsync Error Unit
  | .send message reply => do
      let deliveryId ← sendMessage owner message
      resolveCell reply (.ok deliveryId)
  | .accounting reply => do
      let state ← io owner.state.get
      resolveCell reply (.ok (accountingOf state))
  | .drain reply => do
      let accounting ← drainClient owner
      resolveCell reply (.ok accounting)
  | .close reply => do
      let accounting ← closeClient owner
      resolveCell reply (.ok accounting)

/-- Resolve the reply cell a failed command left open. -/
private def resolveCommandFailure (command : Command) (failure : Error) :
    LeanIn.Task.EAsync Error Unit :=
  match command with
  | .send _ reply => resolveCell reply (.error failure)
  | .accounting reply => resolveCell reply (.error failure)
  | .drain reply => resolveCell reply (.error failure)
  | .close reply => resolveCell reply (.error failure)

/-- Whether a command failure means the connection is unusable. A refusal the client
produced about the request is the caller's; a transport failure is the connection's. An
authentication or configuration failure happens while connecting and never reaches the
owner loop, so it is not a command failure that closes a live connection. -/
private def fatalFailure : Error → Bool
  | .transport _ => true
  | .closed => false
  | .authentication _ _ => false
  | .config => false
  | .protocol _ _ _ => false

/-! ## The owner loop -/

/-- Answer every command still buffered behind the close with the terminal close error,
so no caller remains parked on a reply cell after the owner terminates. -/
private def failPendingCommands : List Event → LeanIn.Task.Async Unit
  | [] => pure ()
  | .command command :: rest => do
      let _ ← (resolveCommandFailure command Error.closed :
        LeanIn.Task.Async (Except Error Unit))
      failPendingCommands rest
  | _ :: rest => failPendingCommands rest

/-- The owner: one long-lived computation that consumes commands and inbound frames in
arrival order. Every state transition and every engine step happens in this loop, so the
state reference needs no lock. A command's failure answers that caller; an inbound or
transport failure closes the client. -/
private partial def ownerLoop (owner : Owner) : LeanIn.Task.Async Unit := do
  let received ← LeanIn.Task.Sync.Channel.recv owner.events
  match received with
  | .closed => pure ()
  | .empty => ownerLoop owner
  | .value event =>
      match event with
      | .command command => do
          let result : Except Error Unit ← handleCommand owner command
          match result with
          | .ok () => pure ()
          | .error failure => do
              if fatalFailure failure then
                markFailure owner failure false
              else pure ()
              let _ ← resolveCommandFailure command failure
              pure ()
          match command with
          | .close _ =>
              LeanIn.Task.Async.ofIO (LeanIn.Task.Sync.Channel.close owner.events)
              let pending ← LeanIn.Task.Sync.Channel.drain owner.events
              failPendingCommands pending
              pure ()
          | _ => ownerLoop owner
      | .inbound bytes => do
          let result : Except Error Unit ← processFrame owner bytes
          match result with
          | .ok () => pure ()
          | .error failure => markFailure owner failure false
          ownerLoop owner
      | .failed failure => do
          markFailure owner failure true
          ownerLoop owner

/-! ## The handshake -/

/-- Wait until the owner's state satisfies `done`, answering inbound frames on the way.
This is the connect computation's own read loop: the reader already owns the socket, so
the handshake consumes the frames it posts rather than reading the socket twice. -/
private partial def awaitState (owner : Owner) (done : State → Bool) :
    LeanIn.Task.EAsync Error Unit := do
  let state ← io owner.state.get
  if done state then
    pure ()
  else
    match state.phase with
    | .closed => throw Error.closed
    | _ => do
        let received ← LeanIn.Task.EAsync.ofAsync
          (LeanIn.Task.Sync.Channel.recv owner.events)
        match received with
        | .value (.inbound bytes) => do
            processFrame owner bytes
            awaitState owner done
        | .value (.failed failure) => throw failure
        | .value (.command _) => awaitState owner done
        | .closed => throw Error.closed
        | .empty => awaitState owner done

/-- Whether a stop handle has resolved. It is read without waiting, so a wait loop can
observe a caller cancellation before it parks again. -/
private def stopResolved (stop : LeanIn.Task.Task Unit) : LeanIn.Task.EAsync Error Bool := do
  let value? ← io (LeanIn.Task.Join.value? stop.cell)
  pure value?.isSome

/-- Wait for the peer's grant of sender-link credit, bounded by the connection's budget
and observing its stop.

This is the one handshake wait whose trigger is a peer policy decision rather than a
required protocol reply, so it must not be able to park forever: it runs under the
connection's own timeout (the library's 10-second phase bound when the caller gave none)
on the caller's clock when one was supplied, and a caller stop is reported as the
channel's cancelled outcome. A wait that ends without credit is the deadline outcome.
The rest of the handshake is bounded by the peer's protocol replies. -/
private def awaitSenderCredit (owner : Owner) (options : Options) :
    LeanIn.Task.EAsync Error Unit := do
  match options.stop with
  | some stop =>
      if ← stopResolved stop then throw (.transport (.net .cancelled)) else pure ()
  | none => pure ()
  let hooks ← io LeanIn.Runtime.Hooks.new
  let clock := options.clock.getD (LeanIn.Runtime.Clock.live hooks)
  let budget := options.timeout.getD (Std.Time.Millisecond.Offset.ofNat 10000)
  let waitComputation : LeanIn.Task.Async (Except Error Unit) :=
    awaitState owner (fun state => state.senderCreditLimit > state.senderDeliveryCount)
  let waited ← LeanIn.Task.EAsync.ofAsync (ε := Error)
    (LeanIn.Runtime.withTimeout clock budget waitComputation)
  match waited with
  | some (.ok ()) =>
      match options.stop with
      | some stop =>
          if ← stopResolved stop then throw (.transport (.net .cancelled)) else pure ()
      | none => pure ()
  | some (.error failure) => throw failure
  | none =>
      match options.stop with
      | some stop =>
          if ← stopResolved stop then throw (.transport (.net .cancelled))
          else throw (.transport (.net .deadline))
      | none => throw (.transport (.net .deadline))

/-- The handshake: protocol header, both opens, both begins, and both attaches. The
receiver's credit grant is emitted later, when the peer's sender attach for that link is
accepted. Connect/attach runs in the carrier-loop continuation, as the service model
requires; the long-lived owner is spawned only after the handshake. -/
private def handshake (owner : Owner) (options : Options) : LeanIn.Task.EAsync Error Unit := do
  stepConnectionRequest owner .sendHeader
  awaitState owner (fun state => state.connection.endpoint.state == .hdrExch)
  stepConnectionRequest owner (.open containerId)
  awaitState owner (fun state => state.connection.endpoint.state == .opened)
  stepSessionRequest owner (.begin 0 sessionWindow sessionWindow)
  awaitState owner (fun state => SpecAMQP.Client.Session.Session.status state.session == .mapped)
  stepLinkRequest owner (.attach sendLinkName .sender 0)
  stepLinkRequest owner (.attach receiveLinkName .receiver 0)
  -- The sender link may not write a transfer until the peer's flow grants credit, and
  -- the caller has no separate signal for that grant, so connect returns only once the
  -- grant the first send needs has arrived. This wait is bounded, unlike the protocol
  -- replies above.
  awaitSenderCredit owner options
  let state ← io owner.state.get
  io (owner.state.set { state with phase := .open })

/-- Open a connection and start its owner, reader, and writer. The channel's failure
carrier is the client's transport error; a failed handshake closes the writer so the
socket is not left open, and the handshake's own failure is the one reported. -/
private def connectOnce (host : String) (port : UInt16) (options : Options) :
    LeanIn.Task.EAsync Error Client := do
  let socket ← transportError (AmqpLeanIn.Channel.connect host port
    ({ caFile := options.caFile, timeout := options.timeout,
       stop := options.stop, clock := options.clock } :
      AmqpLeanIn.Channel.ConnectOptions))
  -- The security layer runs on the verified channel, before any AMQP octet and before
  -- the owner, reader, and writer exist. A failure here is the caller's: this
  -- computation opened the channel, so it closes it and reports the original typed
  -- failure rather than retrying or reconnecting.
  let socketOptions : AmqpLeanIn.Channel.OperationOptions :=
    { timeout := options.timeout, stop := options.stop }
  try
    authentication (AmqpLeanIn.Auth.authenticate socket socketOptions)
  catch failure => do
    let _ ← attempt (transportError (AmqpLeanIn.Channel.close socket))
    throw failure
  let events ← io (LeanIn.Task.Sync.Channel.new Event 64)
  let writes ← io (LeanIn.Task.Sync.Channel.new WriteOp 16)
  let deliveries ← io (LeanIn.Task.Sync.Channel.new (Except Error Received) 8)
  let transportCause ← io (IO.mkRef (none : Option Error))
  let session ←
    match SpecAMQP.Client.Session.Session.new sessionChannel with
    | .ok session => pure session
    | .error reason =>
        throw (protocolError reason.condition reason.reasonClass reason.message)
  let initial : State :=
    { connection := SpecAMQP.Client.Connection.Engine.initial
      session := session
      link := SpecAMQP.Client.Link.Link.new session
      transfer := SpecAMQP.Client.Transfer.Transfer.new session
      settlement := SpecAMQP.Client.Settlement.Settlement.new session
      phase := .connecting
      closedOk := false
      failure := none
      nextDelivery := 0
      peerRoutes := []
      outstanding := []
      settled := []
      assembly := none
      sendLink := sendLinkName
      receiveLink := receiveLinkName
      channelNumber := sessionChannel
      receivedDeliveries := 0
      receivedTransfers := 0
      senderCreditLimit := 0
      senderDeliveryCount := 0
      windows := SpecAMQP.Spec.Session.Windows.afterSendingBegin
        SpecAMQP.Spec.Session.Windows.start 0 sessionWindow sessionWindow }
  let state ← io (IO.mkRef initial)
  let owner : Owner := { socket, events, writes, deliveries, transportCause, state }
  let _ ← LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.spawn (writerLoop owner))
  let _ ← LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.spawn (readerLoop owner))
  try
    handshake owner options
  catch failure => do
    let _ ← attempt (closeThroughWriter owner)
    throw failure
  let ownerTask ← LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.spawn (ownerLoop owner))
  pure (fun _ => ({ events, deliveries, transportCause, ownerTask } : ClientImpl))

/-! ## The public client -/

/-- Connect to `host` on `port`, verify the peer's certificate, and complete the AMQP
handshake. The returned handle is opaque: it carries the two mailboxes a caller uses,
and every state transition happens on the owner.

Connect and attach run in the calling computation on the carrier loop, and the owner,
reader, and writer it starts are spawned from that computation. Callers drive the loop
with `Runtime.runOn` against the same loop and executor. -/
def connect (host : String) (port : UInt16) (options : Options := {}) :
    LeanIn.Task.EAsync Error Client :=
  connectOnce host port options

/-- Submit one command and wait for the owner's answer. Every public operation that
mutates the connection goes through this hand-off; the caller never touches the state
reference or the socket. -/
private def submit {α : Type} (client : Client)
    (make : LeanIn.Task.Join (Except Error α) → Command) :
    LeanIn.Task.EAsync Error α := do
  let impl := client ClientKey.key
  let reply ← io (LeanIn.Task.Join.new (α := Except Error α))
  let mailboxResult ← LeanIn.Task.EAsync.ofAsync
    (LeanIn.Task.Sync.Channel.send impl.events (.command (make reply)))
  match mailboxResult with
  | .sent => awaitCell reply
  | .closed => throw Error.closed
  | .full =>
      throw (protocolError internalErrorCondition "unsupported"
        "a blocking command-mailbox send reported a full channel")

/-- Wait for a command reply while preserving its error value. Public close needs the
answer before it decides whether to rethrow after the owner has terminated. -/
private def awaitReply {α : Type} (cell : LeanIn.Task.Join (Except Error α)) :
    LeanIn.Task.EAsync Error (Except Error α) :=
  LeanIn.Task.EAsync.ofAsync
    ⟨fun k ctx => LeanIn.Task.Join.onReady cell ctx (fun result ctx' => k result ctx')⟩

/-- Send one message on the client's sender link and return the delivery-number the
transfer carries. The message is AMQP 1.0 format 0; the transfer is unsettled, so the
peer's settled disposition is what removes it from the accounting.

The send is refused, writing nothing, when the client is draining or closed, when the
connection has failed, or when the peer has granted no remaining link credit. -/
def send (client : Client) (message : Message) : LeanIn.Task.EAsync Error Nat :=
  submit client (fun reply => .send message reply)

/-- Wait for one message the peer delivered on the client's receiver link. The owner
posts an unsettled inbound delivery to the receive mailbox and then answers it with a
settled disposition, so the exchange the caller sees is complete. A receive that finds
the mailbox drained and closed reports the retained transport cause when the connection
failed with one, and a plain close otherwise. -/
def receive (client : Client) : LeanIn.Task.EAsync Error Received := do
  let impl := client ClientKey.key
  let received ← LeanIn.Task.EAsync.ofAsync
    (LeanIn.Task.Sync.Channel.recv impl.deliveries)
  match received with
  | .value (.ok message) => pure message
  | .value (.error failure) => throw failure
  | .closed =>
      let cause ← io impl.transportCause.get
      match cause with
      | some failure => throw failure
      | none => throw Error.closed
  | .empty =>
      throw (protocolError internalErrorCondition "unsupported"
        "a blocking receive reported an empty open mailbox")

/-- Report the unsettled-delivery ledger without stopping the client: the delivery
numbers a settled peer disposition confirmed, and those still outstanding. -/
def accounting (client : Client) : LeanIn.Task.EAsync Error Accounting :=
  submit client (fun reply => .accounting reply)

/-- Stop accepting sends and report the ledger. The barrier is the owner's command
order: dispositions the owner has already answered are accounted, and every accepted
send is either peer-settled or explicitly outstanding. -/
def drain (client : Client) : LeanIn.Task.EAsync Error Accounting :=
  submit client (fun reply => .drain reply)

/-- Detach the links, end the session, close the connection, close the channel, and
report the ledger. Close adds no settlement of its own.

The command mailbox stays open after a fatal failure so this call can still be made. The
owner closes the channel through the writer, closes both mailboxes, answers any commands
still buffered behind the close with `Error.closed`, and terminates; this caller awaits
that termination and then reports the answer, preserving an original stored failure
rather than substituting a cleanup failure. -/
def close (client : Client) : LeanIn.Task.EAsync Error Accounting := do
  let impl := client ClientKey.key
  let reply ← io (LeanIn.Task.Join.new (α := Except Error Accounting))
  let mailboxResult ← LeanIn.Task.EAsync.ofAsync
    (LeanIn.Task.Sync.Channel.send impl.events (.command (.close reply)))
  match mailboxResult with
  | .sent =>
      let receipt ← awaitReply reply
      let _ ← LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.await impl.ownerTask)
      match receipt with
      | .ok accounting => pure accounting
      | .error failure => throw failure
  | .closed =>
      let _ ← LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.await impl.ownerTask)
      throw Error.closed
  | .full =>
      throw (protocolError internalErrorCondition "unsupported"
        "a blocking close-command send reported a full channel")

end AmqpLeanIn.Client
