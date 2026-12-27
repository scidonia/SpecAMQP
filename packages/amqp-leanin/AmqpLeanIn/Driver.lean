import LeanIn
import LeanIn.Runtime.Net
import LeanIn.Runtime.Clock
import LeanIn.Async
import Tls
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
import Spec.Codec
import Spec.Connection
import Spec.Frame
import Spec.Session

/-!
# The LeanIn client driver

This module holds the owner-lane connection machine behind the public
`AmqpLeanIn.Client` handle: one `Runtime.connectPinned` episode on the owner
lane, one in-flight native TLS read arm over `AmqpLeanIn.Channel`, one
serialized writer batch, the pure `Client.Connection`, `Client.Session`,
`Client.Link`, `Client.Transfer`, `Client.Disposition` and `Client.Settlement`
engines, and an owner-lane close and drain state machine.

All state lives on the owner lane. Public callers reach it only through the
mutex-guarded command queue and wake cell of `Control`; the mutex guards only
the pending commands, the wake waiter and the read-result slot, never the
connection state. The shared vocabulary types are declared here in namespace
`AmqpLeanIn.Client` so `AmqpLeanIn.Client` re-exposes them without a cycle.

The protocol shape is fixed: one session on channel 0 with windows (0, 64, 64),
sender link `"send"`, receiver link `"receive"`, container id
`"amqp-leanin-client"`, and AMQP 1.0 message format 0. With the default
`Options.senderOnly := false` both links attach, the receiver link-credit grant is
8 when `Options.receiverCreditWindow` is `none`, and a configured window grants its
value initially and replenishes at settlement; `Options.closeNotify` opt-in starts
a clean TLS `close_notify` after the AMQP Close on close. With
`Options.senderOnly := true` the connection attaches only the sender link, emits no
receiver Flow credit grant, replenishment or drain, refuses a peer sender attach
for the receiver link, detaches only the sender link on close, and resolves
`drainReceiver` as an idempotent no-op; `receive` and `receiveDeferred` keep their
pending-wait machinery and resolve with the existing connection failure or close.
-/

namespace AmqpLeanIn.Client

open SpecAMQP.Harness (Octets)
open SpecAMQP.Spec.Codec (Value)
open SpecAMQP.Spec.Connection (choiceValue? fieldValue fieldSet valueNat framingError)
open SpecAMQP.Client.State (Event Effect)

-- `Pinned` has no public `Inhabited` instance; the recursive owner-lane loops below are
-- `partial` and only return through their pinned error channel.
private instance : Inhabited (LeanIn.Runtime.Pinned α) :=
  ⟨LeanIn.Runtime.Pinned.fail default⟩

/-! ## Public vocabulary -/

/-- The client's freeform message model: the root package's AMQP 1.0 format-0 message. -/
abbrev Message := SpecAMQP.Client.Message

/-- How a connected client treats inbound deliveries. -/
inductive ReceiveMode where
  /-- The owner accepts each incoming delivery before a caller observes it. -/
  | autoSettle
  /-- The owner posts the delivery unsettled for a caller's own decision. -/
  | deferred
deriving Repr, BEq, DecidableEq

/-- The disposition a delivery-scoped settlement writes. -/
inductive SettlementDecision where
  /-- Report the delivery accepted. -/
  | accept
  /-- Report the delivery released. -/
  | release
  /-- Report the delivery rejected. -/
  | reject
  /-- Report the delivery rejected with an AMQP error condition symbol and description
  string, carried verbatim on the wire. -/
  | rejectWithError (condition : String) (description : String)
deriving Repr, BEq, DecidableEq

/-- What an unsettled transfer's eventual outcome is, classified from the peer's wire
events for a caller of `sendOutcome`. -/
inductive SendOutcome where
  /-- The peer sent an accepted disposition for the transfer. -/
  | sent
  /-- The peer rejected the transfer, or the sender link detached carrying an error
  composite. The condition and description are the fields the wire carried, each
  absent when the wire omitted it. -/
  | failed (condition : Option String) (description : Option String)
  /-- The transfer was written but no disposition resolved it before a link detach
  without an error, connection or link loss, peer or local close, or a settled
  transfer with no expected disposition. -/
  | unknown
deriving Repr, BEq, DecidableEq

/-- What a client operation reports instead of a diagnostic string. -/
inductive Error where
  | transport (error : AmqpLeanIn.Error)
  | closed
  | authentication (mechanism outcome : String)
  | config
  | protocol (condition : String) (reasonClass : String) (message : String)
deriving Repr, BEq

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

/-- A SASL handler run on the owner lane after verified TLS and before any AMQP octet. -/
abbrev SaslHandler := AmqpLeanIn.Channel → LeanIn.Runtime.Pinned (Except Error Unit)

/-- Options for one connection episode. -/
structure Options where
  /-- The clock the connecting read controls use. -/
  clock : LeanIn.Runtime.Clock
  /-- CA bundle added to the platform's default trust roots. -/
  caFile : Option String := none
  /-- A connection budget for dial and the AMQP handshake. -/
  timeout : Option Std.Time.Millisecond.Offset := none
  /-- A stop that cancels the connection attempt. -/
  stop : Option (LeanIn.Task.Task Unit) := none
  /-- How inbound deliveries are treated. -/
  receiveMode : ReceiveMode := .autoSettle
  /-- The epoch identity carried on every delivery and accounting entry. -/
  epoch : Nat := 1
  /-- An optional SASL handler negotiated inline before the AMQP open. -/
  sasl : Option SaslHandler := none
  /-- Writer batch threshold in octets; 0 flushes every append. -/
  writeBatchBytes : Nat := 16384
  /-- The receiver link-credit window: `none` grants the fixed default of 8 once at the
  peer sender attach and never replenishes; `some w` grants `w` initially, bounds
  unsettled inbound deliveries at `w` (refusing a window of 0 at connect), and emits one
  replenishing Flow at each settlement unless the receiver is draining. -/
  receiverCreditWindow : Option Nat := none
  /-- Whether `close` starts a clean TLS `close_notify` after flushing the AMQP Close;
  `false` keeps the AMQP Close byte path without a TLS shutdown. -/
  closeNotify : Bool := false
  /-- The AMQP `open` hostname field, distinct from the network `host` argument;
  `none` leaves the field unset. -/
  openHostname : Option String := none
  /-- The sender link's optional `source` terminus address; `none` leaves the field null. -/
  senderSource : Option String := none
  /-- The sender link's optional `target` terminus address; `none` leaves the field null. -/
  senderTarget : Option String := none
  /-- The receiver link's optional `source` terminus address; `none` leaves the field null. -/
  receiverSource : Option String := none
  /-- The receiver link's optional `target` terminus address; `none` leaves the field null. -/
  receiverTarget : Option String := none
  /-- Attach only the sender link `"send"`, emit no receiver credit Flow, refuse a
  peer sender attach for the receiver link, and detach only the sender link on close;
  `false` attaches both links, grants receiver credit and detaches both as before. -/
  senderOnly : Bool := false

/-- A message the peer delivered on the client's receiver link. -/
structure Received where
  message : Message
  deliveryId : Nat
  deliveryTag : Octets
  epoch : Nat
deriving Repr

/-- The key a deferred delivery's representation is held behind. -/
private inductive DeliveryKey where
  | key

/-- What a deferred delivery retains. -/
private structure DeliveryImpl where
  message : Message
  deliveryId : Nat
  deliveryTag : Octets
  epoch : Nat
  settledBySender : Bool
  origin : IO.Ref Unit

/-- One inbound delivery a deferred-mode client posted without settling it. -/
def Delivery : Type := DeliveryKey → DeliveryImpl

/-- The message a deferred delivery carried. -/
def Delivery.message (delivery : Delivery) : Message :=
  (delivery DeliveryKey.key).message

/-- The delivery-number the transfer carried. -/
def Delivery.deliveryId (delivery : Delivery) : Nat :=
  (delivery DeliveryKey.key).deliveryId

/-- The exact delivery-tag the transfer carried. -/
def Delivery.deliveryTag (delivery : Delivery) : Octets :=
  (delivery DeliveryKey.key).deliveryTag

/-- The connection epoch identity the delivery belongs to. -/
def Delivery.epoch (delivery : Delivery) : Nat :=
  (delivery DeliveryKey.key).epoch

instance : Repr Delivery where
  reprPrec delivery _ :=
    s!"AmqpLeanIn.Client.Delivery (deliveryId {delivery.deliveryId}, epoch {delivery.epoch})"

/-- One accepted delivery as the ledger reports it. -/
structure AccountingEntry where
  epoch : Nat
  deliveryId : Nat
  deliveryTag : Octets
  outcome : Option Value
deriving Repr

/-- The client's delivery accounting at one moment. -/
structure Accounting where
  settled : List AccountingEntry
  outstanding : List AccountingEntry
  receivedUnsettled : List AccountingEntry
deriving Repr

/-- Ordered read-only counters for the single-read and flush-point observations. -/
structure Observations where
  epoch : Nat
  inFlightReads : Nat
  maxInFlightReads : Nat
  readStarts : Nat
  readCompletions : Nat
  turnFlushes : Nat
  preParkFlushes : Nat
  thresholdFlushes : Nat
  octetsWritten : Nat
deriving Repr, BEq, DecidableEq

/-! ## Commands and shared control -/

/-- What a public caller asks the owner lane to do. -/
private inductive Command where
  | send (message : Message) (reply : LeanIn.Task.Join (Except Error Nat))
  | sendOutcome (message : Message) (reply : LeanIn.Task.Join (Except Error SendOutcome))
  | receive (reply : LeanIn.Task.Join (Except Error Received))
  | receiveDeferred (reply : LeanIn.Task.Join (Except Error Delivery))
  | settle (deliveryId : Nat) (deliveryTag : Octets) (epoch : Nat)
      (decision : SettlementDecision) (reply : LeanIn.Task.Join (Except Error Unit))
  | drainReceiver (reply : LeanIn.Task.Join (Except Error Unit))
  | accounting (reply : LeanIn.Task.Join (Except Error Accounting))
  | drain (reply : LeanIn.Task.Join (Except Error Accounting))
  | close (reply : LeanIn.Task.Join (Except Error Accounting))
  | observations (reply : LeanIn.Task.Join (Except Error Observations))

private abbrev ReadSlot := Except AmqpLeanIn.Error AmqpLeanIn.ReadOutcome

private structure ControlState where
  queue : List Command := []
  waiter : Option (LeanIn.Task.Join Unit) := none
  readSlot : Option ReadSlot := none
  terminal : Option (Except Error Accounting) := none
  pendingOutcomes : List (Nat × LeanIn.Task.Join (Except Error SendOutcome)) := []

private inductive ControlKey where
  | key

private structure ControlImpl where
  mutex : Std.Mutex ControlState
  push : LeanIn.Task.Item → BaseIO Unit
  ready : LeanIn.Task.Join (Except Error Unit)
  origin : IO.Ref Unit
  epoch : Nat
  mode : ReceiveMode

/-- The shared owner-lane control of one connection episode. -/
def Control : Type := ControlKey → ControlImpl

private def controlOf (control : Control) : ControlImpl := control ControlKey.key

private def resolveJoinIO {α : Type} (push : LeanIn.Task.Item → BaseIO Unit)
    (join : LeanIn.Task.Join α) (value : α) : IO Unit := do
  let _ ← LeanIn.Task.Join.resolveFirst? join push value
  pure ()

private def resolveCommandFailureIO (push : LeanIn.Task.Item → BaseIO Unit) :
    Command → Error → IO Unit
  | .send _ reply, e => resolveJoinIO push reply (.error e)
  | .sendOutcome _ reply, e => resolveJoinIO push reply (.error e)
  | .receive reply, e => resolveJoinIO push reply (.error e)
  | .receiveDeferred reply, e => resolveJoinIO push reply (.error e)
  | .settle _ _ _ _ reply, e => resolveJoinIO push reply (.error e)
  | .drainReceiver reply, e => resolveJoinIO push reply (.error e)
  | .accounting reply, e => resolveJoinIO push reply (.error e)
  | .drain reply, e => resolveJoinIO push reply (.error e)
  | .close reply, e => resolveJoinIO push reply (.error e)
  | .observations reply, e => resolveJoinIO push reply (.error e)

private def resolveCommandTerminalIO (push : LeanIn.Task.Item → BaseIO Unit) :
    Command → Except Error Accounting → IO Unit
  | .close reply, outcome => resolveJoinIO push reply outcome
  | cmd, _ => resolveCommandFailureIO push cmd Error.closed

private def newControlImpl {cap : Nat} (e : LeanIn.Runtime.Executor cap) (opts : Options) :
    IO ControlImpl := do
  let mutex ← Std.Mutex.new ({} : ControlState)
  let ready ← LeanIn.Task.Join.new (α := Except Error Unit)
  let origin ← IO.mkRef ()
  pure { mutex := mutex, push := LeanIn.Runtime.sharedPush e, ready := ready,
         origin := origin, epoch := opts.epoch, mode := opts.receiveMode }

private def Control.enqueueImpl (control : Control) (cmd : Command) :
    IO (Option (Except Error Accounting)) := do
  let impl := controlOf control
  let (waiter?, terminal?) ← impl.mutex.atomically do
    let s ← get
    match s.terminal with
    | some res =>
        pure ((none : Option (LeanIn.Task.Join Unit)),
              (some res : Option (Except Error Accounting)))
    | none =>
        let w := s.waiter
        set { s with queue := s.queue ++ [cmd], waiter := none }
        pure (w, none)
  match terminal? with
  | some res => pure (some res)
  | none =>
      match waiter? with
      | some j => do
          let _ ← LeanIn.Task.Join.resolveFirst? j impl.push ()
          pure none
      | none => pure none

private def Control.takeWorkImpl (control : Control) :
    IO (List Command × Option ReadSlot) := do
  let impl := controlOf control
  impl.mutex.atomically do
    let s ← get
    let q := s.queue
    let rs := s.readSlot
    set { s with queue := [], readSlot := none }
    pure (q, rs)

private inductive ParkResult where
  | waited (join : LeanIn.Task.Join Unit)
  | work (cmds : List Command) (slot : Option ReadSlot)

private def Control.prepareParkImpl (control : Control) : IO ParkResult := do
  let impl := controlOf control
  let join ← LeanIn.Task.Join.new (α := Unit)
  let result ← impl.mutex.atomically do
    let s ← get
    if s.queue.isEmpty && s.readSlot.isNone then
      set { s with waiter := some join }
      pure ((some join : Option (LeanIn.Task.Join Unit)), ([] : List Command),
        (none : Option ReadSlot))
    else
      let q := s.queue
      let rs := s.readSlot
      set { s with queue := [], readSlot := none, waiter := none }
      pure ((none : Option (LeanIn.Task.Join Unit)), q, rs)
  match result with
  | (some j, _, _) => pure (.waited j)
  | (none, q, rs) => pure (.work q rs)

private def Control.storeReadSlotImpl (control : Control) (res : ReadSlot) : IO Unit := do
  let impl := controlOf control
  let waiter? ← impl.mutex.atomically do
    let s ← get
    let w := s.waiter
    set { s with readSlot := some res, waiter := none }
    pure w
  match waiter? with
  | some j => resolveJoinIO impl.push j ()
  | none => pure ()

private def Control.resolveReadyImpl (control : Control) (res : Except Error Unit) : IO Unit := do
  let impl := controlOf control
  resolveJoinIO impl.push impl.ready res

private def Control.registerOutcomeImpl (control : Control) (deliveryId : Nat)
    (join : LeanIn.Task.Join (Except Error SendOutcome)) : IO Bool := do
  let impl := controlOf control
  let (registered, terminal) ← impl.mutex.atomically do
    let s ← get
    match s.terminal with
    | some _ => pure (false, true)
    | none =>
        set { s with pendingOutcomes := s.pendingOutcomes ++ [(deliveryId, join)] }
        pure (true, false)
  if !registered && terminal then
    resolveJoinIO impl.push join (.ok SendOutcome.unknown)
  pure registered

private def Control.resolveOutcomeImpl (control : Control) (deliveryId : Nat)
    (outcome : SendOutcome) : IO Unit := do
  let impl := controlOf control
  let join? ← impl.mutex.atomically do
    let s ← get
    match s.pendingOutcomes.find? (fun entry => entry.1 == deliveryId) with
    | some entry =>
        set { s with
          pendingOutcomes := s.pendingOutcomes.filter (fun item => item.1 != deliveryId) }
        pure (some entry.2)
    | none => pure none
  match join? with
  | some join => resolveJoinIO impl.push join (.ok outcome)
  | none => pure ()

private def Control.setTerminalImpl (control : Control) (outcome : Except Error Accounting) :
    IO Unit := do
  let impl := controlOf control
  let (cmds, pendingOutcomes, waiter?) ← impl.mutex.atomically do
    let s ← get
    let w := s.waiter
    let pending := s.pendingOutcomes
    set { s with terminal := some outcome, queue := [], waiter := none, pendingOutcomes := [] }
    pure (s.queue, pending, w)
  for cmd in cmds do
    resolveCommandTerminalIO impl.push cmd outcome
  for (_, join) in pendingOutcomes do
    resolveJoinIO impl.push join (.ok SendOutcome.unknown)
  match waiter? with
  | some j => resolveJoinIO impl.push j ()
  | none => pure ()

private def Control.hasTerminalImpl (control : Control) : IO Bool := do
  let impl := controlOf control
  impl.mutex.atomically do
    return (← get).terminal.isSome

private def Control.terminalResultImpl (control : Control) :
    IO (Option (Except Error Accounting)) := do
  let impl := controlOf control
  impl.mutex.atomically do
    return (← get).terminal

/-! ## Owner-lane state -/

private inductive Phase where
  | connecting
  | open
  | draining
  | closing
  | closed
deriving BEq

private inductive HandshakeStage where
  | awaitHeader
  | needOpen
  | awaitOpened
  | awaitMapped
  | awaitReady
deriving BEq

private structure PeerRoute where
  handle : Nat
  name : String
  role : SpecAMQP.Client.Link.Role
  initialDeliveryCount : Option Nat

private structure Outstanding where
  epoch : Nat
  deliveryId : Nat
  deliveryTag : Octets
  role : SpecAMQP.Client.Link.Role
  linkName : String
  outcome : Option Value

private structure ReceivedUnsettled where
  epoch : Nat
  deliveryId : Nat
  deliveryTag : Octets

private structure Assembly where
  handle : Nat
  deliveryId : Nat
  deliveryTag : Octets
  settledBySender : Bool
  payload : Octets

private structure State where
  connection : SpecAMQP.Client.Connection.Engine
  session : SpecAMQP.Client.Session.Session
  link : SpecAMQP.Client.Link.Link
  transfer : SpecAMQP.Client.Transfer.Transfer
  settlement : SpecAMQP.Client.Settlement.Settlement
  phase : Phase
  handshake : HandshakeStage
  failure : Option Error
  epoch : Nat
  receiveMode : ReceiveMode
  senderOnly : Bool
  origin : IO.Ref Unit
  nextDelivery : Nat
  peerRoutes : List PeerRoute
  outstanding : List Outstanding
  settled : List AccountingEntry
  receivedUnsettled : List ReceivedUnsettled
  assembly : Option Assembly
  receivedQueue : List Received
  deferredQueue : List Delivery
  pendingReceive : List (LeanIn.Task.Join (Except Error Received))
  pendingDeferred : List (LeanIn.Task.Join (Except Error Delivery))
  pendingSendOutcomes : List Nat
  outcomeResolutions : List (Nat × SendOutcome)
  demuxBuf : ByteArray
  demuxExpectHeader : Bool
  writeBuf : ByteArray
  octetsWritten : Nat
  receivedDeliveries : Nat
  receiverSettled : Nat
  receivedTransfers : Nat
  senderCreditLimit : Nat
  senderDeliveryCount : Nat
  windows : SpecAMQP.Spec.Session.Windows
  receiverCreditWindow : Option Nat
  receiverInitialCount : Option Nat
  receiverDraining : Bool
  inFlightReads : Nat
  maxInFlightReads : Nat
  readStarts : Nat
  readCompletions : Nat
  turnFlushes : Nat
  preParkFlushes : Nat
  thresholdFlushes : Nat
  closeOutcome : Option (Except Error Accounting)
  shutdown : Bool

private structure Owner where
  ch : AmqpLeanIn.Channel
  state : IO.Ref State
  control : Control
  opts : Options

/-! ## Pure adapter helpers -/

private def protocolError (condition reasonClass message : String) : Error :=
  .protocol condition reasonClass message

private def internalErrorCondition : String :=
  (choiceValue? "amqp-error" "internal-error").getD "amqp:internal-error"

private def framingErrorCondition : String :=
  SpecAMQP.Spec.Connection.framingError

private def illegalStateCondition : String :=
  SpecAMQP.Client.Session.illegalStateCondition

private def invalidFieldCondition : String :=
  SpecAMQP.Client.Session.invalidFieldCondition

private def fatalFailure : Error → Bool
  | .transport _ => true
  | .closed => false
  | .authentication _ _ => false
  | .config => false
  | .protocol _ _ _ => false

private def insertEntry (entry : AccountingEntry) :
    List AccountingEntry → List AccountingEntry
  | [] => [entry]
  | head :: tail =>
      if entry.deliveryId <= head.deliveryId then entry :: head :: tail
      else head :: insertEntry entry tail

private def sortEntries : List AccountingEntry → List AccountingEntry
  | [] => []
  | head :: tail => insertEntry head (sortEntries tail)

private def Outstanding.toEntry (entry : Outstanding) : AccountingEntry :=
  { epoch := entry.epoch, deliveryId := entry.deliveryId,
    deliveryTag := entry.deliveryTag, outcome := entry.outcome }

private def resolveSendOutcome (st : State) (deliveryId : Nat)
    (outcome : SendOutcome) : State :=
  if st.pendingSendOutcomes.contains deliveryId then
    { st with
        pendingSendOutcomes :=
          st.pendingSendOutcomes.filter (fun id => id != deliveryId)
        outcomeResolutions := st.outcomeResolutions ++ [(deliveryId, outcome)] }
  else st

private def resolveAllSendOutcomes (st : State) (outcomeFor : Nat → SendOutcome) : State :=
  if st.pendingSendOutcomes.isEmpty then st
  else
    { st with
        pendingSendOutcomes := []
        outcomeResolutions := st.outcomeResolutions ++
          st.pendingSendOutcomes.map (fun id => (id, outcomeFor id)) }

private def ReceivedUnsettled.toEntry (entry : ReceivedUnsettled) : AccountingEntry :=
  { epoch := entry.epoch, deliveryId := entry.deliveryId,
    deliveryTag := entry.deliveryTag, outcome := none }

private def accountingOf (st : State) : Accounting :=
  { settled := sortEntries st.settled,
    outstanding := sortEntries (st.outstanding.map (fun entry => entry.toEntry)),
    receivedUnsettled := sortEntries (st.receivedUnsettled.map (fun entry => entry.toEntry)) }

private def observationsOf (st : State) : Observations :=
  { epoch := st.epoch
    inFlightReads := st.inFlightReads
    maxInFlightReads := st.maxInFlightReads
    readStarts := st.readStarts
    readCompletions := st.readCompletions
    turnFlushes := st.turnFlushes
    preParkFlushes := st.preParkFlushes
    thresholdFlushes := st.thresholdFlushes
    octetsWritten := st.octetsWritten }

private def appendOctets (st : State) (octets : Octets) : State :=
  { st with writeBuf := st.writeBuf ++ ByteArray.mk octets }

private def applyEffects {ν : Type} (st : State) (effects : List (Effect ν)) :
    Except Error State :=
  match effects with
  | [] => .ok st
  | .octets data :: rest => applyEffects (appendOctets st data) rest
  | .notification _ :: rest => applyEffects st rest
  | .closeChannel :: _ =>
      .error (protocolError internalErrorCondition "unsupported"
        "an engine asked for the channel to close, and the driver closes the channel only when the caller does")

private def stepConnectionRequest (st : State)
    (request : SpecAMQP.Client.Connection.Request) : Except Error State :=
  match SpecAMQP.Client.Connection.step st.connection (.request request) with
  | .error reason => .error (protocolError reason.condition reason.reasonClass reason.detail)
  | .ok (connection, effects) => applyEffects { st with connection := connection } effects

private def stepConnectionOctets (st : State) (octets : Octets) : Except Error State :=
  match SpecAMQP.Client.Connection.step st.connection (.octets octets) with
  | .error reason => .error (protocolError reason.condition reason.reasonClass reason.detail)
  | .ok (connection, effects) => applyEffects { st with connection := connection } effects

private def stepSessionRequest (st : State)
    (request : SpecAMQP.Client.Session.Request) : Except Error State :=
  match SpecAMQP.Client.Session.Session.step st.session (.request request) with
  | .error reason => .error (protocolError reason.condition reason.reasonClass reason.message)
  | .ok (session, effects) => applyEffects { st with session := session } effects

private def stepSessionOctets (st : State) (octets : Octets) : Except Error State :=
  match SpecAMQP.Client.Session.Session.step st.session (.octets octets) with
  | .error reason => .error (protocolError reason.condition reason.reasonClass reason.message)
  | .ok (session, effects) => applyEffects { st with session := session } effects

private def stepLinkRequest (st : State)
    (request : SpecAMQP.Client.Link.Request) : Except Error State :=
  match SpecAMQP.Client.Link.Link.step st.session st.link (.request request) with
  | .error reason => .error (protocolError reason.condition reason.reasonClass reason.message)
  | .ok (link, effects) => applyEffects { st with link := link } effects

private def roleOfBit (bit : Bool) : Option SpecAMQP.Client.Link.Role :=
  let sender := (choiceValue? "role" "sender").getD "false" == "true"
  let receiver := (choiceValue? "role" "receiver").getD "true" == "true"
  if bit == sender && bit != receiver then some .sender
  else if bit == receiver && bit != sender then some .receiver
  else none

private def performativeOf (body : Value) : Option String :=
  match body with
  | .described descriptor _ =>
      (SpecAMQP.Spec.Frame.typeOfDescriptor descriptor).map (fun declaration => declaration.name)
  | _ => none

private def peerRouteOf (body : Value) : Option PeerRoute := do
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

private def booleanField (typeName fieldName : String) (body : Value) :
    Except Error Bool :=
  match fieldValue typeName fieldName body with
  | none => .ok false
  | some .null => .ok false
  | some (.boolean bit) => .ok bit
  | some _ =>
      .error (protocolError framingErrorCondition "malformed"
        s!"the {fieldName} field of the {typeName} is not a boolean")

private def binaryField (typeName fieldName : String) (body : Value) :
    Except Error (Option Octets) :=
  match fieldValue typeName fieldName body with
  | none => .ok none
  | some .null => .ok none
  | some (.binary payload) => .ok (some payload)
  | some _ =>
      .error (protocolError framingErrorCondition "malformed"
        s!"the {fieldName} field of the {typeName} is not a binary")

private def routeOfHandle (st : State) (handle : Nat) : Except Error PeerRoute :=
  match st.peerRoutes.find? (fun route => route.handle == handle) with
  | some route =>
      if route.role == .sender then .ok route
      else
        .error (protocolError SpecAMQP.Client.Link.unattachedHandleCondition "illegalState"
          s!"handle {handle} names a link endpoint that is not the sender's, and a transfer is the sender's frame")
  | none =>
      .error (protocolError SpecAMQP.Client.Link.unattachedHandleCondition "illegalState"
        s!"handle {handle} is not bound to any link the peer attached")

private def sessionFlowFields (st : State) : List Value :=
  [ .uint st.windows.nextIncomingId
  , .uint st.windows.incomingWindow
  , .uint st.windows.nextOutgoingId
  , .uint st.windows.outgoingWindow ]

private def descriptorOfValue (typeName : String) : Except Error Value :=
  match SpecAMQP.Generated.Oasis.descriptorOf typeName with
  | some declaration =>
      pure (.ulong (declaration.domain * 2 ^ 32 + declaration.code))
  | none =>
      .error (protocolError internalErrorCondition "unsupported"
        s!"the declared surface defines no {typeName} performative")

private def flowOctets (_st : State) (fields : List Value) : Except Error Octets := do
  let descriptor ← descriptorOfValue "flow"
  let body : Value := .described descriptor (.list fields)
  let frame : SpecAMQP.Spec.Frame.Frame :=
    { doff := 2, frameType := .amqp, channel := sessionChannel,
      extended := #[], body := some body, payload := #[] }
  match SpecAMQP.Spec.Frame.writeFrame frame with
  | .error reason =>
      .error (protocolError internalErrorCondition reason.reasonClass reason.message)
  | .ok octets => pure octets

private def receiverHandleOf (st : State) : Except Error Nat :=
  if st.senderOnly then
    .error (protocolError illegalStateCondition "illegalState"
      "the connection is sender-only and attaches no receiver link, so the receiver link has no local handle to grant credit on")
  else
    match SpecAMQP.Client.Link.Link.handleFor st.link receiveLinkName .receiver with
    | some handle => .ok handle
    | none =>
        .error (protocolError internalErrorCondition "illegalState"
          s!"the receiver link {receiveLinkName} has no local handle to grant credit on")

private def receiverInitialCredit (st : State) : Nat :=
  match st.receiverCreditWindow with
  | some window => window
  | none => linkCreditGrant

private def sendReceiverFlow (st : State) (initialCount : Nat) : Except Error State := do
  if st.senderOnly then pure st
  else do
    let handle ← receiverHandleOf st
    let fields := sessionFlowFields st ++
      [ .uint handle
      , .uint (initialCount + st.receivedDeliveries)
      , .uint (receiverInitialCredit st) ]
    let octets ← flowOctets st fields
    pure (appendOctets { st with receiverInitialCount := some initialCount } octets)

/-- Count one newly settled inbound delivery and, for a configured receiver credit window
that is not draining, append one replenishing receiver Flow with delivery-count
`initialCount + receivedDeliveries` and the remaining window credit. Idempotence belongs
to the callers: a repeated or unknown settlement never reaches this helper. -/
private def settleReceiverCredit (st : State) : Except Error State := do
  if st.senderOnly then pure st
  else do
    let settled := { st with receiverSettled := st.receiverSettled + 1 }
    match settled.receiverCreditWindow with
    | none => pure settled
    | some window =>
        if settled.receiverDraining then pure settled
        else
          match settled.receiverInitialCount with
          | none =>
              .error (protocolError internalErrorCondition "illegalState"
                s!"the receiver link {receiveLinkName} has no peer sender attach to replenish credit on")
          | some initialCount => do
              let handle ← receiverHandleOf settled
              let outstanding := settled.receivedDeliveries - settled.receiverSettled
              let fields := sessionFlowFields settled ++
                [ .uint handle
                , .uint (initialCount + settled.receivedDeliveries)
                , .uint (window - outstanding) ]
              let octets ← flowOctets settled fields
              pure (appendOctets settled octets)

private def sendReceiverDrain (st : State) : Except Error State := do
  if st.senderOnly then pure st
  else if st.receiverDraining then pure st
  else
    match st.receiverInitialCount with
    | none =>
        .error (protocolError internalErrorCondition "illegalState"
          s!"the receiver link {receiveLinkName} has no peer sender attach to drain")
    | some initialCount => do
        let handle ← receiverHandleOf st
        let remaining :=
          match st.receiverCreditWindow with
          | some window => window - (st.receivedDeliveries - st.receiverSettled)
          | none => linkCreditGrant - st.receivedDeliveries
        let fields := sessionFlowFields st ++
          [ .uint handle
          , .uint (initialCount + st.receivedDeliveries)
          , .uint remaining
          , .null
          , .boolean true ]
        let octets ← flowOctets st fields
        pure (appendOctets { st with receiverDraining := true } octets)

/-! ## Pure inbound and engine-driving transitions -/

private def applyPeerBegin (st : State) (body : Value) : Except Error State := do
  if SpecAMQP.Client.Session.Session.status st.session != .mapped then
    pure st
  else
    let field (name : String) : Except Error Nat :=
      match (fieldValue "begin" name body).bind valueNat with
      | some value => .ok value
      | none =>
          .error (protocolError invalidFieldCondition "malformed"
            s!"the peer begin does not carry a numeric {name}")
    let nextOutgoing ← field "next-outgoing-id"
    let incoming ← field "incoming-window"
    let outgoing ← field "outgoing-window"
    pure { st with
      windows := SpecAMQP.Spec.Session.Windows.afterReceivingBegin
        st.windows nextOutgoing incoming outgoing }

private def handleAttach (st : State) (octets : Octets) (body : Value) :
    Except Error State := do
  match SpecAMQP.Client.Link.Link.step st.session st.link (.octets octets) with
  | .error reason =>
      .error (protocolError reason.condition reason.reasonClass reason.message)
  | .ok (link, effects) =>
      let st1 ← applyEffects { st with link := link } effects
      match peerRouteOf body with
      | none =>
          .error (protocolError framingErrorCondition "malformed"
            "a peer attach accepted by the link engine carries no routable handle")
      | some route =>
          if st.senderOnly && route.role == .sender && route.name == receiveLinkName then
            throw (protocolError illegalStateCondition "illegalState"
              s!"the connection is sender-only and attaches no receiver link, so the peer sender attach for {receiveLinkName} is refused")
          else do
            let st2 := { st1 with peerRoutes := route :: st1.peerRoutes }
            if route.role == .sender && route.name == receiveLinkName then
              match route.initialDeliveryCount with
              | none =>
                  .error (protocolError framingErrorCondition "malformed"
                    s!"the peer sender attach for {receiveLinkName} carries no initial-delivery-count")
              | some initialCount => sendReceiverFlow st2 initialCount
            else .ok st2

private def parseErrorComposite (value : Value) : Option String × Option String :=
  match value with
  | .described descriptor _ =>
      match SpecAMQP.Spec.Frame.typeOfDescriptor descriptor with
      | some declaration =>
          if declaration.name == "error" then
            let condition :=
              match fieldValue "error" "condition" value with
              | some (.symbol text) => some text
              | _ => none
            let description :=
              match fieldValue "error" "description" value with
              | some (.string text) => some text
              | _ => none
            (condition, description)
          else (none, none)
      | none => (none, none)
  | _ => (none, none)

private def rejectedStateError (state : Value) : Option String × Option String :=
  match state with
  | .described descriptor _ =>
      match SpecAMQP.Spec.Frame.typeOfDescriptor descriptor with
      | some declaration =>
          if declaration.name == "rejected" then
            match fieldValue "rejected" "error" state with
            | some (.null) => (none, none)
            | some error => parseErrorComposite error
            | none => (none, none)
          else (none, none)
      | none => (none, none)
  | _ => (none, none)

private def dispositionOutcomeOf (state : Value) : SendOutcome :=
  match state with
  | .described descriptor _ =>
      match SpecAMQP.Spec.Frame.typeOfDescriptor descriptor with
      | some declaration =>
          if declaration.name == "accepted" then .sent
          else if declaration.name == "rejected" then
            let (condition, description) := rejectedStateError state
            .failed condition description
          else .failed none none
      | none => .failed none none
  | _ => .failed none none

private def detachOutcomeOf (body : Value) : SendOutcome :=
  match fieldValue "detach" "error" body with
  | none => .unknown
  | some .null => .unknown
  | some error =>
      let (condition, description) := parseErrorComposite error
      .failed condition description

private def handleDetach (st : State) (octets : Octets) (body : Value) :
    Except Error State := do
  match SpecAMQP.Client.Link.Link.step st.session st.link (.octets octets) with
  | .error reason =>
      .error (protocolError reason.condition reason.reasonClass reason.message)
  | .ok (link, effects) =>
      let st1 ← applyEffects { st with link := link } effects
      let released := (fieldValue "detach" "handle" body).bind valueNat
      let senderDetached : Bool :=
        match released with
        | some handle =>
            match st1.peerRoutes.find? (fun route =>
              route.handle == handle && route.name == sendLinkName) with
            | some _ => true
            | none => false
        | none => false
      let st2 :=
        if senderDetached then
          let outcome := detachOutcomeOf body
          resolveAllSendOutcomes st1 (fun _ => outcome)
        else st1
      let routes :=
        match released with
        | some handle => st1.peerRoutes.filter (fun route => route.handle != handle)
        | none => st1.peerRoutes
      pure { st2 with peerRoutes := routes }

private def settleInbound (st : State) (decision : SettlementDecision)
    (deliveryId : Nat) : Except Error State := do
  let delivery : SpecAMQP.Client.Settlement.Delivery :=
    { role := .receiver, deliveryNumber := deliveryId }
  let request : SpecAMQP.Client.Settlement.Request :=
    match decision with
    | .accept => .accept delivery
    | .release => .release delivery
    | .reject => .reject delivery
    | .rejectWithError condition description =>
        .rejectWithError delivery condition description
  match SpecAMQP.Client.Settlement.Settlement.step st.session st.settlement
      (.request request) with
  | .error reason =>
      .error (protocolError reason.condition reason.reasonClass reason.message)
  | .ok (settlement, effects) =>
      applyEffects { st with settlement := settlement } effects

private def finishAssembly (st : State) : Except Error State := do
  match st.assembly with
  | none => pure st
  | some assembly =>
      let st0 := { st with assembly := none }
      match SpecAMQP.Client.decodeMessage assembly.payload with
      | .error reason =>
          .error (protocolError framingErrorCondition reason.reasonClass reason.message)
      | .ok message =>
          match st.receiveMode with
          | .autoSettle =>
              let received : Received :=
                { message := message, deliveryId := assembly.deliveryId,
                  deliveryTag := assembly.deliveryTag, epoch := st.epoch }
              let st1 := { st0 with receivedQueue := st0.receivedQueue ++ [received] }
              if assembly.settledBySender then settleReceiverCredit st1
              else do
                let st2 ← settleInbound st1 .accept assembly.deliveryId
                settleReceiverCredit st2
          | .deferred =>
              let delivery : Delivery := fun _ =>
                { message := message, deliveryId := assembly.deliveryId,
                  deliveryTag := assembly.deliveryTag, epoch := st.epoch,
                  settledBySender := assembly.settledBySender, origin := st.origin }
              let st1 := { st0 with deferredQueue := st0.deferredQueue ++ [delivery] }
              if assembly.settledBySender then settleReceiverCredit st1
              else
                pure { st1 with
                  receivedUnsettled := st1.receivedUnsettled ++
                    [{ epoch := st.epoch, deliveryId := assembly.deliveryId,
                       deliveryTag := assembly.deliveryTag }] }

private def handleTransfer (st : State) (frame : SpecAMQP.Spec.Frame.Frame) :
    Except Error State := do
  let body ←
    match frame.body with
    | some body => pure body
    | none =>
        .error (protocolError framingErrorCondition "malformed"
          "the transfer frame carries no performative body")
  let handle ←
    match (fieldValue "transfer" "handle" body).bind valueNat with
    | some handle => pure handle
    | none =>
        .error (protocolError framingErrorCondition "malformed"
          "the transfer names no handle")
  match routeOfHandle st handle with
  | .ok _ =>
      if st.senderOnly then
        throw (protocolError illegalStateCondition "illegalState"
          "the connection is sender-only and attaches no receiver link, so an inbound transfer is refused")
      else pure ()
  | .error failure => throw failure
  let more ← booleanField "transfer" "more" body
  let aborted ← booleanField "transfer" "aborted" body
  let settledBySender ← booleanField "transfer" "settled" body
  let deliveryId? := (fieldValue "transfer" "delivery-id" body).bind valueNat
  let deliveryTag? ← binaryField "transfer" "delivery-tag" body
  let payload := frame.payload
  if st.receivedTransfers >= st.windows.incomingWindow then
    .error (protocolError illegalStateCondition "limit"
      s!"the peer has written {st.receivedTransfers} inbound transfers, and this client's incoming window is {st.windows.incomingWindow}")
  else pure ()
  let advanced : State :=
    { st with
      receivedTransfers := st.receivedTransfers + 1
      windows := SpecAMQP.Spec.Session.Windows.afterReceivingTransfer
        st.windows st.windows.nextIncomingId false }
  match st.assembly with
  | none =>
      match deliveryId?, deliveryTag? with
      | some deliveryId, some deliveryTag =>
          match st.receiverCreditWindow with
          | none =>
              if st.receivedDeliveries >= linkCreditGrant then
                .error (protocolError illegalStateCondition "limit"
                  s!"the peer started delivery {deliveryId} after {st.receivedDeliveries} deliveries, and the link credit this client granted is {linkCreditGrant}")
              else pure ()
          | some window =>
              if st.receivedDeliveries - st.receiverSettled >= window then
                .error (protocolError illegalStateCondition "limit"
                  s!"the peer started delivery {deliveryId} after {st.receivedDeliveries} deliveries with {st.receivedDeliveries - st.receiverSettled} unsettled, and the receiver credit window this client configured is {window}")
              else pure ()
          let consumed : State :=
            { advanced with receivedDeliveries := st.receivedDeliveries + 1 }
          if aborted then pure consumed
          else
            let newAssembly : Assembly :=
              { handle := handle, deliveryId := deliveryId,
                deliveryTag := deliveryTag, settledBySender := settledBySender,
                payload := payload }
            let next : State := { consumed with assembly := some newAssembly }
            if more then pure next else finishAssembly next
      | _, _ =>
          .error (protocolError framingErrorCondition "malformed"
            "the first transfer of a delivery carries no delivery-id or delivery-tag")
  | some current =>
      if current.handle != handle then
        .error (protocolError framingErrorCondition "illegalState"
          s!"a transfer for handle {handle} arrived while the delivery under assembly belongs to handle {current.handle}")
      else pure ()
      match deliveryId? with
      | some deliveryId =>
          if deliveryId != current.deliveryId then
            .error (protocolError framingErrorCondition "malformed"
              s!"a continuation transfer carries delivery-id {deliveryId}, and the delivery under assembly is {current.deliveryId}")
          else pure ()
      | none => pure ()
      match deliveryTag? with
      | some deliveryTag =>
          if deliveryTag != current.deliveryTag then
            .error (protocolError framingErrorCondition "malformed"
              "a continuation transfer carries a delivery-tag that differs from the delivery under assembly")
          else pure ()
      | none => pure ()
      if aborted then
        pure { advanced with assembly := none }
      else
        let assembled : Assembly :=
          { current with payload := current.payload ++ payload }
        let next := { advanced with assembly := some assembled }
        if more then pure next else finishAssembly next

private def handleDisposition (st : State) (body : Value) : Except Error State := do
  let role ←
    match fieldValue "disposition" "role" body with
    | some (.boolean bit) =>
        match roleOfBit bit with
        | some role => pure role
        | none =>
            .error (protocolError framingErrorCondition "malformed"
              "the disposition's role is not one of the values the declared role type names")
    | _ =>
        .error (protocolError framingErrorCondition "malformed"
          "the disposition carries no role")
  let first ←
    match (fieldValue "disposition" "first" body).bind valueNat with
    | some first => pure first
    | none =>
        .error (protocolError framingErrorCondition "malformed"
          "the disposition carries no first delivery-number")
  let last ←
    match fieldValue "disposition" "last" body with
    | none => pure first
    | some .null => pure first
    | some value =>
        match valueNat value with
        | some last => pure last
        | none =>
            .error (protocolError framingErrorCondition "malformed"
              "the disposition's last delivery-number is not an integer")
  if first > last then
    .error (protocolError invalidFieldCondition "malformed"
      s!"the disposition's range runs from delivery {first} to delivery {last}, which is not a range")
  else pure ()
  let settled ← booleanField "disposition" "settled" body
  if role != .receiver then pure st
  else
    let newOutcome := fieldValue "disposition" "state" body
    let resolution? : Option SendOutcome :=
      match newOutcome with
      | some .null => if settled then some .unknown else none
      | some value => some (dispositionOutcomeOf value)
      | none => if settled then some .unknown else none
    let inRangeId := fun id : Nat => first <= id && id <= last
    let resolvedState :=
      match resolution? with
      | some outcome =>
          (st.pendingSendOutcomes.filter inRangeId).foldl
            (fun s id => resolveSendOutcome s id outcome) st
      | none => st
    let inRange := fun entry : Outstanding =>
      entry.role == .sender && first <= entry.deliveryId && entry.deliveryId <= last
    let updated := st.outstanding.map (fun entry =>
      if inRange entry then
        { entry with
          outcome := (match newOutcome with
            | some value => some value
            | none => entry.outcome) }
      else entry)
    let matched := updated.filter inRange
    if matched.isEmpty then pure resolvedState
    else
      let kept := updated.filter (fun entry => !inRange entry)
      let settledNow :=
        if settled then st.settled ++ matched.map (fun entry => entry.toEntry)
        else st.settled
      let outstandingNow := if settled then kept else updated
      pure { resolvedState with outstanding := outstandingNow, settled := settledNow }

private def handleFlow (st : State) (body : Value) : Except Error State := do
  let sessionField (name : String) : Except Error Nat :=
    match (fieldValue "flow" name body).bind valueNat with
    | some value => .ok value
    | none =>
        .error (protocolError invalidFieldCondition "malformed"
          s!"the flow does not carry a numeric {name}")
  let nextOutgoing ← sessionField "next-outgoing-id"
  let incoming ← sessionField "incoming-window"
  let outgoing ← sessionField "outgoing-window"
  let nextIncoming ←
    match (fieldValue "flow" "next-incoming-id" body).bind valueNat with
    | some value => pure value
    | none =>
        .error (protocolError invalidFieldCondition "malformed"
          "the flow does not carry a numeric next-incoming-id, which is mandatory after the peer's begin has arrived")
  let handleValue? := fieldValue "flow" "handle" body
  let handleSet := fieldSet "flow" "handle" body
  let linkFieldsSet :=
    fieldSet "flow" "delivery-count" body || fieldSet "flow" "link-credit" body ||
    fieldSet "flow" "available" body || fieldSet "flow" "drain" body ||
    fieldSet "flow" "properties" body
  let routePlan : Except Error (Option PeerRoute) :=
    if !handleSet then
      if linkFieldsSet then
        .error (protocolError invalidFieldCondition "malformed"
          "the flow has no handle but carries link-specific fields")
      else .ok none
    else
      match handleValue? with
      | some value =>
          match valueNat value with
          | none =>
              .error (protocolError invalidFieldCondition "malformed"
                "the flow's handle is not an integer")
          | some handle =>
              match st.peerRoutes.find? (fun route : PeerRoute => route.handle == handle) with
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
                  .error (protocolError invalidFieldCondition "malformed"
                    "the flow for the peer receiver endpoint does not carry a numeric delivery-count")
            let credit? ←
              match fieldValue "flow" "link-credit" body with
              | none => pure none
              | some .null => pure none
              | some value =>
                  match valueNat value with
                  | some credit => pure (some credit)
                  | none =>
                      .error (protocolError invalidFieldCondition "malformed"
                        "the flow's link-credit field is not an integer")
            pure (some (peerCount, credit?))
  let nextState :=
    { st with
      windows := SpecAMQP.Spec.Session.Windows.afterReceivingFlow
        st.windows nextOutgoing incoming outgoing (some nextIncoming) }
  match creditUpdate with
  | some (peerCount, some credit) =>
      pure { nextState with senderCreditLimit := peerCount + credit }
  | _ => pure nextState

private def checkIncomingChannel (st : State)
    (frame : SpecAMQP.Spec.Frame.Frame) : Except Error Unit :=
  match SpecAMQP.Client.Session.Session.incomingChannel st.session with
  | some mapped =>
      if frame.channel == mapped then .ok ()
      else
        .error (protocolError framingErrorCondition "illegalState"
          s!"an inbound frame carries channel {frame.channel}, and this session's incoming channel is {mapped}")
  | none =>
      .error (protocolError framingErrorCondition "illegalState"
        "an inbound session frame arrived when this session has no incoming channel mapped")

private def handlePeerClose (st : State) : Except Error State := do
  if st.phase == .closed then pure st
  else
    let st1 ←
      if st.connection.endpoint.state == .closeRcvd then
        match stepConnectionRequest st .close with
        | .ok next => pure next
        | .error _ => pure st
      else pure st
    pure (resolveAllSendOutcomes { st1 with phase := .closed } (fun _ => .unknown))

private def processFrameBytes (st : State) (bytes : ByteArray) : Except Error State := do
  if st.phase == .closed then pure st
  else
    let octets : Octets := bytes.data
    let st1 ← stepConnectionOctets st octets
    match st1.connection.endpoint.state with
    | .discarding | .end =>
        pure (resolveAllSendOutcomes st1 (fun _ => .unknown))
    | _ =>
        match SpecAMQP.Spec.Frame.readFrame octets with
        | .error reason =>
            .error (protocolError framingErrorCondition reason.reasonClass reason.message)
        | .ok (frame, consumed) =>
            if consumed != octets.size then
              .error (protocolError framingErrorCondition "malformed"
                s!"the frame reader consumed {consumed} of the {octets.size} octets, leaving {octets.size - consumed} unconsumed")
            else
              match frame.body with
              | none => pure st1
              | some body =>
                  match performativeOf body with
                  | some "begin" =>
                      let st2 ← stepSessionOctets st1 octets
                      applyPeerBegin st2 body
                  | some "end" =>
                      match stepSessionOctets st1 octets with
                      | .error failure => .error failure
                      | .ok st2 =>
                          pure (resolveAllSendOutcomes st2 (fun _ => .unknown))
                  | some "attach" => handleAttach st1 octets body
                  | some "detach" => handleDetach st1 octets body
                  | some "transfer" =>
                      match checkIncomingChannel st1 frame with
                      | .error failure => throw failure
                      | .ok () => handleTransfer st1 frame
                  | some "disposition" =>
                      match checkIncomingChannel st1 frame with
                      | .error failure => throw failure
                      | .ok () => handleDisposition st1 body
                  | some "flow" =>
                      match checkIncomingChannel st1 frame with
                      | .error failure => throw failure
                      | .ok () => handleFlow st1 body
                  | some "close" => handlePeerClose st1
                  | _ => pure st1

private def prepareSend (st : State) (message : Message) :
    Except Error (State × Nat × Outstanding) := do
  match st.failure with
  | some failure => throw failure
  | none => pure ()
  if st.phase != .open then throw Error.closed else pure ()
  let remaining :=
    if st.senderCreditLimit >= st.senderDeliveryCount then
      st.senderCreditLimit - st.senderDeliveryCount
    else 0
  if remaining == 0 then
    throw (protocolError illegalStateCondition "illegalState"
      "the peer has granted no remaining sender link credit, so no transfer may be written")
  else pure ()
  if st.windows.remoteIncomingWindow == 0 then
    throw (protocolError illegalStateCondition "limit"
      "the peer's incoming session window is exhausted, so no transfer may be written")
  else pure ()
  let encoded ←
    match SpecAMQP.Client.encodeMessage message with
    | .ok bytes => pure bytes
    | .error reason =>
        .error (protocolError invalidFieldCondition reason.reasonClass reason.message)
  let deliveryId := st.nextDelivery
  if deliveryId > 2 ^ 32 - 1 then
    .error (protocolError invalidFieldCondition "limit"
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
    SpecAMQP.Client.Transfer.Request.transfer sendLinkName .sender delivery false message
      [encoded.size]
  match SpecAMQP.Client.Transfer.Transfer.step st.session st.link st.transfer
      (.request request) with
  | .error reason =>
      .error (protocolError reason.condition reason.reasonClass reason.message)
  | .ok (transfer, effects) =>
      let st1 ← applyEffects
        { st with
          transfer := transfer
          nextDelivery := deliveryId + 1
          senderDeliveryCount := st.senderDeliveryCount + 1
          windows := SpecAMQP.Spec.Session.Windows.afterSendingTransfer st.windows false }
        effects
      let entry : Outstanding :=
        { epoch := st.epoch, deliveryId := deliveryId, deliveryTag := tag,
          role := .sender, linkName := sendLinkName, outcome := none }
      pure (st1, deliveryId, entry)

/-! ## Owner-lane actions -/

private abbrev DM (α : Type) := LeanIn.Runtime.Pinned (Except Error α)

private def dmBind {α β : Type} (a : DM α) (f : α → DM β) : DM β :=
  LeanIn.Runtime.Pinned.bind a (fun r =>
    match r with
    | Except.ok v => f v
    | Except.error e => LeanIn.Runtime.Pinned.ret (Except.error e))

private def dmPure {α : Type} (v : α) : DM α :=
  LeanIn.Runtime.Pinned.ret (Except.ok v)

private def dmThrow {α : Type} (e : Error) : DM α :=
  LeanIn.Runtime.Pinned.ret (Except.error e)

private def dmTryCatch {α : Type} (a : DM α) (h : Error → DM α) : DM α :=
  LeanIn.Runtime.Pinned.bind a (fun r =>
    match r with
    | Except.ok v => LeanIn.Runtime.Pinned.ret (Except.ok v)
    | Except.error e => h e)

private instance : Monad DM where
  pure := dmPure
  bind := dmBind

private instance : MonadExcept Error DM where
  throw := dmThrow
  tryCatch := dmTryCatch

private def liftPinned {α : Type} (a : LeanIn.Runtime.Pinned α) : DM α :=
  LeanIn.Runtime.Pinned.bind a (fun v => LeanIn.Runtime.Pinned.ret (Except.ok v))

private def dmIO {α : Type} (act : IO α) : DM α :=
  liftPinned (LeanIn.Runtime.PinnedConn.liftIO act)

private def getState (owner : Owner) : DM State := dmIO owner.state.get

private def setState (owner : Owner) (state : State) : DM Unit := dmIO (owner.state.set state)

private def resolveReply {α : Type} (owner : Owner)
    (join : LeanIn.Task.Join (Except Error α)) (res : Except Error α) : DM Unit := do
  dmIO (resolveJoinIO (controlOf owner.control).push join res)

private def resolveCommandFailure (owner : Owner) (cmd : Command) (e : Error) : DM Unit := do
  dmIO (resolveCommandFailureIO (controlOf owner.control).push cmd e)

private def resolveCommandTerminal (owner : Owner) (cmd : Command)
    (outcome : Except Error Accounting) : DM Unit := do
  dmIO (resolveCommandTerminalIO (controlOf owner.control).push cmd outcome)

private def awaitJoinP {α : Type} (join : LeanIn.Task.Join α) : LeanIn.Runtime.Pinned α :=
  LeanIn.Runtime.Pinned.awaitTask
    ⟨fun k ctx => LeanIn.Task.Join.onReady join ctx k⟩

private def mapChannelError (phase : Phase) : AmqpLeanIn.Error → Error
  | .closed =>
      if phase == .closing || phase == .closed then Error.closed
      else Error.transport AmqpLeanIn.Error.closed
  | e => Error.transport e

private partial def serviceWaiters (owner : Owner) : DM Unit := do
  let st ← getState owner
  match st.receivedQueue, st.pendingReceive with
  | r :: rs, join :: js =>
      setState owner { st with receivedQueue := rs, pendingReceive := js }
      resolveReply owner join (.ok r)
      serviceWaiters owner
  | _, _ =>
      match st.deferredQueue, st.pendingDeferred with
      | d :: ds, join :: js =>
          setState owner { st with deferredQueue := ds, pendingDeferred := js }
          resolveReply owner join (.ok d)
          serviceWaiters owner
      | _, _ => pure ()

private def deliverOutcomeReplies (owner : Owner) : DM Unit := do
  let st ← getState owner
  if st.outcomeResolutions.isEmpty then pure ()
  else do
    setState owner { st with outcomeResolutions := [] }
    dmIO do
      for (deliveryId, outcome) in st.outcomeResolutions do
        Control.resolveOutcomeImpl owner.control deliveryId outcome

private def failPendingReceives (owner : Owner) (e : Error) : DM Unit := do
  let st ← getState owner
  let rs := st.pendingReceive
  let ds := st.pendingDeferred
  if rs.isEmpty && ds.isEmpty then pure ()
  else do
    setState owner { st with pendingReceive := [], pendingDeferred := [] }
    for join in rs do
      resolveReply owner join (.error e)
    for join in ds do
      resolveReply owner join (.error e)

private inductive FlushReason where
  | threshold
  | turn
  | prePark

private def flushBuffer (owner : Owner) (reason : FlushReason) : DM Unit := do
  let st ← getState owner
  if st.writeBuf.isEmpty then pure ()
  else do
    let buf := st.writeBuf
    let result ← liftPinned (AmqpLeanIn.Channel.write owner.ch buf)
    match result with
    | .error ce => throw (mapChannelError st.phase ce)
    | .ok () =>
        let st2 ← getState owner
        let st3 := { st2 with
          writeBuf := ByteArray.empty
          octetsWritten := st2.octetsWritten + buf.size }
        let st4 := match reason with
          | .threshold => { st3 with thresholdFlushes := st3.thresholdFlushes + 1 }
          | .turn => { st3 with turnFlushes := st3.turnFlushes + 1 }
          | .prePark => { st3 with preParkFlushes := st3.preParkFlushes + 1 }
        setState owner st4

private def flushAfterEvent (owner : Owner) : DM Unit := do
  let st ← getState owner
  if st.writeBuf.isEmpty then pure ()
  else if st.writeBuf.size >= owner.opts.writeBatchBytes then
    flushBuffer owner .threshold
  else
    flushBuffer owner .turn

private def flushBeforePark (owner : Owner) : DM Unit := do
  let st ← getState owner
  if st.writeBuf.isEmpty then pure ()
  else flushBuffer owner .prePark

private def advanceHandshakeOnce (opts : Options) (st : State) :
    Except Error (State × Bool) :=
  match st.handshake with
  | .awaitHeader =>
      if st.connection.endpoint.state == .hdrExch then
        .ok ({ st with handshake := .needOpen }, true)
      else .ok (st, false)
  | .needOpen =>
      match stepConnectionRequest st (.open containerId opts.openHostname) with
      | .error e => .error e
      | .ok st' => .ok ({ st' with handshake := .awaitOpened }, false)
  | .awaitOpened =>
      if st.connection.endpoint.state == .opened then
        match stepSessionRequest st (.begin 0 sessionWindow sessionWindow) with
        | .error e => .error e
        | .ok st' => .ok ({ st' with handshake := .awaitMapped }, false)
      else .ok (st, false)
  | .awaitMapped =>
      if SpecAMQP.Client.Session.Session.status st.session == .mapped then
        match stepLinkRequest st (.attach sendLinkName .sender 0 opts.senderSource opts.senderTarget) with
        | .error e => .error e
        | .ok st1 =>
            if st.senderOnly then
              .ok ({ st1 with handshake := .awaitReady }, false)
            else
              match stepLinkRequest st1 (.attach receiveLinkName .receiver 0 opts.receiverSource opts.receiverTarget) with
              | .error e => .error e
              | .ok st2 => .ok ({ st2 with handshake := .awaitReady }, false)
      else .ok (st, false)
  | .awaitReady => .ok (st, false)

private partial def advanceHandshake (owner : Owner) : DM Unit := do
  let st ← getState owner
  match advanceHandshakeOnce owner.opts st with
  | .error e => throw e
  | .ok (st', again) =>
      setState owner st'
      if again then advanceHandshake owner else pure ()

private def readyForOpen (st : State) : Bool :=
  st.connection.endpoint.state == .opened &&
  SpecAMQP.Client.Session.Session.status st.session == .mapped &&
  (SpecAMQP.Client.Link.Link.handleFor st.link sendLinkName .sender).isSome &&
  st.senderCreditLimit > st.senderDeliveryCount &&
  (if st.senderOnly then
    (SpecAMQP.Client.Link.Link.handleFor st.link receiveLinkName .receiver).isNone
  else
    (SpecAMQP.Client.Link.Link.handleFor st.link receiveLinkName .receiver).isSome &&
    st.receiverInitialCount.isSome)

private def afterEvent (owner : Owner) : DM Unit := do
  advanceHandshake owner
  flushAfterEvent owner
  let st ← getState owner
  if st.phase == .open || st.phase == .draining then
    serviceWaiters owner
  else if st.phase == .closed then
    failPendingReceives owner Error.closed

private def be32 (bytes : ByteArray) (start : Nat) : Nat :=
  (bytes.data.extract start (start + 4)).foldl (fun acc byte => acc * 256 + byte.toNat) 0

private def looksLikeHeader (bytes : ByteArray) : Bool :=
  bytes.size >= 8 &&
    bytes.data.extract 0 4 == (#[65, 77, 81, 80] : Array UInt8)

private partial def processBuffered (owner : Owner) : DM Bool := do
  let st ← getState owner
  if st.demuxExpectHeader then
    if st.demuxBuf.size < 8 then pure false
    else
      let hdr := st.demuxBuf.extract 0 8
      if !looksLikeHeader hdr then
        throw (protocolError framingErrorCondition "malformed"
          "the peer's first octets are not an AMQP protocol header")
      else
        match stepConnectionOctets st hdr.data with
        | .error e => throw e
        | .ok st1 =>
            setState owner { st1 with
              demuxBuf := st.demuxBuf.extract 8 st.demuxBuf.size
              demuxExpectHeader := false }
            afterEvent owner
            let _ ← processBuffered owner
            pure true
  else
    if st.demuxBuf.size < 4 then pure false
    else
      let size := be32 st.demuxBuf 0
      if size < 8 then
        throw (protocolError framingErrorCondition "malformed"
          s!"a frame header declares {size} octets, below the 8-octet frame header")
      else if st.demuxBuf.size < size then pure false
      else
        let frameBytes := st.demuxBuf.extract 0 size
        let rest := st.demuxBuf.extract size st.demuxBuf.size
        let stR := { st with demuxBuf := rest }
        setState owner stR
        match processFrameBytes stR frameBytes with
        | .error e => throw e
        | .ok st1 =>
            setState owner st1
            deliverOutcomeReplies owner
            afterEvent owner
            let _ ← processBuffered owner
            pure true

private def markFailure (owner : Owner) (e : Error) : DM Unit := do
  let st ← getState owner
  let stored :=
    match st.failure with
    | some failure => failure
    | none => e
  let phase :=
    match st.phase with
    | .open | .draining | .connecting => .closed
    | p => p
  let resolved := resolveAllSendOutcomes st (fun _ => .unknown)
  setState owner { resolved with
    failure := some stored, phase := phase, writeBuf := ByteArray.empty }
  deliverOutcomeReplies owner
  failPendingReceives owner stored

/-! ## Owner-lane read arm -/

private partial def readArm (owner : Owner) : LeanIn.Runtime.Pinned Unit := do
  LeanIn.Runtime.Pinned.handle (do
    let outcome ← AmqpLeanIn.Channel.read owner.ch { maxBytes := 65536 }
    LeanIn.Runtime.PinnedConn.liftIO
      (Control.storeReadSlotImpl owner.control outcome)
    pure ())
    (fun ioErr => do
      let outcome : ReadSlot :=
        .error (AmqpLeanIn.Error.net (.io (toString ioErr)))
      let _ ← LeanIn.Runtime.Pinned.handle
        (LeanIn.Runtime.PinnedConn.liftIO
          (Control.storeReadSlotImpl owner.control outcome))
        (fun _ => pure ())
      pure ())

private def spawnRead (owner : Owner) : DM Unit := do
  let st ← getState owner
  let next := st.inFlightReads + 1
  setState owner { st with
    inFlightReads := next
    readStarts := st.readStarts + 1
    maxInFlightReads := max st.maxInFlightReads next }
  let _ ← liftPinned (LeanIn.Runtime.Pinned.spawn (readArm owner))
  pure ()

private def maybeSpawnRead (owner : Owner) : DM Unit := do
  let st ← getState owner
  if st.failure.isNone && !st.shutdown && st.inFlightReads == 0 &&
      (st.phase == .open || st.phase == .draining) then
    spawnRead owner
  else pure ()

private def processReadSlot (owner : Owner) (raw : ReadSlot) : DM Unit := do
  let st ← getState owner
  let inFlight := if st.inFlightReads > 0 then st.inFlightReads - 1 else 0
  let st1 := { st with
    inFlightReads := inFlight
    readCompletions := st.readCompletions + 1 }
  setState owner st1
  if st1.failure.isSome || st1.phase == .closed || st1.phase == .closing || st1.shutdown then
    pure ()
  else do
    let outcome : Except Error AmqpLeanIn.ReadOutcome :=
      match raw with
      | .ok out => .ok out
      | .error ce => .error (mapChannelError st1.phase ce)
    match outcome with
    | .error e => markFailure owner e
    | .ok .eof => markFailure owner (.transport (AmqpLeanIn.Error.closed))
    | .ok (.data bytes) =>
        let st2 ← getState owner
        setState owner { st2 with demuxBuf := st2.demuxBuf ++ bytes }
        try
          let _ ← processBuffered owner
          pure ()
        catch e =>
          markFailure owner e

/-! ## Handshake -/

private partial def handshakeLoop (owner : Owner) : DM Unit := do
  flushBeforePark owner
  let _ ← processBuffered owner
  let st ← getState owner
  if readyForOpen st then
    setState owner { st with phase := .open }
    spawnRead owner
    dmIO (Control.resolveReadyImpl owner.control (.ok ()))
    pure ()
  else do
    let result ← liftPinned (AmqpLeanIn.Channel.read owner.ch
      { maxBytes := 65536, deadline := owner.opts.timeout, stop := owner.opts.stop })
    match result with
    | .error ce => throw (mapChannelError .connecting ce)
    | .ok .eof => throw (.transport (AmqpLeanIn.Error.closed))
    | .ok (.data bytes) =>
        let st2 ← getState owner
        setState owner { st2 with demuxBuf := st2.demuxBuf ++ bytes }
        handshakeLoop owner

/-! ## Commands -/

private def attemptState (st : State) (step : State → Except Error State) :
    State × Option Error :=
  match step st with
  | .ok next => (next, none)
  | .error e => (st, some e)

private def firstSome : List (Option Error) → Option Error
  | [] => none
  | some e :: _ => some e
  | none :: rest => firstSome rest

private def handleClose (owner : Owner)
    (reply : LeanIn.Task.Join (Except Error Accounting)) : DM Unit := do
  let st ← getState owner
  match st.closeOutcome with
  | some outcome =>
      resolveReply owner reply outcome
      setState owner { st with shutdown := true }
  | none => do
      let pendingResolved := resolveAllSendOutcomes st (fun _ => .unknown)
      setState owner pendingResolved
      deliverOutcomeReplies owner
      let st ← getState owner
      let stored := st.failure
      let skipTeardown := st.phase == .closed && stored.isNone
      let stBase := { st with phase := .closing }
      let (stA, eA) :=
        if skipTeardown then (stBase, none)
        else attemptState stBase (fun s => stepLinkRequest s (.detach sendLinkName))
      let (stB, eB) :=
        if skipTeardown || st.senderOnly then (stA, none)
        else attemptState stA (fun s => stepLinkRequest s (.detach receiveLinkName))
      let (stC, eC) :=
        if skipTeardown then (stB, none)
        else attemptState stB (fun s => stepSessionRequest s .end_)
      let (stD, eD) :=
        if skipTeardown then (stC, none)
        else attemptState stC (fun s => stepConnectionRequest s .close)
      setState owner stD
      let teardownErr := firstSome [eA, eB, eC, eD]
      let flushErr ←
        if skipTeardown then pure (none : Option Error)
        else
          try
            flushBuffer owner .turn
            pure (none : Option Error)
          catch e =>
            pure (some e)
      -- With `closeNotify`, start the TLS close_notify after the AMQP Close bytes have
      -- been flushed. `Channel.shutdown` queues close_notify and drains the session's TLS
      -- output to the socket before it returns, so the clean TLS shutdown leaves the socket
      -- ahead of the connection close the episode teardown performs once this handler has
      -- resolved its reply. The connection is deliberately not closed here: the owner-lane
      -- state updates and reply resolution below still run on this connection, and an
      -- explicit connection close here refuses those later pinned operations. A shutdown
      -- that cannot queue close_notify is a typed close failure, but never replaces a
      -- stored earlier failure.
      let shutdownErr ←
        if owner.opts.closeNotify && !skipTeardown then do
          let outcome ← liftPinned (AmqpLeanIn.Channel.shutdown owner.ch)
          let failure : Option Error :=
            match outcome with
            | .ok .queued => none
            | .ok .wantRead =>
                some (protocolError illegalStateCondition "illegalState"
                  "the TLS shutdown during close returned wantRead, so close_notify was not queued")
            | .ok .refused =>
                some (protocolError illegalStateCondition "illegalState"
                  "the TLS session refused the local shutdown during close, so close_notify was not queued")
            | .error ce => some (mapChannelError .closing ce)
          pure failure
        else pure (none : Option Error)
      let stNow ← getState owner
      let outcome : Except Error Accounting :=
        match stored with
        | some failure => .error failure
        | none =>
            match firstSome [teardownErr, flushErr, shutdownErr] with
            | some failure => .error failure
            | none => .ok (accountingOf stNow)
      setState owner { stNow with
        phase := .closed
        closeOutcome := some outcome
        shutdown := true }
      dmIO (Control.setTerminalImpl owner.control outcome)
      failPendingReceives owner Error.closed
      resolveReply owner reply outcome
      pure ()

private def handleCommand (owner : Owner) : Command → DM Unit
  | .send message reply => do
      let st ← getState owner
      match st.failure with
      | some failure => resolveReply owner reply (.error failure)
      | none =>
          match prepareSend st message with
          | .error e => resolveReply owner reply (.error e)
          | .ok (st1, deliveryId, entry) => do
              setState owner st1
              flushAfterEvent owner
              let st2 ← getState owner
              setState owner { st2 with outstanding := entry :: st2.outstanding }
              resolveReply owner reply (.ok deliveryId)
  | .sendOutcome message reply => do
      let st ← getState owner
      match st.failure with
      | some failure => resolveReply owner reply (.error failure)
      | none =>
          match prepareSend st message with
          | .error e => resolveReply owner reply (.error e)
          | .ok (st1, deliveryId, entry) => do
              setState owner st1
              let flushed : Except Error Unit ←
                try
                  flushAfterEvent owner
                  pure (.ok ())
                catch e => pure (.error e)
              match flushed with
              | .error e =>
                  resolveReply owner reply (.ok .unknown)
                  if fatalFailure e then markFailure owner e else pure ()
              | .ok () =>
                  let st2 ← getState owner
                  let st3 := { st2 with outstanding := entry :: st2.outstanding }
                  setState owner { st3 with
                    pendingSendOutcomes := st3.pendingSendOutcomes ++ [deliveryId] }
                  let registered ← dmIO
                    (Control.registerOutcomeImpl owner.control deliveryId reply)
                  if !registered then do
                    let st4 ← getState owner
                    setState owner { st4 with
                      pendingSendOutcomes :=
                        st4.pendingSendOutcomes.filter (fun id => id != deliveryId) }
  | .receive reply => do
      let st ← getState owner
      match st.failure with
      | some failure => resolveReply owner reply (.error failure)
      | none =>
          if st.phase == .open || st.phase == .draining then do
            setState owner { st with pendingReceive := st.pendingReceive ++ [reply] }
            serviceWaiters owner
          else resolveReply owner reply (.error Error.closed)
  | .receiveDeferred reply => do
      let st ← getState owner
      match st.failure with
      | some failure => resolveReply owner reply (.error failure)
      | none =>
          if st.phase == .open || st.phase == .draining then do
            setState owner { st with pendingDeferred := st.pendingDeferred ++ [reply] }
            serviceWaiters owner
          else resolveReply owner reply (.error Error.closed)
  | .settle deliveryId deliveryTag epoch decision reply => do
      let st ← getState owner
      match st.failure with
      | some failure => resolveReply owner reply (.error failure)
      | none =>
          if st.phase == .open || st.phase == .draining then do
            let entryMatches := fun (entry : ReceivedUnsettled) =>
              entry.deliveryId == deliveryId && entry.deliveryTag == deliveryTag &&
                entry.epoch == epoch
            match st.receivedUnsettled.find? entryMatches with
            | none => resolveReply owner reply (.ok ())
            | some _ =>
                match settleInbound st decision deliveryId with
                | .error e => resolveReply owner reply (.error e)
                | .ok st1 =>
                    match settleReceiverCredit st1 with
                    | .error e => resolveReply owner reply (.error e)
                    | .ok st2 => do
                        setState owner st2
                        flushAfterEvent owner
                        let st3 ← getState owner
                        setState owner { st3 with
                          receivedUnsettled := st3.receivedUnsettled.filter (fun entry => !entryMatches entry) }
                        resolveReply owner reply (.ok ())
          else resolveReply owner reply (.error Error.closed)
  | .drainReceiver reply => do
      let st ← getState owner
      match st.failure with
      | some failure => resolveReply owner reply (.error failure)
      | none =>
          if st.phase == .open || st.phase == .draining then
            if st.senderOnly then
              resolveReply owner reply (.ok ())
            else
              match sendReceiverDrain st with
              | .error e => resolveReply owner reply (.error e)
              | .ok st1 => do
                  setState owner st1
                  flushAfterEvent owner
                  resolveReply owner reply (.ok ())
          else resolveReply owner reply (.error Error.closed)
  | .accounting reply => do
      let st ← getState owner
      resolveReply owner reply (.ok (accountingOf st))
  | .drain reply => do
      let st ← getState owner
      if st.failure.isNone && st.phase == .open then
        setState owner { st with phase := .draining }
      resolveReply owner reply (.ok (accountingOf st))
  | .observations reply => do
      let st ← getState owner
      resolveReply owner reply (.ok (observationsOf st))
  | .close reply => handleClose owner reply

private partial def processCommands (owner : Owner) : List Command → DM Unit
  | [] => pure ()
  | cmd :: rest => do
      let st ← getState owner
      if st.shutdown then do
        let outcome := st.closeOutcome.getD (.error Error.closed)
        resolveCommandTerminal owner cmd outcome
        processCommands owner rest
      else do
        let _ ← try
          handleCommand owner cmd
          pure (none : Option Error)
        catch e =>
          resolveCommandFailure owner cmd e
          if fatalFailure e then markFailure owner e
          pure (some e)
        processCommands owner rest

private partial def ownerLoopBody (owner : Owner) : DM Unit := do
  let st0 ← getState owner
  if st0.shutdown then pure ()
  else do
    let (cmds, slot?) ← dmIO (Control.takeWorkImpl owner.control)
    if cmds.isEmpty && slot?.isNone then do
      maybeSpawnRead owner
      let st ← getState owner
      if st.shutdown then pure ()
      else do
        let flushOk : Bool ←
          if st.failure.isSome then
            pure true
          else
            try
              flushBeforePark owner
              pure true
            catch e =>
              markFailure owner e
              pure false
        if flushOk then do
          match ← dmIO (Control.prepareParkImpl owner.control) with
          | .waited join =>
              let _ ← liftPinned (awaitJoinP join)
              ownerLoopBody owner
          | .work cmds' slot' => do
              match slot' with
              | some raw => processReadSlot owner raw
              | none => pure ()
              processCommands owner cmds'
              ownerLoopBody owner
        else
          ownerLoopBody owner
    else do
      match slot? with
      | some raw => processReadSlot owner raw
      | none => pure ()
      processCommands owner cmds
      ownerLoopBody owner

private partial def ownerLoop (owner : Owner) : DM Unit := do
  let _ ← processBuffered owner
  ownerLoopBody owner

/-! ## Episode body, actor, and launch -/

private def initialHandshakeState (origin : IO.Ref Unit) (opts : Options)
    (session : SpecAMQP.Client.Session.Session) : State :=
  { connection := SpecAMQP.Client.Connection.Engine.initial
    session := session
    link := SpecAMQP.Client.Link.Link.new session
    transfer := SpecAMQP.Client.Transfer.Transfer.new session
    settlement := SpecAMQP.Client.Settlement.Settlement.new session
    phase := .connecting
    handshake := .awaitHeader
    failure := none
    epoch := opts.epoch
    receiveMode := opts.receiveMode
    senderOnly := opts.senderOnly
    origin := origin
    nextDelivery := 0
    peerRoutes := []
    outstanding := []
    settled := []
    receivedUnsettled := []
    assembly := none
    receivedQueue := []
    deferredQueue := []
    pendingReceive := []
    pendingDeferred := []
    pendingSendOutcomes := []
    outcomeResolutions := []
    demuxBuf := ByteArray.empty
    demuxExpectHeader := true
    writeBuf := ByteArray.empty
    octetsWritten := 0
    receivedDeliveries := 0
    receiverSettled := 0
    receivedTransfers := 0
    senderCreditLimit := 0
    senderDeliveryCount := 0
    windows := SpecAMQP.Spec.Session.Windows.afterSendingBegin
      SpecAMQP.Spec.Session.Windows.start 0 sessionWindow sessionWindow
    receiverCreditWindow := opts.receiverCreditWindow
    receiverInitialCount := none
    receiverDraining := false
    inFlightReads := 0
    maxInFlightReads := 0
    readStarts := 0
    readCompletions := 0
    turnFlushes := 0
    preParkFlushes := 0
    thresholdFlushes := 0
    closeOutcome := none
    shutdown := false }

private def resolveReadyP (control : Control) (res : Except Error Unit) :
    LeanIn.Runtime.Pinned Unit :=
  LeanIn.Runtime.Pinned.handle
    (LeanIn.Runtime.PinnedConn.liftIO (Control.resolveReadyImpl control res))
    (fun _ => pure ())

private def closeChannelQuietly (ch : AmqpLeanIn.Channel) : LeanIn.Runtime.Pinned Unit :=
  LeanIn.Runtime.Pinned.handle (AmqpLeanIn.Channel.close ch) (fun _ => pure ())

private def episodeBody (host : String) (opts : Options) (control : Control)
    (pc : LeanIn.Runtime.PinnedConn) :
    LeanIn.Runtime.Pinned (Except IO.Error Unit) := do
  match ← AmqpLeanIn.Channel.client pc { host := host, caFile := opts.caFile }
      { clock := opts.clock, deadline := opts.timeout, stop := opts.stop } with
  | .error ce =>
      let e := mapChannelError .connecting ce
      resolveReadyP control (.error e)
      pure (.ok ())
  | .ok ch =>
      let saslResult ←
        match opts.sasl with
        | none => pure (.ok () : Except Error Unit)
        | some handler =>
            LeanIn.Runtime.Pinned.handle (handler ch)
              (fun ioErr =>
                pure (.error (.transport (.net (.io (toString ioErr))))))
      match saslResult with
      | .error e =>
          resolveReadyP control (.error e)
          let _ ← closeChannelQuietly ch
          pure (.ok ())
      | .ok () =>
          match SpecAMQP.Client.Session.Session.new sessionChannel with
          | .error reason =>
              let e := protocolError reason.condition reason.reasonClass reason.message
              resolveReadyP control (.error e)
              let _ ← closeChannelQuietly ch
              pure (.ok ())
          | .ok session =>
              let origin := (controlOf control).origin
              let st0 := initialHandshakeState origin opts session
              match stepConnectionRequest st0 .sendHeader with
              | .error e =>
                  resolveReadyP control (.error e)
                  let _ ← closeChannelQuietly ch
                  pure (.ok ())
              | .ok st1 =>
                  let stateRef ← LeanIn.Runtime.PinnedConn.liftIO (IO.mkRef st1)
                  let owner : Owner :=
                    { ch := ch, state := stateRef, control := control, opts := opts }
                  let hResult ← LeanIn.Runtime.Pinned.handle (handshakeLoop owner)
                    (fun ioErr =>
                      pure (.error (.transport (.net (.io (toString ioErr))))))
                  match hResult with
                  | .error e =>
                      resolveReadyP control (.error e)
                      let _ ← closeChannelQuietly ch
                      pure (.ok ())
                  | .ok () =>
                      let lResult ← LeanIn.Runtime.Pinned.handle (ownerLoop owner)
                        (fun ioErr =>
                          pure (.error (.transport (.net (.io (toString ioErr))))))
                      match lResult with
                      | .ok () =>
                          let finalState ←
                            LeanIn.Runtime.PinnedConn.liftIO stateRef.get
                          if finalState.inFlightReads == 0 then
                            let _ ← closeChannelQuietly ch
                            pure (.ok ())
                          else pure (.ok ())
                      | .error e =>
                          resolveReadyP control (.error e)
                          let _ ← LeanIn.Runtime.Pinned.handle
                            (LeanIn.Runtime.PinnedConn.liftIO
                              (Control.setTerminalImpl control (.error e)))
                            (fun _ => pure ())
                          pure (.ok ())

private def connectFailureToError : LeanIn.Runtime.Io.ConnectFailure → Error
  | .timedOut => .transport (AmqpLeanIn.Error.deadline)
  | .failed message => .transport (.net (.io message))
  | .local message => .transport (.net (.io message))

private def actorBody {cap : Nat} (e : LeanIn.Runtime.Executor cap)
    (addr : Std.Net.SocketAddress) (host : String) (opts : Options)
    (control : Control) : LeanIn.Runtime.Pinned Unit := do
  let outcome ← LeanIn.Runtime.Pinned.awaitTask
    (LeanIn.Runtime.connectPinned e addr 10000 (episodeBody host opts control))
  match outcome with
  | .error failure =>
      let err := connectFailureToError failure
      let _ ← LeanIn.Runtime.Pinned.handle
        (LeanIn.Runtime.PinnedConn.liftIO
          (Control.resolveReadyImpl control (.error err)))
        (fun _ => pure ())
      pure ()
  | .ok (.done ()) =>
      let _ ← LeanIn.Runtime.Pinned.handle
        (LeanIn.Runtime.PinnedConn.liftIO
          (Control.resolveReadyImpl control (.error Error.closed)))
        (fun _ => pure ())
      pure ()
  | .ok (.lost cause) =>
      let err : Error := .transport (.net (.io (toString cause)))
      let _ ← LeanIn.Runtime.Pinned.handle
        (LeanIn.Runtime.PinnedConn.liftIO do
          let done? ← LeanIn.Task.Join.value? (controlOf control).ready
          match done? with
          | none => Control.resolveReadyImpl control (.error err)
          | some _ => Control.setTerminalImpl control (.error err))
        (fun _ => pure ())
      pure ()

private def ioE {α : Type} (act : IO α) : LeanIn.Task.EAsync Error α :=
  ⟨fun k ctx => do
    let result : Except Error α ←
      try pure (.ok (← act))
      catch e => pure (.error (.transport (.net (.io (toString e)))))
    k result ctx⟩

private def awaitReply {α : Type} (join : LeanIn.Task.Join (Except Error α)) :
    LeanIn.Task.EAsync Error α :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady join ctx k⟩

private def mapEAsync {ε1 ε2 α : Type} (f : ε1 → ε2)
    (a : LeanIn.Task.EAsync ε1 α) : LeanIn.Task.EAsync ε2 α :=
  ⟨fun k ctx => a.step (fun r ctx' =>
    k (match r with
      | .ok v => .ok v
      | .error e => .error (f e)) ctx') ctx⟩

private def connectPreconditionError : Error :=
  .transport (.net (.io "connect requires an owner-lane step of the executor"))

/-- Start one connection episode on an owner-lane actor and return its shared control
once the AMQP handshake has completed. -/
def launchClient {cap : Nat} (e : LeanIn.Runtime.Executor cap)
    (addr : Std.Net.SocketAddress) (host : String) (opts : Options) :
    LeanIn.Task.EAsync Error Control := do
  match opts.receiverCreditWindow with
  | some 0 =>
      throw (protocolError illegalStateCondition "limit"
        "the receiver credit window must be at least one, and the configured window is 0")
  | _ => pure ()
  let control ← ioE do
    let impl ← newControlImpl e opts
    let c : Control := fun _ => impl
    pure c
  let _entry ← mapEAsync (fun _ => connectPreconditionError)
    (LeanIn.Runtime.Pinned.startOn e 0 (actorBody e addr host opts control))
  let readyResult : LeanIn.Task.EAsync Error Unit :=
    ⟨fun k ctx => LeanIn.Task.Join.onReady (controlOf control).ready ctx k⟩
  let _ ← readyResult
  pure control

/-! ## Public submission helpers -/

private def submitOpen {α : Type} (control : Control)
    (make : LeanIn.Task.Join (Except Error α) → Command) :
    LeanIn.Task.EAsync Error α := do
  let reply ← ioE (LeanIn.Task.Join.new (α := Except Error α))
  let terminal? ← ioE (Control.enqueueImpl control (make reply))
  match terminal? with
  | some _ => throw Error.closed
  | none => awaitReply reply

private def submitClose (control : Control) :
    LeanIn.Task.EAsync Error Accounting := do
  let reply ← ioE (LeanIn.Task.Join.new (α := Except Error Accounting))
  let terminal? ← ioE (Control.enqueueImpl control (.close reply))
  match terminal? with
  | some outcome =>
      match outcome with
      | .ok accounting => pure accounting
      | .error e => throw e
  | none => awaitReply reply

/-- Send one message on the client's sender link and return its delivery-number. -/
def submitSend (control : Control) (message : Message) :
    LeanIn.Task.EAsync Error Nat :=
  submitOpen control (fun reply => .send message reply)

/-- Send one message on the client's sender link and report its classified outcome. -/
def submitSendOutcome (control : Control) (message : Message) :
    LeanIn.Task.EAsync Error SendOutcome :=
  submitOpen control (fun reply => .sendOutcome message reply)

/-- Wait for one message on an auto-settling client; on a sender-only connection no
receiver link exists, so the wait stays pending until the connection fails or closes. -/
def submitReceive (control : Control) : LeanIn.Task.EAsync Error Received := do
  if (controlOf control).mode != .autoSettle then
    throw (protocolError illegalStateCondition "illegalState"
      "this client posts inbound deliveries unsettled for a delivery-scoped decision, so it has no auto-settling receive")
  else pure ()
  submitOpen control (fun reply => .receive reply)

/-- Wait for one unsettled delivery on a deferred-mode client; on a sender-only
connection no receiver link exists, so the wait stays pending until the connection
fails or closes. -/
def submitReceiveDeferred (control : Control) : LeanIn.Task.EAsync Error Delivery := do
  if (controlOf control).mode != .deferred then
    throw (protocolError illegalStateCondition "illegalState"
      "this client settles inbound deliveries as receive reports them, so it has no unsettled delivery to hand out")
  else pure ()
  submitOpen control (fun reply => .receiveDeferred reply)

/-- Submit one delivery-scoped settlement after checking mode, origin, and epoch. -/
def submitSettlement (control : Control) (delivery : Delivery)
    (decision : SettlementDecision) : LeanIn.Task.EAsync Error Unit := do
  let impl := controlOf control
  if impl.mode != .deferred then
    throw (protocolError illegalStateCondition "illegalState"
      "this client settles inbound deliveries itself, so a delivery-scoped decision does not apply to it")
  else pure ()
  let detail := delivery DeliveryKey.key
  let same ← ioE (ST.Ref.ptrEq detail.origin impl.origin)
  if !same then
    throw (protocolError illegalStateCondition "illegalState"
      "this delivery was not received on this client, so this client will not settle it")
  else pure ()
  if detail.epoch != impl.epoch then
    throw (protocolError illegalStateCondition "illegalState"
      "this delivery belongs to a different connection epoch than this client")
  else pure ()
  submitOpen control
    (fun reply => .settle detail.deliveryId detail.deliveryTag detail.epoch decision reply)

/-- Emit the receiver Flow with the AMQP `drain` flag and no new link credit; on a
sender-only connection it resolves as an idempotent no-op that writes no Flow. -/
def submitDrainReceiver (control : Control) : LeanIn.Task.EAsync Error Unit :=
  submitOpen control (fun reply => .drainReceiver reply)

/-- Report the unsettled-delivery ledger without stopping the client. -/
def submitAccounting (control : Control) : LeanIn.Task.EAsync Error Accounting :=
  submitOpen control (fun reply => .accounting reply)

/-- Stop accepting sends and report the ledger. -/
def submitDrain (control : Control) : LeanIn.Task.EAsync Error Accounting :=
  submitOpen control (fun reply => .drain reply)

/-- Report the ordered read-only observation counters. -/
def submitObservations (control : Control) : LeanIn.Task.EAsync Error Observations :=
  submitOpen control (fun reply => .observations reply)

/-- Close the client and report the ledger, idempotently. -/
def submitCloseClient (control : Control) : LeanIn.Task.EAsync Error Accounting :=
  submitClose control
