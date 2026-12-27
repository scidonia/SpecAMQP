import LeanIn
import LeanIn.Runtime.Net
import LeanIn.Runtime.Clock
import AmqpLeanIn.Client

/-!
# The connection supervisor

This module holds one long-lived owner-lane root above the public
`AmqpLeanIn.Client` handle. The root runs `Client.connect` episodes, observes
each episode through one pending `Client.receiveDeferred` pump, reconnects from
transport loss and clean episode end with bounded exponential backoff on the
injected `Runtime.HarnessClock`, and re-attaches the fixed logical links in
retained order on every new epoch. With the default
`Options.senderOnly := false` the retained table holds the sender then the
receiver link and every epoch attaches both, grants receiver credit and detaches
both on close; with `Options.senderOnly := true` the retained table holds only
the sender link `"send"`, every epoch passes `senderOnly := true` to its client
(so no receiver link attaches, no receiver credit Flow is emitted and close
detaches only the sender link), and the internal `Client.receiveDeferred` pump
stays in place for transport-loss detection.

The public surface is `Supervisor`, an opaque keyed handle; `Delivery`, an
opaque keyed handle retaining its origin epoch, delivery id, exact delivery
tag, origin client, and origin root; the typed `Error`; and the operation set
`connect`, `send`, `sendOutcome`, `receive`, `receiveDeferred`, `accept`,
`release`, `reject`, `rejectWithError`, `drainReceiver`, `accounting`,
`linkDetached`, and `close`. All connection,
client, clock, and state mutation stays inside the owner-lane root; public
callers reach it only through the mutex-guarded event queue and wake join of
`Control`.

`drainReceiver` records a retained drain intent on the root: attached, it
delegates to the current epoch's idempotent `Client.drainReceiver`; reconnecting,
it resolves and retains the intent so the replacement epoch drains immediately
after attaching and before its deferred pump starts. On a sender-only supervisor
the delegated `Client.drainReceiver` is an idempotent no-op that emits no Flow.

On loss the pure policy marks every retained link detached and moves the lost
epoch's unsettled sent and received entries into `linkDetached`, retaining
their origin epoch and exact delivery tags; the replacement epoch attaches
fresh links in the retained order and never replays a settled delivery or
settles an old delivery tag on a new link. The cumulative `settled` ledger is
merged idempotently by `(epoch, deliveryId, deliveryTag)` and stays sorted by
`(epoch, deliveryId)` across epochs and through `close`.
-/

namespace AmqpLeanIn.Supervisor

open SpecAMQP.Harness (Octets)

private instance : Inhabited (LeanIn.Runtime.Pinned α) :=
  ⟨LeanIn.Runtime.Pinned.fail default⟩

/-! ## Public vocabulary -/

/-- A message carried through the supervisor. -/
abbrev Message := AmqpLeanIn.Client.Message

/-- A received message as `receive` reports it on an auto-settling supervisor. -/
abbrev Received := AmqpLeanIn.Client.Received

/-- The classified outcome a supervised send reports once the client resolves it. -/
abbrev SendOutcome := AmqpLeanIn.Client.SendOutcome

/-- One accepted delivery as the cumulative ledger reports it. -/
abbrev AccountingEntry := AmqpLeanIn.Client.AccountingEntry

/-- What a supervisor operation reports instead of a diagnostic string. -/
inductive Error where
  /-- An episode, connect, send, or settlement failure, with the client's type preserved. -/
  | client (error : AmqpLeanIn.Client.Error)
  /-- A settlement or observation refused because the delivery's origin epoch was lost. -/
  | linkDetached (epoch : Nat)
  /-- The supervisor (or its root) is terminal. -/
  | closed
  /-- A delivery value from another supervisor, refused before any request or octet. -/
  | foreignDelivery
deriving Repr, BEq

/-- Options for one supervised connection. The clock is the injected harness clock the
retry deadlines are scheduled on; the supervisor owns close and recovery, so no connect
budget or stop is passed to the client episodes. The client's additive receiver credit
window, close-notify and sender-only options are passed through to every connection
epoch. -/
structure Options where
  /-- The harness clock the retry deadlines are scheduled on. -/
  clock : LeanIn.Runtime.HarnessClock
  /-- CA bundle added to the platform's default trust roots. -/
  caFile : Option String := none
  /-- An optional SASL handler negotiated inline before the AMQP open. -/
  sasl : Option AmqpLeanIn.Client.SaslHandler := none
  /-- How inbound deliveries are handed to callers. -/
  receiveMode : AmqpLeanIn.Client.ReceiveMode := .autoSettle
  /-- Writer batch threshold in octets; 0 flushes every append. -/
  writeBatchBytes : Nat := 16384
  /-- Receiver link credit window; `none` grants the fixed credit grant once. -/
  receiverCreditWindow : Option Nat := none
  /-- Emit a clean TLS `close_notify` after the AMQP Close is flushed. -/
  closeNotify : Bool := false
  /-- The AMQP `open` hostname field, distinct from the network host argument;
  `none` leaves the field unset. -/
  openHostname : Option String := none
  /-- The sender link's optional `source` terminus address. -/
  senderSource : Option String := none
  /-- The sender link's optional `target` terminus address. -/
  senderTarget : Option String := none
  /-- The receiver link's optional `source` terminus address. -/
  receiverSource : Option String := none
  /-- The receiver link's optional `target` terminus address. -/
  receiverTarget : Option String := none
  /-- Attach only the sender link `"send"` on every connection epoch and re-attach only
  that link after loss, emit no receiver credit Flow, and detach only the sender link on
  close; a sender-only supervisor retains only the sender logical link. `false` (the
  default) attaches both links, grants receiver credit and detaches both as before. -/
  senderOnly : Bool := false

/-- The key a deferred delivery's representation is held behind. -/
private inductive DeliveryKey where
  | key

/-- What a supervisor delivery retains: the message, its delivery id and exact tag, its
origin epoch, the origin client and its deferred delivery, and the origin root identity. -/
private structure DeliveryImpl where
  message : Message
  deliveryId : Nat
  deliveryTag : Octets
  epoch : Nat
  originDelivery : AmqpLeanIn.Client.Delivery
  originClient : AmqpLeanIn.Client.Client
  originRoot : IO.Ref Unit

/-- One inbound delivery a deferred-mode supervisor posted without settling it. -/
def Delivery : Type := DeliveryKey → DeliveryImpl

/-- The message the delivery carried. -/
def Delivery.message (delivery : Delivery) : Message :=
  (delivery DeliveryKey.key).message

/-- The delivery-number the transfer carried. -/
def Delivery.deliveryId (delivery : Delivery) : Nat :=
  (delivery DeliveryKey.key).deliveryId

/-- The exact delivery-tag the transfer carried. -/
def Delivery.deliveryTag (delivery : Delivery) : Octets :=
  (delivery DeliveryKey.key).deliveryTag

/-- The connection epoch the delivery belongs to. -/
def Delivery.epoch (delivery : Delivery) : Nat :=
  (delivery DeliveryKey.key).epoch

instance : Repr Delivery where
  reprPrec delivery _ :=
    s!"AmqpLeanIn.Supervisor.Delivery (deliveryId {delivery.deliveryId}, epoch {delivery.epoch})"

/-- The supervisor's cumulative delivery accounting snapshot. -/
structure Accounting where
  /-- The current or last-attached connection epoch. -/
  epoch : Nat
  /-- Peer-confirmed sent deliveries, cumulative across epochs, sorted by `(epoch, deliveryId)`. -/
  settled : List AccountingEntry
  /-- Sent deliveries of the current epoch still outstanding. -/
  outstanding : List AccountingEntry
  /-- Deferred inbound deliveries of the current epoch not yet settled. -/
  receivedUnsettled : List AccountingEntry
  /-- Unsettled entries whose originating epoch was lost, sorted by `(epoch, deliveryId)`. -/
  linkDetached : List AccountingEntry
deriving Repr

/-! ## Pure policy -/

/-- A logical link's role in the fixed retained table. -/
private inductive LinkRole where
  | sender
  | receiver

/-- One logical link: its name, role, attached epoch, and whether it is attached. -/
private structure LinkEntry where
  name : String
  role : LinkRole
  epoch : Nat
  attached : Bool

/-- The fixed logical link table in retained order: the sender then the receiver;
sender-only mode retains only the sender link. -/
private def retainedLinkTable (senderOnly : Bool) : List (String × LinkRole) :=
  if senderOnly then [("send", .sender)]
  else [("send", .sender), ("receive", .receiver)]

/-- Install the retained link order attached at `epoch`, keeping only the sender link in
sender-only mode. -/
private def reattach (senderOnly : Bool) (epoch : Nat) : List LinkEntry :=
  (retainedLinkTable senderOnly).map
    (fun pair => { name := pair.1, role := pair.2, epoch := epoch, attached := true })

/-- Mark every retained link detached on loss. -/
private def onLossLinks (links : List LinkEntry) : List LinkEntry :=
  links.map (fun entry => { entry with attached := false })

/-- The bounded exponential backoff delay in milliseconds for the consecutive failure
count `failures`: 100, 200, 400, 800, then capped at 1000. -/
private def backoffDelayMs (failures : Nat) : Nat :=
  if failures == 0 then 100
  else if failures >= 5 then 1000
  else 100 * 2 ^ (failures - 1)

private def nanosPerMilli : Nat := 1000000

/-- Insert one entry, keeping the list sorted by `(epoch, deliveryId)` and stable on ties. -/
private def insertEntry (entry : AccountingEntry) :
    List AccountingEntry → List AccountingEntry
  | [] => [entry]
  | head :: tail =>
      if entry.epoch < head.epoch ||
          (entry.epoch == head.epoch && entry.deliveryId < head.deliveryId)
      then entry :: head :: tail
      else head :: insertEntry entry tail

/-- Sort accounting entries by `(epoch, deliveryId)`. -/
private def sortEntries : List AccountingEntry → List AccountingEntry
  | [] => []
  | head :: tail => insertEntry head (sortEntries tail)

private def sameSettledKey (first second : AccountingEntry) : Bool :=
  first.epoch == second.epoch && first.deliveryId == second.deliveryId &&
    first.deliveryTag == second.deliveryTag

private def addSettled (entries : List AccountingEntry) (entry : AccountingEntry) :
    List AccountingEntry :=
  if entries.any (fun existing => sameSettledKey existing entry) then entries
  else entry :: entries

/-- Merge settled entries idempotently by `(epoch, deliveryId, deliveryTag)`. -/
private def mergeSettled (existing incoming : List AccountingEntry) :
    List AccountingEntry :=
  sortEntries (incoming.foldl (fun acc entry => addSettled acc entry) existing)

/-- The supervisor ledger accumulated across connection epochs. -/
private structure Ledger where
  epoch : Nat
  settled : List AccountingEntry
  outstanding : List AccountingEntry
  receivedUnsettled : List AccountingEntry
  linkDetached : List AccountingEntry
  detachedEpochs : List Nat

/-- Absorb one client accounting report: merge its settled entries and take its current
epoch outstanding and received-unsettled entries. -/
private def absorbClientAccounting (ledger : Ledger)
    (accounting : AmqpLeanIn.Client.Accounting) : Ledger :=
  { ledger with
      settled := mergeSettled ledger.settled accounting.settled
      outstanding := sortEntries accounting.outstanding
      receivedUnsettled := sortEntries accounting.receivedUnsettled }

/-- Apply the on-loss policy to a ledger: move the lost epoch's unsettled entries into
`linkDetached` with their origin epoch and tags, leave `settled` unchanged, and record
the detached epoch. -/
private def onLoss (ledger : Ledger) (epoch : Nat) : Ledger :=
  let moved := ledger.outstanding ++ ledger.receivedUnsettled
  { ledger with
      outstanding := []
      receivedUnsettled := []
      linkDetached := sortEntries (ledger.linkDetached ++ moved)
      detachedEpochs :=
        if ledger.detachedEpochs.contains epoch then ledger.detachedEpochs
        else epoch :: ledger.detachedEpochs }

private def snapshot (ledger : Ledger) : Accounting :=
  { epoch := ledger.epoch
    settled := sortEntries ledger.settled
    outstanding := sortEntries ledger.outstanding
    receivedUnsettled := sortEntries ledger.receivedUnsettled
    linkDetached := sortEntries ledger.linkDetached }

/-! ## Commands, events, and shared control -/

/-- What a public caller asks the owner-lane root to do. -/
private inductive Command where
  | send (message : Message) (reply : LeanIn.Task.Join (Except Error Nat))
  | sendOutcome (message : Message) (reply : LeanIn.Task.Join (Except Error SendOutcome))
  | receive (reply : LeanIn.Task.Join (Except Error Received))
  | receiveDeferred (reply : LeanIn.Task.Join (Except Error Delivery))
  | settle (delivery : Delivery) (decision : AmqpLeanIn.Client.SettlementDecision)
      (reply : LeanIn.Task.Join (Except Error Unit))
  | accounting (reply : LeanIn.Task.Join (Except Error Accounting))
  | linkDetached (delivery : Delivery) (reply : LeanIn.Task.Join (Except Error Bool))
  | drainReceiver (reply : LeanIn.Task.Join (Except Error Unit))
  | close (reply : LeanIn.Task.Join (Except Error Accounting))

/-- What the root observes, in arrival order. -/
private inductive Event where
  | command (cmd : Command)
  | timerFired (token : Nat)
  | pumpDone (generation : Nat) (result : Except AmqpLeanIn.Client.Error AmqpLeanIn.Client.Delivery)

private structure ControlState where
  events : List Event := []
  waiter : Option (LeanIn.Task.Join Unit) := none
  terminal : Option (Except Error Accounting) := none

private inductive ControlKey where
  | key

private structure ControlImpl where
  mutex : Std.Mutex ControlState
  push : LeanIn.Task.Item → BaseIO Unit

private def Control : Type := ControlKey → ControlImpl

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
  | .settle _ _ reply, e => resolveJoinIO push reply (.error e)
  | .accounting reply, e => resolveJoinIO push reply (.error e)
  | .linkDetached _ reply, e => resolveJoinIO push reply (.error e)
  | .drainReceiver reply, e => resolveJoinIO push reply (.error e)
  | .close reply, e => resolveJoinIO push reply (.error e)

private def resolveCommandTerminalIO (push : LeanIn.Task.Item → BaseIO Unit) :
    Command → Except Error Accounting → IO Unit
  | .close reply, outcome => resolveJoinIO push reply outcome
  | cmd, _ => resolveCommandFailureIO push cmd Error.closed

private def resolveEventTerminalIO (push : LeanIn.Task.Item → BaseIO Unit) :
    Event → Except Error Accounting → IO Unit
  | .command cmd, outcome => resolveCommandTerminalIO push cmd outcome
  | .timerFired _, _ => pure ()
  | .pumpDone _ _, _ => pure ()

private inductive TakeResult where
  | idle (join : LeanIn.Task.Join Unit)
  | event (ev : Event)

private def newControlImpl {cap : Nat} (e : LeanIn.Runtime.Executor cap) :
    IO Control := do
  let mutex ← Std.Mutex.new ({} : ControlState)
  let impl : ControlImpl := { mutex := mutex, push := LeanIn.Runtime.sharedPush e }
  pure (fun _ => impl)

private def enqueueImpl (control : Control) (cmd : Command) :
    IO (Option (Except Error Accounting)) := do
  let impl := controlOf control
  let (waiter?, terminal?) ← impl.mutex.atomically do
    let state ← get
    match state.terminal with
    | some outcome => pure (none, some outcome)
    | none =>
        let waiter := state.waiter
        set { state with events := state.events ++ [Event.command cmd], waiter := none }
        pure (waiter, none)
  match terminal? with
  | some outcome => pure (some outcome)
  | none =>
      match waiter? with
      | some join => do
          let _ ← LeanIn.Task.Join.resolveFirst? join impl.push ()
          pure none
      | none => pure none

private def pushEventImpl (control : Control) (ev : Event) : IO Unit := do
  let impl := controlOf control
  let waiter? ← impl.mutex.atomically do
    let state ← get
    if state.terminal.isSome then pure none
    else
      let waiter := state.waiter
      set { state with events := state.events ++ [ev], waiter := none }
      pure waiter
  match waiter? with
  | some join => do
      let _ ← LeanIn.Task.Join.resolveFirst? join impl.push ()
      pure ()
  | none => pure ()

private def takeEventImpl (control : Control) : IO TakeResult := do
  let impl := controlOf control
  let join ← LeanIn.Task.Join.new (α := Unit)
  impl.mutex.atomically do
    let state ← get
    match state.events with
    | ev :: rest =>
        set { state with events := rest, waiter := none }
        pure (.event ev)
    | [] =>
        set { state with waiter := some join }
        pure (.idle join)

private def setTerminalImpl (control : Control)
    (outcome : Except Error Accounting) : IO Unit := do
  let impl := controlOf control
  let (events, waiter?) ← impl.mutex.atomically do
    let state ← get
    let waiter := state.waiter
    set { state with terminal := some outcome, events := [], waiter := none }
    pure (state.events, waiter)
  for ev in events do
    resolveEventTerminalIO impl.push ev outcome
  match waiter? with
  | some join => do
      let _ ← LeanIn.Task.Join.resolveFirst? join impl.push ()
      pure ()
  | none => pure ()

/-! ## Root state -/

private structure RootState where
  ledger : Ledger
  links : List LinkEntry
  attached : Option (AmqpLeanIn.Client.Client × Nat)
  retainedFailure : Option AmqpLeanIn.Client.Error
  failures : Nat
  timer : Option (Nat × Nat)
  timerGen : Nat
  pendingSends : List (Message × LeanIn.Task.Join (Except Error Nat))
  pendingSendOutcomes : List (Message × LeanIn.Task.Join (Except Error SendOutcome))
  pendingReceives : List (LeanIn.Task.Join (Except Error Received))
  pendingDeferred : List (LeanIn.Task.Join (Except Error Delivery))
  receivedQueue : List Received
  deferredQueue : List Delivery
  pumpGen : Nat
  pumpInFlight : Bool
  closing : Bool := false
  drainRequested : Bool := false

private def initialRootState (client : AmqpLeanIn.Client.Client)
    (senderOnly : Bool) : RootState :=
  { ledger :=
      { epoch := 1, settled := [], outstanding := [], receivedUnsettled := [],
        linkDetached := [], detachedEpochs := [] }
    links := reattach senderOnly 1
    attached := some (client, 1)
    retainedFailure := none
    failures := 0
    timer := none
    timerGen := 0
    pendingSends := []
    pendingSendOutcomes := []
    pendingReceives := []
    pendingDeferred := []
    receivedQueue := []
    deferredQueue := []
    pumpGen := 0
    pumpInFlight := false
    drainRequested := false }

private structure Root where
  control : Control
  state : IO.Ref RootState
  origin : IO.Ref Unit
  clock : LeanIn.Runtime.HarnessClock
  opts : Options
  addr : Std.Net.SocketAddress
  host : String

/-! ## Pinned helpers -/

private def liftPinnedIO {α : Type} (act : IO α) : LeanIn.Runtime.Pinned α :=
  LeanIn.Runtime.PinnedConn.liftIO act

private def getState (root : Root) : LeanIn.Runtime.Pinned RootState :=
  liftPinnedIO root.state.get

private def setState (root : Root) (state : RootState) : LeanIn.Runtime.Pinned Unit :=
  liftPinnedIO (root.state.set state)

private def rootPush (root : Root) : LeanIn.Task.Item → BaseIO Unit :=
  (controlOf root.control).push

private def resolveRoot {α : Type} (root : Root) (join : LeanIn.Task.Join α)
    (value : α) : LeanIn.Runtime.Pinned Unit :=
  liftPinnedIO (resolveJoinIO (rootPush root) join value)

private def awaitClientResult {α : Type}
    (action : LeanIn.Task.EAsync AmqpLeanIn.Client.Error α) :
    LeanIn.Runtime.Pinned (Except AmqpLeanIn.Client.Error α) :=
  LeanIn.Runtime.Pinned.awaitTask action

private def awaitWake (join : LeanIn.Task.Join Unit) : LeanIn.Runtime.Pinned Unit :=
  LeanIn.Runtime.Pinned.awaitTask
    ⟨fun k ctx => LeanIn.Task.Join.onReady join ctx k⟩

private def isTransient (error : AmqpLeanIn.Client.Error) : Bool :=
  match error with
  | .transport _ => true
  | .closed => true
  | .authentication _ _ => false
  | .config => false
  | .protocol _ _ _ => false

private def illegalStateCondition : String :=
  SpecAMQP.Client.Session.illegalStateCondition

private def replyProtocolError {α : Type} (root : Root)
    (reply : LeanIn.Task.Join (Except Error α)) (message : String) :
    LeanIn.Runtime.Pinned Unit :=
  resolveRoot root reply (.error (.client (.protocol illegalStateCondition "illegalState" message)))

private def clientOptionsFor (clock : LeanIn.Runtime.HarnessClock) (opts : Options)
    (epoch : Nat) : AmqpLeanIn.Client.Options :=
  { clock := LeanIn.Runtime.HarnessClock.clock clock
    caFile := opts.caFile
    sasl := opts.sasl
    receiveMode := .deferred
    epoch := epoch
    writeBatchBytes := opts.writeBatchBytes
    receiverCreditWindow := opts.receiverCreditWindow
    closeNotify := opts.closeNotify
    openHostname := opts.openHostname
    senderSource := opts.senderSource
    senderTarget := opts.senderTarget
    receiverSource := opts.receiverSource
    receiverTarget := opts.receiverTarget
    senderOnly := opts.senderOnly }

/-! ## Episode pump, loss, recovery, terminal -/

private def pumpArm (control : Control) (generation : Nat)
    (client : AmqpLeanIn.Client.Client) : LeanIn.Runtime.Pinned Unit :=
  LeanIn.Runtime.Pinned.handle
    (do
      let res ← LeanIn.Runtime.Pinned.awaitTask
        (AmqpLeanIn.Client.receiveDeferred client)
      liftPinnedIO (pushEventImpl control (.pumpDone generation res)))
    (fun ioErr => do
      let res : Except AmqpLeanIn.Client.Error AmqpLeanIn.Client.Delivery :=
        .error (.transport (.net (.io (toString ioErr))))
      liftPinnedIO (pushEventImpl control (.pumpDone generation res)))

private def spawnPump (root : Root) (client : AmqpLeanIn.Client.Client) :
    LeanIn.Runtime.Pinned Unit := do
  let state ← getState root
  let generation := state.pumpGen + 1
  setState root { state with pumpGen := generation, pumpInFlight := true }
  let _ ← LeanIn.Runtime.Pinned.spawn (pumpArm root.control generation client)
  pure ()

private def scheduleBackoff (root : Root) (state : RootState) :
    LeanIn.Runtime.Pinned Unit := do
  let failures := state.failures + 1
  let delayMs := backoffDelayMs failures
  let token := state.timerGen + 1
  let now ← liftPinnedIO (LeanIn.Runtime.HarnessClock.now root.clock)
  let instant := now + delayMs * nanosPerMilli
  let control := root.control
  let fire : IO Unit := pushEventImpl control (.timerFired token)
  let timerId ← liftPinnedIO (LeanIn.Runtime.HarnessClock.scheduleId root.clock instant fire)
  setState root { state with
    failures := failures
    timer := some (timerId, token)
    timerGen := token }

private def handleLoss (root : Root) (client : AmqpLeanIn.Client.Client) (epoch : Nat) :
    LeanIn.Runtime.Pinned Unit := do
  let acctRes ← awaitClientResult (AmqpLeanIn.Client.accounting client)
  let closeRes ← awaitClientResult (AmqpLeanIn.Client.close client)
  let state ← getState root
  let base :=
    match acctRes with
    | .ok accounting => absorbClientAccounting state.ledger accounting
    | .error _ => state.ledger
  let ledgerClosed :=
    match closeRes with
    | .ok accounting =>
        { base with settled := mergeSettled base.settled accounting.settled }
    | .error _ => base
  let ledger := onLoss ledgerClosed epoch
  let links := onLossLinks state.links
  let next := { state with
    ledger := ledger
    links := links
    attached := none
    pumpGen := state.pumpGen + 1
    pumpInFlight := false }
  setState root next
  scheduleBackoff root next

private def handleTerminal (root : Root) (error : AmqpLeanIn.Client.Error) :
    LeanIn.Runtime.Pinned Unit := do
  let state ← getState root
  let failure :=
    match state.retainedFailure with
    | some existing => existing
    | none => error
  match state.timer with
  | some (timerId, _) =>
      liftPinnedIO (LeanIn.Runtime.HarnessClock.cancelTimer root.clock timerId)
  | none => pure ()
  let pendingSends := state.pendingSends
  let pendingSendOutcomes := state.pendingSendOutcomes
  let pendingReceives := state.pendingReceives
  let pendingDeferred := state.pendingDeferred
  setState root { state with
    retainedFailure := some failure
    timer := none
    pendingSends := []
    pendingSendOutcomes := []
    pendingReceives := []
    pendingDeferred := []
    pumpGen := state.pumpGen + 1
    pumpInFlight := false }
  for (_, join) in pendingSends do
    resolveRoot root join (.error (.client failure))
  for (_, join) in pendingSendOutcomes do
    resolveRoot root join (.error (.client failure))
  for join in pendingReceives do
    resolveRoot root join (.error (.client failure))
  for join in pendingDeferred do
    resolveRoot root join (.error (.client failure))

private partial def servicePendingSends (root : Root) : LeanIn.Runtime.Pinned Unit := do
  let state ← getState root
  match state.pendingSends with
  | [] => pure ()
  | (message, reply) :: rest =>
      match state.attached, state.retainedFailure with
      | some (client, _), none =>
          setState root { state with pendingSends := rest }
          let res ← awaitClientResult (AmqpLeanIn.Client.send client message)
          match res with
          | .ok deliveryId =>
              resolveRoot root reply (.ok deliveryId)
              servicePendingSends root
          | .error error =>
              resolveRoot root reply (.error (.client error))
              handleTerminal root error
      | _, _ => pure ()

private partial def servicePendingSendOutcomes (root : Root) : LeanIn.Runtime.Pinned Unit := do
  let state ← getState root
  match state.pendingSendOutcomes with
  | [] => pure ()
  | (message, reply) :: rest =>
      match state.attached, state.retainedFailure with
      | some (client, _), none =>
          setState root { state with pendingSendOutcomes := rest }
          let res ← awaitClientResult (AmqpLeanIn.Client.sendOutcome client message)
          match res with
          | .ok outcome =>
              resolveRoot root reply (.ok outcome)
              servicePendingSendOutcomes root
          | .error error =>
              resolveRoot root reply (.error (.client error))
              handleTerminal root error
      | _, _ => pure ()

/-- On an attached epoch, issue the retained drain intent before any deferred delivery is
pumped. A drain failure follows the existing recovery policy: a transient failure loses the
epoch and backs off, a terminal failure is retained; either way no undrained epoch pumps. -/
private def attachDrain (root : Root) (client : AmqpLeanIn.Client.Client) :
    LeanIn.Runtime.Pinned Bool := do
  let state ← getState root
  if !state.drainRequested then pure true
  else
    let res ← awaitClientResult (AmqpLeanIn.Client.drainReceiver client)
    match res with
    | .ok () => pure true
    | .error error =>
        if isTransient error then do
          let current ← getState root
          match current.attached with
          | some (_, epoch) => handleLoss root client epoch
          | none => pure ()
          pure false
        else do
          handleTerminal root error
          pure false

/-- Finish publishing an attached epoch: issue any retained drain, service pending sends,
and start the deferred pump only when the epoch remains attached and healthy. -/
private def publishAttached (root : Root) : LeanIn.Runtime.Pinned Unit := do
  let state ← getState root
  match state.attached with
  | some (client, _) =>
      let drained ← attachDrain root client
      if drained then do
        servicePendingSends root
        servicePendingSendOutcomes root
        let after ← getState root
        match after.attached, after.retainedFailure with
        | some (client2, _), none => spawnPump root client2
        | _, _ => pure ()
      else pure ()
  | none => pure ()

private def attemptConnect {cap : Nat} (e : LeanIn.Runtime.Executor cap)
    (root : Root) : LeanIn.Runtime.Pinned Unit := do
  let state ← getState root
  let nextEpoch := state.ledger.epoch + 1
  let res ← awaitClientResult
    (AmqpLeanIn.Client.connect e root.addr root.host
      (clientOptionsFor root.clock root.opts nextEpoch))
  match res with
  | .ok client =>
      let current ← getState root
      let ledger := { current.ledger with epoch := nextEpoch }
      setState root { current with
        attached := some (client, nextEpoch)
        ledger := ledger
        links := reattach root.opts.senderOnly nextEpoch
        failures := 0
        timer := none
        pumpInFlight := false }
      publishAttached root
  | .error error =>
      if isTransient error then do
        let current ← getState root
        scheduleBackoff root current
      else
        handleTerminal root error

private def handleTimerFired {cap : Nat} (e : LeanIn.Runtime.Executor cap)
    (root : Root) (token : Nat) : LeanIn.Runtime.Pinned Unit := do
  let state ← getState root
  match state.timer with
  | some (_, currentToken) =>
      if currentToken == token && state.retainedFailure.isNone && !state.closing then do
        setState root { state with timer := none }
        attemptConnect e root
      else pure ()
  | none => pure ()

/-! ## Command handling -/

private def performSend (root : Root) (client : AmqpLeanIn.Client.Client)
    (message : Message) (reply : LeanIn.Task.Join (Except Error Nat)) :
    LeanIn.Runtime.Pinned Unit := do
  let res ← awaitClientResult (AmqpLeanIn.Client.send client message)
  match res with
  | .ok deliveryId => resolveRoot root reply (.ok deliveryId)
  | .error error =>
      resolveRoot root reply (.error (.client error))
      handleTerminal root error

private def performSendOutcome (root : Root) (client : AmqpLeanIn.Client.Client)
    (message : Message) (reply : LeanIn.Task.Join (Except Error SendOutcome)) :
    LeanIn.Runtime.Pinned Unit := do
  let res ← awaitClientResult (AmqpLeanIn.Client.sendOutcome client message)
  match res with
  | .ok outcome => resolveRoot root reply (.ok outcome)
  | .error error =>
      resolveRoot root reply (.error (.client error))
      handleTerminal root error

private def settleAction (client : AmqpLeanIn.Client.Client)
    (delivery : AmqpLeanIn.Client.Delivery)
    (decision : AmqpLeanIn.Client.SettlementDecision) :
    LeanIn.Task.EAsync AmqpLeanIn.Client.Error Unit :=
  match decision with
  | .accept => AmqpLeanIn.Client.accept client delivery
  | .release => AmqpLeanIn.Client.release client delivery
  | .reject => AmqpLeanIn.Client.reject client delivery
  | .rejectWithError condition description =>
      AmqpLeanIn.Client.rejectWithError client delivery condition description

private def handleAutoDelivery (root : Root) (client : AmqpLeanIn.Client.Client)
    (epoch : Nat) (clientDelivery : AmqpLeanIn.Client.Delivery) :
    LeanIn.Runtime.Pinned Unit := do
  let res ← awaitClientResult (AmqpLeanIn.Client.accept client clientDelivery)
  match res with
  | .ok () =>
      let received : Received :=
        { message := AmqpLeanIn.Client.Delivery.message clientDelivery
          deliveryId := AmqpLeanIn.Client.Delivery.deliveryId clientDelivery
          deliveryTag := AmqpLeanIn.Client.Delivery.deliveryTag clientDelivery
          epoch := AmqpLeanIn.Client.Delivery.epoch clientDelivery }
      let current ← getState root
      match current.pendingReceives with
      | join :: rest =>
          setState root { current with
            pendingReceives := rest
            pumpInFlight := false }
          resolveRoot root join (.ok received)
      | [] =>
          setState root { current with
            receivedQueue := current.receivedQueue ++ [received]
            pumpInFlight := false }
      spawnPump root client
  | .error error =>
      let current ← getState root
      setState root { current with pumpInFlight := false }
      if isTransient error then handleLoss root client epoch
      else handleTerminal root error

private def handleDeferredDelivery (root : Root) (client : AmqpLeanIn.Client.Client)
    (clientDelivery : AmqpLeanIn.Client.Delivery) : LeanIn.Runtime.Pinned Unit := do
  let delivery : Delivery := fun _ =>
    { message := AmqpLeanIn.Client.Delivery.message clientDelivery
      deliveryId := AmqpLeanIn.Client.Delivery.deliveryId clientDelivery
      deliveryTag := AmqpLeanIn.Client.Delivery.deliveryTag clientDelivery
      epoch := AmqpLeanIn.Client.Delivery.epoch clientDelivery
      originDelivery := clientDelivery
      originClient := client
      originRoot := root.origin }
  let current ← getState root
  match current.pendingDeferred with
  | join :: rest =>
      setState root { current with
        pendingDeferred := rest
        pumpInFlight := false }
      resolveRoot root join (.ok delivery)
  | [] =>
      setState root { current with
        deferredQueue := current.deferredQueue ++ [delivery]
        pumpInFlight := false }
  spawnPump root client

private def handlePumpDone (root : Root) (generation : Nat)
    (res : Except AmqpLeanIn.Client.Error AmqpLeanIn.Client.Delivery) :
    LeanIn.Runtime.Pinned Unit := do
  let state ← getState root
  if generation != state.pumpGen || !state.pumpInFlight ||
      state.retainedFailure.isSome || state.closing then
    pure ()
  else
    match state.attached with
    | none => pure ()
    | some (client, epoch) =>
        match res with
        | .error error =>
            setState root { state with pumpInFlight := false }
            if isTransient error then handleLoss root client epoch
            else handleTerminal root error
        | .ok clientDelivery =>
            match root.opts.receiveMode with
            | .autoSettle => handleAutoDelivery root client epoch clientDelivery
            | .deferred => handleDeferredDelivery root client clientDelivery

private def closeClientLedger (state : RootState) :
    LeanIn.Runtime.Pinned (Option AmqpLeanIn.Client.Error × Ledger) := do
  match state.attached with
  | none => pure (state.retainedFailure, state.ledger)
  | some (client, _) =>
      let res ← awaitClientResult (AmqpLeanIn.Client.close client)
      match res with
      | .ok accounting =>
          pure (state.retainedFailure, absorbClientAccounting state.ledger accounting)
      | .error error =>
          let failure :=
            match state.retainedFailure with
            | some existing => some existing
            | none => some error
          let acctRes ← awaitClientResult (AmqpLeanIn.Client.accounting client)
          match acctRes with
          | .ok accounting =>
              pure (failure,
                { state.ledger with
                    settled := mergeSettled state.ledger.settled accounting.settled })
          | .error _ => pure (failure, state.ledger)

private def handleClose (root : Root)
    (reply : LeanIn.Task.Join (Except Error Accounting)) :
    LeanIn.Runtime.Pinned Unit := do
  let state ← getState root
  match state.timer with
  | some (timerId, _) =>
      liftPinnedIO (LeanIn.Runtime.HarnessClock.cancelTimer root.clock timerId)
  | none => pure ()
  let pendingSends := state.pendingSends
  let pendingSendOutcomes := state.pendingSendOutcomes
  let pendingReceives := state.pendingReceives
  let pendingDeferred := state.pendingDeferred
  let (failure?, ledger) ← closeClientLedger state
  let outcome : Except Error Accounting :=
    match failure? with
    | some error => .error (.client error)
    | none => .ok (snapshot ledger)
  setState root { state with
    closing := true
    timer := none
    attached := none
    ledger := ledger
    pumpGen := state.pumpGen + 1
    pumpInFlight := false
    pendingSends := []
    pendingSendOutcomes := []
    pendingReceives := []
    pendingDeferred := [] }
  for (_, join) in pendingSends do
    resolveRoot root join (.error Error.closed)
  for (_, join) in pendingSendOutcomes do
    resolveRoot root join (.error Error.closed)
  for join in pendingReceives do
    resolveRoot root join (.error Error.closed)
  for join in pendingDeferred do
    resolveRoot root join (.error Error.closed)
  resolveRoot root reply outcome
  liftPinnedIO (setTerminalImpl root.control outcome)

private def handleCommand (root : Root) : Command → LeanIn.Runtime.Pinned Bool
  | .send message reply => do
      let state ← getState root
      match state.retainedFailure with
      | some failure =>
          resolveRoot root reply (.error (.client failure))
          pure false
      | none =>
          match state.attached with
          | some (client, _) =>
              performSend root client message reply
              pure false
          | none =>
              setState root { state with
                pendingSends := state.pendingSends ++ [(message, reply)] }
              pure false
  | .sendOutcome message reply => do
      let state ← getState root
      match state.retainedFailure with
      | some failure =>
          resolveRoot root reply (.error (.client failure))
          pure false
      | none =>
          match state.attached with
          | some (client, _) =>
              performSendOutcome root client message reply
              pure false
          | none =>
              setState root { state with
                pendingSendOutcomes := state.pendingSendOutcomes ++ [(message, reply)] }
              pure false
  | .receive reply => do
      if root.opts.receiveMode != .autoSettle then
        replyProtocolError root reply
          "this supervisor supports only auto-settling receive when configured for auto settlement, and this supervisor posts inbound deliveries unsettled"
        pure false
      else do
        let state ← getState root
        match state.retainedFailure with
        | some failure =>
            resolveRoot root reply (.error (.client failure))
            pure false
        | none =>
            match state.receivedQueue with
            | received :: rest =>
                setState root { state with receivedQueue := rest }
                resolveRoot root reply (.ok received)
                pure false
            | [] =>
                setState root { state with
                  pendingReceives := state.pendingReceives ++ [reply] }
                pure false
  | .receiveDeferred reply => do
      if root.opts.receiveMode != .deferred then
        replyProtocolError root reply
          "this supervisor settles inbound deliveries as receive reports them, so it has no unsettled delivery to hand out"
        pure false
      else do
        let state ← getState root
        match state.retainedFailure with
        | some failure =>
            resolveRoot root reply (.error (.client failure))
            pure false
        | none =>
            match state.deferredQueue with
            | delivery :: rest =>
                setState root { state with deferredQueue := rest }
                resolveRoot root reply (.ok delivery)
                pure false
            | [] =>
                setState root { state with
                  pendingDeferred := state.pendingDeferred ++ [reply] }
                pure false
  | .settle delivery decision reply => do
      let state ← getState root
      let detail := delivery DeliveryKey.key
      let same ← liftPinnedIO (ST.Ref.ptrEq detail.originRoot root.origin)
      if !same then
        resolveRoot root reply (.error .foreignDelivery)
        pure false
      else if state.ledger.detachedEpochs.contains detail.epoch then
        resolveRoot root reply (.error (.linkDetached detail.epoch))
        pure false
      else
        match state.retainedFailure with
        | some failure =>
            resolveRoot root reply (.error (.client failure))
            pure false
        | none =>
            match state.attached with
            | some _ =>
                let res ← awaitClientResult
                  (settleAction detail.originClient detail.originDelivery decision)
                match res with
                | .ok () => resolveRoot root reply (.ok ())
                | .error error => resolveRoot root reply (.error (.client error))
                pure false
            | none =>
                resolveRoot root reply (.error (.linkDetached detail.epoch))
                pure false
  | .accounting reply => do
      let state ← getState root
      match state.retainedFailure with
      | some _ =>
          resolveRoot root reply (.ok (snapshot state.ledger))
          pure false
      | none =>
          match state.attached with
          | some (client, _) =>
              let res ← awaitClientResult (AmqpLeanIn.Client.accounting client)
              match res with
              | .ok accounting =>
                  let current ← getState root
                  let ledger := absorbClientAccounting current.ledger accounting
                  setState root { current with ledger := ledger }
                  resolveRoot root reply (.ok (snapshot ledger))
              | .error error =>
                  resolveRoot root reply (.error (.client error))
              pure false
          | none =>
              resolveRoot root reply (.ok (snapshot state.ledger))
              pure false
  | .linkDetached delivery reply => do
      let state ← getState root
      let detail := delivery DeliveryKey.key
      let same ← liftPinnedIO (ST.Ref.ptrEq detail.originRoot root.origin)
      if !same then
        resolveRoot root reply (.error .foreignDelivery)
      else
        resolveRoot root reply (.ok (state.ledger.detachedEpochs.contains detail.epoch))
      pure false
  | .drainReceiver reply => do
      let state ← getState root
      match state.retainedFailure with
      | some failure =>
          resolveRoot root reply (.error (.client failure))
          pure false
      | none =>
          if state.closing then
            resolveRoot root reply (.error Error.closed)
            pure false
          else
            setState root { state with drainRequested := true }
            match state.attached with
            | some (client, _) =>
                let res ← awaitClientResult (AmqpLeanIn.Client.drainReceiver client)
                match res with
                | .ok () => resolveRoot root reply (.ok ())
                | .error error => resolveRoot root reply (.error (.client error))
                pure false
            | none =>
                resolveRoot root reply (.ok ())
                pure false
  | .close reply => do
      handleClose root reply
      pure true

private def processEvent {cap : Nat} (e : LeanIn.Runtime.Executor cap) (root : Root) :
    Event → LeanIn.Runtime.Pinned Bool
  | .timerFired token => do
      handleTimerFired e root token
      pure false
  | .pumpDone generation res => do
      handlePumpDone root generation res
      pure false
  | .command cmd => handleCommand root cmd

private partial def rootLoop {cap : Nat} (e : LeanIn.Runtime.Executor cap)
    (root : Root) : LeanIn.Runtime.Pinned Unit := do
  let take ← liftPinnedIO (takeEventImpl root.control)
  match take with
  | .idle join =>
      awaitWake join
      rootLoop e root
  | .event ev =>
      let stop ← processEvent e root ev
      if stop then pure () else rootLoop e root

private def rootBody {cap : Nat} (e : LeanIn.Runtime.Executor cap) (root : Root) :
    LeanIn.Runtime.Pinned Unit :=
  LeanIn.Runtime.Pinned.handle
    (do
      let state ← getState root
      match state.attached with
      | some (client, _) =>
          let drained ← attachDrain root client
          if drained then spawnPump root client else pure ()
      | none => pure ()
      rootLoop e root)
    (fun ioErr => do
      let error : AmqpLeanIn.Client.Error := .transport (.net (.io (toString ioErr)))
      liftPinnedIO (setTerminalImpl root.control (.error (.client error)))
      pure ())

/-! ## Public handle and operations -/

private inductive SupervisorKey where
  | key

private structure SupervisorImpl where
  control : Control

/-- A supervisor handle. The public type is a function from a key this module alone can
produce, so no caller can construct or inspect one; operations are the only access. -/
def Supervisor : Type := SupervisorKey → SupervisorImpl

private def supervisorControl (supervisor : Supervisor) : Control :=
  (supervisor SupervisorKey.key).control

private def ioE {α : Type} (act : IO α) : LeanIn.Task.EAsync Error α :=
  ⟨fun k ctx => do
    let result : Except Error α ←
      try pure (.ok (← act))
      catch e => pure (.error (.client (.transport (.net (.io (toString e))))))
    k result ctx⟩

private def awaitReply {α : Type} (join : LeanIn.Task.Join (Except Error α)) :
    LeanIn.Task.EAsync Error α :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady join ctx k⟩

private def submitOpen {α : Type} (control : Control)
    (make : LeanIn.Task.Join (Except Error α) → Command) :
    LeanIn.Task.EAsync Error α := do
  let reply ← ioE (LeanIn.Task.Join.new (α := Except Error α))
  let terminal? ← ioE (enqueueImpl control (make reply))
  match terminal? with
  | some _ => throw Error.closed
  | none => awaitReply reply

private def submitDrainReceiver (control : Control) :
    LeanIn.Task.EAsync Error Unit := do
  let reply ← ioE (LeanIn.Task.Join.new (α := Except Error Unit))
  let terminal? ← ioE (enqueueImpl control (.drainReceiver reply))
  match terminal? with
  | some outcome =>
      match outcome with
      | .ok _ => throw Error.closed
      | .error error => throw error
  | none => awaitReply reply

private def submitClose (control : Control) :
    LeanIn.Task.EAsync Error Accounting := do
  let reply ← ioE (LeanIn.Task.Join.new (α := Except Error Accounting))
  let terminal? ← ioE (enqueueImpl control (.close reply))
  match terminal? with
  | some outcome =>
      match outcome with
      | .ok accounting => pure accounting
      | .error error => throw error
  | none => awaitReply reply

/-- Connect to `addr`, verify the peer certificate for `host`, complete the first AMQP
handshake as epoch 1, and start the supervisor root. Called from an owner-lane step of
`e`. Any initial connect failure returns the typed error and no supervisor. -/
def connect {cap : Nat} (e : LeanIn.Runtime.Executor cap)
    (addr : Std.Net.SocketAddress) (host : String) (opts : Options) :
    LeanIn.Task.EAsync Error Supervisor := do
  let first : LeanIn.Task.EAsync AmqpLeanIn.Client.Error AmqpLeanIn.Client.Client :=
    AmqpLeanIn.Client.connect e addr host (clientOptionsFor opts.clock opts 1)
  let res ← LeanIn.Task.EAsync.ofAsync first
  match res with
  | .error error => throw (.client error)
  | .ok client => do
      let control ← ioE (newControlImpl e)
      let stateRef ← ioE (IO.mkRef (initialRootState client opts.senderOnly))
      let origin ← ioE (IO.mkRef ())
      let root : Root :=
        { control := control, state := stateRef, origin := origin,
          clock := opts.clock, opts := opts, addr := addr, host := host }
      let startRes ← LeanIn.Task.EAsync.ofAsync
        (LeanIn.Runtime.Pinned.startOn e 0 (rootBody e root))
      match startRes with
      | .error _ =>
          throw (.client (.transport (.net
            (.io "connect requires an owner-lane step of the executor"))))
      | .ok _ => pure ()
      pure (fun _ => ({ control := control } : SupervisorImpl))

/-- Send one message on the current attached epoch, or wait for the next attachment while
reconnecting. A send accepted on a previous epoch is not replayed. -/
def send (supervisor : Supervisor) (message : Message) :
    LeanIn.Task.EAsync Error Nat :=
  submitOpen (supervisorControl supervisor) (fun reply => .send message reply)

/-- Send one message on the current attached epoch, or wait for the next attachment while
reconnecting, and report the transfer's classified outcome. An unsent queued message is
sent on the new epoch; a transfer already written on a lost epoch resolves `.unknown` and
is never replayed. -/
def sendOutcome (supervisor : Supervisor) (message : Message) :
    LeanIn.Task.EAsync Error SendOutcome :=
  submitOpen (supervisorControl supervisor) (fun reply => .sendOutcome message reply)

/-- Wait for one message on the receiver link on an auto-settling supervisor. In
sender-only mode no receiver link exists, so the pending wait resolves only with the
existing connection failure or close. -/
def receive (supervisor : Supervisor) :
    LeanIn.Task.EAsync Error Received :=
  submitOpen (supervisorControl supervisor) (fun reply => .receive reply)

/-- Wait for one unsettled delivery on a deferred-mode supervisor. In sender-only mode no
delivery can arrive, so the pending wait resolves only with the existing connection
failure or close. -/
def receiveDeferred (supervisor : Supervisor) :
    LeanIn.Task.EAsync Error Delivery :=
  submitOpen (supervisorControl supervisor) (fun reply => .receiveDeferred reply)

/-- Report a deferred delivery accepted on its origin client and epoch. -/
def accept (supervisor : Supervisor) (delivery : Delivery) :
    LeanIn.Task.EAsync Error Unit :=
  submitOpen (supervisorControl supervisor)
    (fun reply => .settle delivery .accept reply)

/-- Report a deferred delivery released on its origin client and epoch. -/
def release (supervisor : Supervisor) (delivery : Delivery) :
    LeanIn.Task.EAsync Error Unit :=
  submitOpen (supervisorControl supervisor)
    (fun reply => .settle delivery .release reply)

/-- Report a deferred delivery rejected on its origin client and epoch. -/
def reject (supervisor : Supervisor) (delivery : Delivery) :
    LeanIn.Task.EAsync Error Unit :=
  submitOpen (supervisorControl supervisor)
    (fun reply => .settle delivery .reject reply)

/-- Report a deferred delivery rejected with an AMQP error condition and description on
its origin client and epoch. -/
def rejectWithError (supervisor : Supervisor) (delivery : Delivery)
    (condition : String) (description : String) :
    LeanIn.Task.EAsync Error Unit :=
  submitOpen (supervisorControl supervisor)
    (fun reply => .settle delivery (.rejectWithError condition description) reply)

/-- Report the cumulative settled ledger and the current epoch's unsettled entries. -/
def accounting (supervisor : Supervisor) :
    LeanIn.Task.EAsync Error Accounting :=
  submitOpen (supervisorControl supervisor) (fun reply => .accounting reply)

/-- Report whether the delivery belongs to a lost epoch of this supervisor. -/
def linkDetached (supervisor : Supervisor) (delivery : Delivery) :
    LeanIn.Task.EAsync Error Bool :=
  submitOpen (supervisorControl supervisor)
    (fun reply => .linkDetached delivery reply)

/-- Emit the receiver Flow with the AMQP `drain` flag and no new link credit on the
current epoch, or record the intent and return immediately while reconnecting so the
replacement epoch drains as soon as it attaches. Idempotent: repeated calls resolve
`.ok` and emit no second drain Flow. On a sender-only supervisor the delegated client
drain is an idempotent no-op that emits no Flow. -/
def drainReceiver (supervisor : Supervisor) :
    LeanIn.Task.EAsync Error Unit :=
  submitDrainReceiver (supervisorControl supervisor)

/-- Close the supervisor, cancelling any pending retry timer, closing the current client,
and resolving pending operations. Idempotent; a second close returns the same outcome. -/
def close (supervisor : Supervisor) :
    LeanIn.Task.EAsync Error Accounting :=
  submitClose (supervisorControl supervisor)

end AmqpLeanIn.Supervisor
