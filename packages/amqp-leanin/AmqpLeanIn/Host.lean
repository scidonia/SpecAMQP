import LeanIn
import LeanIn.Runtime.Net
import LeanIn.Runtime.Clock
import AmqpLeanIn.Service
import AmqpLeanIn.Supervisor

/-!
# The service host

`AmqpLeanIn.Host` serves a configured list of `AmqpLeanIn.Service.Source` values.
Each source runs on its own dedicated OS thread with its own one-worker executor
and its own owner-lane `AmqpLeanIn.Supervisor` connection: the source thread
connects, runs `prepare` once on the source owner lane with the connected
supervisor handle, resolves its ready signal, and then serves inbound deliveries.
All supervisor operations for a source run on that source's owner lane; host
operations reach the source only through its bounded command mailbox, and every
reply is resolved with the caller's captured resume push so a caller parked on its
own executor driver wakes correctly.

For a default source (`Service.Source.senderOnly := false`), inbound deliveries are
received deferred with a receiver credit window of one, so a link has at most one
unsettled delivery in flight. A source configured with
`Service.Source.senderOnly := true` connects its supervisor sender-only, so no
receiver link attaches and no receiver credit is granted; the source pump's pending
`Supervisor.receiveDeferred` waits without deliveries and the source stays serving,
`Host.accounting` reports its empty accounting row, `Host.drain` posts the
supervisor's `drainReceiver` no-op and completes `.settled`, and `Host.close`
completes and returns the rows. A delivery is admitted only
after reserving a slot in the host-wide admission pool of `Options.concurrency`
slots, and the slot names one handler-pool worker. The handler pool is one
dedicated OS thread owning a `concurrency`-worker executor with carriers, per-worker
`WorkerBinding`s, and capacity-one `StreamJobOwner` mailboxes; a submitted job
carries a reply join that the worker resolves with the source's captured resume
push after running the handler inline on its carrier. A successful return carries
the handler's chosen `Service.Disposition` (`accept`, `release`, or
`reject condition description`); a typed error return, a raw exception, a worker
mailbox refusal, or a lost worker is a fault. The source owner applies the
disposition on its own lane directly through the supervisor and then releases
the slot: a returned disposition settles the delivery as chosen, while a fault
releases the delivery (or leaves it unsettled when release is refused or the
epoch is lost), never accepting and never auto-rejecting.

`Host.drain` stops admission, arms an optional per-source drain deadline timer on
each pending source's injected `HarnessClock` (no product deadline when
`Options.drainDeadline` is `none`), posts `Supervisor.drainReceiver` to every source,
and resolves `.settled` only after admitted handlers have returned and been settled.
A timer that fires resolves `.deadlineExpired` with the names of the sources that
still had admitted work; those sources' late replies are then ignored rather than
settled. `Host.close` is idempotent through one shared result cell; the first
caller bounds the drain wait, posts `Supervisor.close` to every source, joins the
source threads, seals and closes the handler mailboxes, stops the handler executor
and joins its carriers, then records the accounting rows or the first typed source
error. After close, accounting and drain report `.closed`; a repeated close returns
the stored result.

`Host.start` requires a caller running on an owner-lane step of its executor (for
example a `Runtime.runFresh` driver). Zero concurrency and duplicate source names
are refused with `.config` before any thread starts; a failing source start or
prepare rolls back already-started sources and returns `.source`. An empty source
list is accepted: the host serves no connection, accounting is empty, drain settles
immediately, and close returns an empty ledger.
-/

namespace AmqpLeanIn.Host

/-! ## Public vocabulary -/

/-- What a host operation reports instead of a diagnostic string. -/
inductive Error where
  /-- A source failed, named by its configured source name. -/
  | source (source : String) (error : AmqpLeanIn.Supervisor.Error)
  /-- The host is closing or closed. -/
  | closed
  /-- The host configuration was refused before any connection started. -/
  | config (message : String)
  /-- A host-level protocol failure not attributed to a single source. -/
  | protocol (condition : String) (reasonClass : String) (message : String)
deriving Repr, BEq

/-- What `Host.drain` reports. -/
inductive DrainOutcome where
  /-- Admitted handlers returned and settled, and every source drained its receiver. -/
  | settled
  /-- The configured drain deadline expired while the named sources still had admitted work. -/
  | deadlineExpired (sources : List String)
deriving Repr, BEq

/-- One source's accounting row, in configured source order. -/
structure SourceAccounting where
  /-- The configured source name. -/
  source : String
  /-- The source supervisor's cumulative accounting snapshot. -/
  accounting : AmqpLeanIn.Supervisor.Accounting
deriving Repr

/-! ## Internal helpers -/

private def internalError (message : String) : Error :=
  .protocol "amqp:internal-error" "internal" message

private def supIOError (err : IO.Error) : AmqpLeanIn.Supervisor.Error :=
  .client (.transport (.net (.io (toString err))))

private def ioLift {ε α : Type} (mkErr : IO.Error → ε) (act : IO α) :
    LeanIn.Task.EAsync ε α :=
  ⟨fun k ctx => do
    let r : Except ε α ←
      try pure (.ok (← act)) catch err => pure (.error (mkErr err))
    k r ctx⟩

private def ioHost {α : Type} (act : IO α) : LeanIn.Task.EAsync Error α :=
  ioLift (fun err => internalError (toString err)) act

private def ioSup {α : Type} (act : IO α) :
    LeanIn.Task.EAsync AmqpLeanIn.Supervisor.Error α :=
  ioLift supIOError act

private def awaitSup {α : Type} (join : LeanIn.Task.Join α) :
    LeanIn.Task.EAsync AmqpLeanIn.Supervisor.Error α :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady join ctx
    (fun value ctx' => k (.ok value) ctx')⟩

private def awaitHost {α : Type} (join : LeanIn.Task.Join α) :
    LeanIn.Task.EAsync Error α :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady join ctx
    (fun value ctx' => k (.ok value) ctx')⟩

private def resolveJoin {α : Type} (join : LeanIn.Task.Join α)
    (push : LeanIn.Task.Item → BaseIO Unit) (value : α) : IO Unit := do
  let _ ← LeanIn.Task.Join.resolveFirst? join push value
  pure ()

private def mapAt {α : Type} (index : Nat) (f : α → α) : List α → List α
  | [] => []
  | x :: xs =>
      match index with
      | 0 => f x :: xs
      | n + 1 => x :: mapAt n f xs

private def getAll {α : Type} (index : Nat) (default : α) : List α → α
  | [] => default
  | x :: xs =>
      match index with
      | 0 => x
      | n + 1 => getAll n default xs

private def suspendPending : List (String × Nat) → List Bool → List Bool
  | [], _ => []
  | (_, count) :: rest, flag :: flags => (flag || count > 0) :: suspendPending rest flags
  | _ :: rest, [] => true :: suspendPending rest []

private def pendingNames (admitted : List (String × Nat)) : List String :=
  admitted.filterMap fun pair =>
    if pair.2 > 0 then some pair.1 else none

private def mapEAsync {ε₁ ε₂ α : Type} (f : ε₁ → ε₂)
    (a : LeanIn.Task.EAsync ε₁ α) : LeanIn.Task.EAsync ε₂ α :=
  ⟨fun k ctx => a.step (fun r ctx' =>
    k (match r with
      | .ok v => .ok v
      | .error err => .error (f err)) ctx') ctx⟩

private def liftResolve {α : Type} (a : LeanIn.Task.EAsync IO.Error α) :
    LeanIn.Task.EAsync AmqpLeanIn.Supervisor.Error α :=
  mapEAsync supIOError a

private def captureSup {α : Type} (a : LeanIn.Task.EAsync AmqpLeanIn.Supervisor.Error α) :
    LeanIn.Task.EAsync AmqpLeanIn.Supervisor.Error (Except AmqpLeanIn.Supervisor.Error α) :=
  ⟨fun k ctx => a.step (fun r ctx' => k (.ok r) ctx') ctx⟩

private def captureClient {α : Type} (a : LeanIn.Task.EAsync AmqpLeanIn.Client.Error α) :
    LeanIn.Task.EAsync AmqpLeanIn.Supervisor.Error (Except AmqpLeanIn.Client.Error α) :=
  ⟨fun k ctx => a.step (fun r ctx' => k (.ok r) ctx') ctx⟩

/-! ## Per-source queues -/

private inductive Command where
  | accounting (reply : LeanIn.Task.Join
      (Except AmqpLeanIn.Supervisor.Error AmqpLeanIn.Supervisor.Accounting))
  | drainReceiver (reply : LeanIn.Task.Join (Except AmqpLeanIn.Supervisor.Error Unit))
  | close (reply : LeanIn.Task.Join
      (Except AmqpLeanIn.Supervisor.Error AmqpLeanIn.Supervisor.Accounting))

private inductive DeliveryEvent where
  | delivery (delivery : AmqpLeanIn.Supervisor.Delivery)
  | halt

private structure QueueState (α : Type) where
  items : List α := []
  waiter : Option (LeanIn.Task.Join Unit) := none
  closed : Bool := false

private structure Queue (α : Type) where
  mutex : Std.Mutex (QueueState α)
  push : LeanIn.Task.Item → BaseIO Unit

private inductive QTake (α : Type) where
  | item (value : α)
  | idle (join : LeanIn.Task.Join Unit)
  | closed

private inductive PushOutcome where
  | accepted (waiter : Option (LeanIn.Task.Join Unit))
  | refused

private def queueNew {α : Type} (push : LeanIn.Task.Item → BaseIO Unit) : IO (Queue α) := do
  let mutex ← Std.Mutex.new ({} : QueueState α)
  pure { mutex := mutex, push := push }

private def queuePush {α : Type} (queue : Queue α) (value : α) : IO Bool := do
  let outcome ← queue.mutex.atomically do
    let st ← get
    if st.closed then pure PushOutcome.refused
    else
      set { st with items := st.items ++ [value], waiter := none }
      pure (PushOutcome.accepted st.waiter)
  match outcome with
  | .refused => pure false
  | .accepted waiter? => do
      match waiter? with
      | some join => resolveJoin join queue.push ()
      | none => pure ()
      pure true

private def queueTake {α : Type} (queue : Queue α) : IO (QTake α) := do
  queue.mutex.atomically do
    let st ← get
    match st.items with
    | value :: rest =>
        set { st with items := rest, waiter := none }
        pure (QTake.item value)
    | [] =>
        if st.closed then pure QTake.closed
        else
          let join ← LeanIn.Task.Join.new (α := Unit)
          set { st with waiter := some join }
          pure (QTake.idle join)

private def queueClose {α : Type} (queue : Queue α) : IO (List α) := do
  let (items, waiter?) ← queue.mutex.atomically do
    let st : QueueState α ← get
    set { st with
      items := ([] : List α),
      waiter := (none : Option (LeanIn.Task.Join Unit)),
      closed := true }
    pure (st.items, st.waiter)
  match waiter? with
  | some join => resolveJoin join queue.push ()
  | none => pure ()
  pure items

/-! ## Handler jobs -/

private inductive HandlerOutcome where
  | decided (disposition : AmqpLeanIn.Service.Disposition)
  | fault

private structure Job where
  delivery : AmqpLeanIn.Supervisor.Delivery
  message : AmqpLeanIn.Client.Message
  handler : AmqpLeanIn.Service.Handler
  reply : LeanIn.Task.Join HandlerOutcome
  replyPush : LeanIn.Task.Item → BaseIO Unit

private def handlerOutcome (job : Job) : LeanIn.Task.Async HandlerOutcome :=
  ⟨fun k ctx => (job.handler job.message : LeanIn.Task.Async
      (Except AmqpLeanIn.Client.Error AmqpLeanIn.Service.Disposition)).step
    (fun r ctx' => k (match r with
      | .ok disposition => HandlerOutcome.decided disposition
      | .error _ => HandlerOutcome.fault) ctx') ctx⟩

private def runJobBody (job : Job) : LeanIn.Task.Async (Except IO.Error Unit) := do
  let outcome ← handlerOutcome job
  let _ ← LeanIn.Task.Async.ofIO (resolveJoin job.reply job.replyPush outcome)
  pure (.ok ())

private def runJob (job : Job) : LeanIn.Task.Async (Except IO.Error Unit) :=
  ⟨fun k ctx => do
    try
      (runJobBody job).step k ctx
    catch _ => do
      let _ ← resolveJoin job.reply job.replyPush HandlerOutcome.fault
      k (.ok ()) ctx⟩

/-! ## Host lock state, admission pool, and pools -/

private inductive SlotResult where
  | granted (worker : Nat)
  | parked (join : LeanIn.Task.Join Nat)
  | refused

private structure Admission where
  free : List Nat := []
  waiters : List (LeanIn.Task.Join Nat × (LeanIn.Task.Item → BaseIO Unit)) := []

private structure HostLock where
  closing : Bool := false
  closed : Bool := false
  closeCell : Option (LeanIn.Task.Join (Except Error (List SourceAccounting))) := none
  closeResult : Option (Except Error (List SourceAccounting)) := none
  draining : Bool := false
  drainGen : Nat := 0
  activeDrains : List (Nat × LeanIn.Task.Join (Except Error DrainOutcome)) := []
  drainTimers : List (Nat × LeanIn.Runtime.HarnessClock × Nat) := []
  admitted : List (String × Nat) := []
  drainReplied : List Bool := []
  suspended : List Bool := []
  closeWaiters : List (LeanIn.Task.Join Bool × (LeanIn.Task.Item → BaseIO Unit)) := []
  admission : Admission := {}

private structure PoolLock where
  shutdown : Bool := false

private structure PoolCtl where
  state : Std.Mutex PoolLock
  cv : Std.Condvar
  ready : LeanIn.Task.Join (Except IO.Error Unit)
  done : LeanIn.Task.Join (Except IO.Error Unit)

private def fireDrainExpiry (lock : Std.Mutex HostLock)
    (push : LeanIn.Task.Item → BaseIO Unit) (gen : Nat) : IO Unit := do
  let wake? ← lock.atomically do
    let s ← get
    let cells := (s.activeDrains.filter (fun entry => entry.1 == gen)).map
      (fun entry => entry.2)
    if cells.isEmpty then pure none
    else
      let pending := pendingNames s.admitted
      let timers := s.drainTimers.filter (fun entry => entry.1 == gen)
      set { s with
        activeDrains := s.activeDrains.filter (fun entry => entry.1 != gen),
        drainTimers := s.drainTimers.filter (fun entry => entry.1 != gen),
        suspended := suspendPending s.admitted s.suspended }
      pure (some (cells, pending, timers))
  match wake? with
  | none => pure ()
  | some (cells, pending, timers) =>
      for (_, clock, id) in timers do
        try LeanIn.Runtime.HarnessClock.cancelTimer clock id catch _ => pure ()
      let outcome : Except Error DrainOutcome :=
        .ok (if pending.isEmpty then .settled else .deadlineExpired pending)
      for cell in cells do
        let _ ← LeanIn.Task.Join.resolveFirst? cell push outcome
        pure ()

/-- Remove one drain generation's cells and cancel its timers, used when the drain
is refused by a source instead of completing. -/
private def cancelDrainGen (lock : Std.Mutex HostLock) (gen : Nat) : IO Unit := do
  let timers ← lock.atomically do
    let s ← get
    let timers := s.drainTimers.filter (fun entry => entry.1 == gen)
    set { s with
      activeDrains := s.activeDrains.filter (fun entry => entry.1 != gen),
      drainTimers := s.drainTimers.filter (fun entry => entry.1 != gen) }
    pure timers
  for (_, clock, id) in timers do
    try LeanIn.Runtime.HarnessClock.cancelTimer clock id catch _ => pure ()

private def drainCompleteCheck (lock : Std.Mutex HostLock)
    (push : LeanIn.Task.Item → BaseIO Unit) : IO Unit := do
  let wake? ← lock.atomically do
    let s ← get
    if s.activeDrains.isEmpty then pure none
    else if (s.admitted.all (fun pair => pair.2 == 0)) &&
        (s.drainReplied.all (fun replied => replied)) then
      let cells := (s.activeDrains.map (fun entry => entry.2))
      let timers := s.drainTimers
      set { s with activeDrains := [], drainTimers := [] }
      pure (some (cells, timers))
    else pure none
  match wake? with
  | none => pure ()
  | some (cells, timers) =>
      for (_, clock, id) in timers do
        try LeanIn.Runtime.HarnessClock.cancelTimer clock id catch _ => pure ()
      for cell in cells do
        let _ ← LeanIn.Task.Join.resolveFirst? cell push (.ok DrainOutcome.settled)
        pure ()

private def closeWaiterCheck (lock : Std.Mutex HostLock) : IO Unit := do
  let wake? ← lock.atomically do
    let s ← get
    if s.closeWaiters.isEmpty then pure none
    else if s.admitted.all (fun pair => pair.2 == 0) then
      let waiters := s.closeWaiters
      set { s with closeWaiters := [] }
      pure (some waiters)
    else pure none
  match wake? with
  | none => pure ()
  | some waiters =>
      for (join, push) in waiters do
        let _ ← LeanIn.Task.Join.resolveFirst? join push true
        pure ()

/-! ## Source shared state -/

private structure SrcShared where
  name : String
  index : Nat
  push : LeanIn.Task.Item → BaseIO Unit
  callerPush : LeanIn.Task.Item → BaseIO Unit
  lock : Std.Mutex HostLock
  deliveries : Queue DeliveryEvent
  commands : Queue Command
  supRef : IO.Ref (Option AmqpLeanIn.Supervisor.Supervisor)
  handler : AmqpLeanIn.Service.Handler
  owners : Array (LeanIn.Runtime.StreamJobOwner Job Unit)

private structure SourceCtl where
  name : String
  index : Nat
  clock : LeanIn.Runtime.HarnessClock
  ready : LeanIn.Task.Join (Except Error Unit)
  done : LeanIn.Task.Join (Except Error Unit)
  servingRef : IO.Ref Bool
  srcRef : IO.Ref (Option SrcShared)
  threadRef : IO.Ref (Option (_root_.Task (Except IO.Error Unit)))

private inductive HostKey where
  | key

private structure HostImpl where
  sources : List SourceCtl
  options : AmqpLeanIn.Service.Options
  lock : Std.Mutex HostLock
  pool : PoolCtl

/-- A host handle. The public type is a function from a key this module alone can
produce, so no caller can construct or inspect one; operations are the only access. -/
def Host : Type := HostKey → HostImpl

private def hostImpl (host : Host) : HostImpl := host HostKey.key

/-! ## Source owner lane -/

private def supOptionsFor (source : AmqpLeanIn.Service.Source)
    (options : AmqpLeanIn.Service.Options) : AmqpLeanIn.Supervisor.Options :=
  { clock := source.clock
    caFile := options.caFile.map fun path => path.toString
    receiveMode := .deferred
    writeBatchBytes := 16384
    receiverCreditWindow := some 1
    closeNotify := true
    openHostname := source.openHostname
    senderSource := source.senderSource
    senderTarget := source.senderTarget
    receiverSource := source.receiverSource
    receiverTarget := source.receiverTarget
    senderOnly := source.senderOnly }

private def readGate (src : SrcShared) :
    LeanIn.Task.EAsync AmqpLeanIn.Supervisor.Error (Bool × Bool) :=
  ioSup (src.lock.atomically do
    let s ← get
    pure (s.closing || s.draining, getAll src.index false s.suspended))

private partial def pumpLoop (src : SrcShared) :
    LeanIn.Task.EAsync AmqpLeanIn.Supervisor.Error Unit := do
  match ← ioSup src.supRef.get with
  | none => pure ()
  | some sup =>
      match ← captureSup (AmqpLeanIn.Supervisor.receiveDeferred sup) with
      | .ok delivery =>
          let _ ← ioSup (queuePush src.deliveries (.delivery delivery))
          pumpLoop src
      | .error _ =>
          let _ ← ioSup (queuePush src.deliveries .halt)
          pure ()

private def resolveCommandClosed (src : SrcShared) : Command → IO Unit
  | .accounting reply =>
      resolveJoin reply src.callerPush (.error (AmqpLeanIn.Supervisor.Error.client .closed))
  | .drainReceiver reply =>
      resolveJoin reply src.callerPush (.error (AmqpLeanIn.Supervisor.Error.client .closed))
  | .close reply =>
      resolveJoin reply src.callerPush (.error (AmqpLeanIn.Supervisor.Error.client .closed))

private def closeSourceCommandsIO (src : SrcShared) : IO Unit := do
  let items ← queueClose src.commands
  for command in items do
    resolveCommandClosed src command

private def settleCommand {α : Type} (src : SrcShared)
    (reply : LeanIn.Task.Join (Except AmqpLeanIn.Supervisor.Error α))
    (result : Except AmqpLeanIn.Supervisor.Error α) :
    LeanIn.Task.EAsync AmqpLeanIn.Supervisor.Error Unit :=
  ioSup (resolveJoin reply src.callerPush result)

private partial def commandLoop (src : SrcShared) :
    LeanIn.Task.EAsync AmqpLeanIn.Supervisor.Error Unit := do
  match ← ioSup (queueTake src.commands) with
  | .closed => pure ()
  | .idle join =>
      let _ ← awaitSup join
      commandLoop src
  | .item command =>
      match ← ioSup src.supRef.get with
      | none =>
          match command with
          | .accounting reply =>
              settleCommand src reply (.error .closed)
          | .drainReceiver reply =>
              settleCommand src reply (.error .closed)
          | .close reply =>
              settleCommand src reply (.error .closed)
      | some sup =>
          match command with
          | .accounting reply =>
              let result ← captureSup (AmqpLeanIn.Supervisor.accounting sup)
              let _ ← settleCommand src reply result
              commandLoop src
          | .drainReceiver reply =>
              let result ← captureSup (AmqpLeanIn.Supervisor.drainReceiver sup)
              let _ ← settleCommand src reply result
              commandLoop src
          | .close reply =>
              let result ← captureSup (AmqpLeanIn.Supervisor.close sup)
              let _ ← settleCommand src reply result
              pure ()

private def reserveSlot (src : SrcShared) :
    LeanIn.Task.EAsync AmqpLeanIn.Supervisor.Error SlotResult :=
  ioSup do
    let join ← LeanIn.Task.Join.new (α := Nat)
    src.lock.atomically do
      let s ← get
      if s.closing || s.draining then
        pure SlotResult.refused
      else
        match s.admission.free with
        | worker :: rest =>
            set { s with admission := { s.admission with free := rest } }
            pure (SlotResult.granted worker)
        | [] =>
            set { s with admission := { s.admission with
              waiters := s.admission.waiters ++ [(join, src.push)] } }
            pure (SlotResult.parked join)

private def releaseSlot (src : SrcShared) (worker : Nat) :
    LeanIn.Task.EAsync AmqpLeanIn.Supervisor.Error Unit := do
  let next? ← ioSup (src.lock.atomically do
    let s ← get
    match s.admission.waiters with
    | (join, push) :: rest =>
        set { s with admission := { s.admission with waiters := rest } }
        pure (some (join, push))
    | [] =>
        set { s with admission := { s.admission with
          free := s.admission.free ++ [worker] } }
        pure none)
  match next? with
  | some (join, push) => ioSup (resolveJoin join push worker)
  | none => pure ()

private def incAdmitted (src : SrcShared) :
    LeanIn.Task.EAsync AmqpLeanIn.Supervisor.Error Unit :=
  ioSup (src.lock.atomically do
    let s ← get
    set { s with admitted := mapAt src.index (fun pair => (pair.1, pair.2 + 1)) s.admitted })

private def decAdmitted (src : SrcShared) :
    LeanIn.Task.EAsync AmqpLeanIn.Supervisor.Error Unit := do
  let _ ← ioSup (src.lock.atomically do
    let s ← get
    set { s with admitted := mapAt src.index (fun pair => (pair.1, if pair.2 == 0 then 0 else pair.2 - 1)) s.admitted })
  let _ ← ioSup (drainCompleteCheck src.lock src.callerPush)
  let _ ← ioSup (closeWaiterCheck src.lock)
  pure ()

private def submitJob (src : SrcShared) (worker : Nat) (job : Job) :
    LeanIn.Task.EAsync AmqpLeanIn.Supervisor.Error Bool := do
  match src.owners[worker]? with
  | none => pure false
  | some owner =>
      match ← ioSup (LeanIn.Runtime.StreamJobOwner.trySubmit owner job) with
      | .submitted _ => pure true
      | .full => pure false
      | .closed => pure false

private def applyOutcome (src : SrcShared) (delivery : AmqpLeanIn.Supervisor.Delivery)
    (outcome : HandlerOutcome) : LeanIn.Task.EAsync AmqpLeanIn.Supervisor.Error Unit := do
  match ← ioSup src.supRef.get with
  | none => pure ()
  | some sup =>
      let result ←
        match outcome with
        | .decided disposition =>
            match disposition with
            | .accept => captureSup (AmqpLeanIn.Supervisor.accept sup delivery)
            | .release => captureSup (AmqpLeanIn.Supervisor.release sup delivery)
            | .reject condition description =>
                captureSup (AmqpLeanIn.Supervisor.rejectWithError sup delivery
                  condition description)
        | .fault => captureSup (AmqpLeanIn.Supervisor.release sup delivery)
      match result with
      -- A settlement refused on a lost epoch leaves the delivery unsettled on that
      -- epoch; the supervisor ledger reports it as link-detached.
      | .ok () => pure ()
      | .error _ => pure ()

private partial def serveLoop (src : SrcShared)
    (pending : List AmqpLeanIn.Supervisor.Delivery) :
    LeanIn.Task.EAsync AmqpLeanIn.Supervisor.Error Unit := do
  match pending with
  | delivery :: rest =>
      let (blocked, suspended) ← readGate src
      if blocked || suspended then
        serveLoop src rest
      else
        match ← reserveSlot src with
        | .refused => serveLoop src rest
        | .granted worker => processDelivery src delivery rest worker
        | .parked join =>
            let worker ← awaitSup join
            processDelivery src delivery rest worker
  | [] =>
      match ← ioSup (queueTake src.deliveries) with
      | .closed => pure ()
      | .idle join =>
          let _ ← awaitSup join
          serveLoop src []
      | .item (.delivery delivery) => serveLoop src [delivery]
      | .item .halt => pure ()

where
  processDelivery (src : SrcShared)
      (delivery : AmqpLeanIn.Supervisor.Delivery)
      (rest : List AmqpLeanIn.Supervisor.Delivery) (worker : Nat) :
      LeanIn.Task.EAsync AmqpLeanIn.Supervisor.Error Unit := do
    let (blocked, suspended) ← readGate src
    if blocked || suspended then do
      let _ ← releaseSlot src worker
      serveLoop src rest
    else do
      let _ ← incAdmitted src
      let reply ← ioSup (LeanIn.Task.Join.new (α := HandlerOutcome))
      let job : Job :=
        { delivery := delivery
          message := AmqpLeanIn.Supervisor.Delivery.message delivery
          handler := src.handler
          reply := reply
          replyPush := src.push }
      if ← submitJob src worker job then
        pure ()
      else do
        let _ ← ioSup (resolveJoin reply src.push HandlerOutcome.fault)
        pure ()
      let outcome ← awaitSup reply
      let (_, suspendedAfter) ← readGate src
      if !suspendedAfter then do
        let _ ← applyOutcome src delivery outcome
        pure ()
      else pure ()
      let _ ← releaseSlot src worker
      let _ ← decAdmitted src
      serveLoop src rest

private def resolveReadyUnit (sourceName : String)
    (callerPush : LeanIn.Task.Item → BaseIO Unit)
    (ready : LeanIn.Task.Join (Except Error Unit))
    (result : Except AmqpLeanIn.Supervisor.Error Unit) :
    LeanIn.Task.EAsync AmqpLeanIn.Supervisor.Error Unit :=
  ioSup (resolveJoin ready callerPush
    (match result with
      | .ok () => .ok ()
      | .error err => .error (.source sourceName err)))

private partial def connectFirst {cap : Nat} (e : LeanIn.Runtime.Executor cap)
    (host : String) (opts : AmqpLeanIn.Supervisor.Options) :
    List Std.Net.SocketAddress → LeanIn.Task.EAsync AmqpLeanIn.Supervisor.Error
      AmqpLeanIn.Supervisor.Supervisor
  | [] => throw (.client (.transport (.net (.io s!"no address resolved for host {host}"))))
  | addr :: rest => do
      let res ← captureSup (AmqpLeanIn.Supervisor.connect e addr host opts)
      match res with
      | .ok sup => pure sup
      | .error err =>
          match rest with
          | [] => throw err
          | _ :: _ => connectFirst e host opts rest

private def sourceBody {cap : Nat} (e : LeanIn.Runtime.Executor cap)
    (source : AmqpLeanIn.Service.Source) (options : AmqpLeanIn.Service.Options)
    (callerPush : LeanIn.Task.Item → BaseIO Unit)
    (lock : Std.Mutex HostLock)
    (owners : Array (LeanIn.Runtime.StreamJobOwner Job Unit))
    (index : Nat)
    (ready : LeanIn.Task.Join (Except Error Unit))
    (servingRef : IO.Ref Bool)
    (srcRef : IO.Ref (Option SrcShared)) :
    LeanIn.Task.EAsync AmqpLeanIn.Supervisor.Error Unit := do
  let srcPush ← (LeanIn.Task.EAsync.ofAsync LeanIn.Task.Async.resumeShared :
        LeanIn.Task.EAsync AmqpLeanIn.Supervisor.Error
          (LeanIn.Task.Item → BaseIO Unit))
  let deliveries ← ioSup (queueNew (α := DeliveryEvent) srcPush)
  let commands ← ioSup (queueNew (α := Command) srcPush)
  let supRef ← ioSup (IO.mkRef (none : Option AmqpLeanIn.Supervisor.Supervisor))
  let src : SrcShared :=
    { name := source.name
      index := index
      push := srcPush
      callerPush := callerPush
      lock := lock
      deliveries := deliveries
      commands := commands
      supRef := supRef
      handler := source.handler
      owners := owners }
  let _ ← ioSup (srcRef.set (some src))
  match ← captureSup (liftResolve (LeanIn.Runtime.Io.resolveHost source.host source.port)) with
  | .error err =>
      let _ ← resolveReadyUnit source.name callerPush ready (.error err)
      throw err
  | .ok addrs =>
      let list := addrs.toList
      let ordered :=
        list.filter (fun addr => match addr with | .v4 _ => true | .v6 _ => false) ++
        list.filter (fun addr => match addr with | .v4 _ => false | .v6 _ => true)
      let connectRes ← captureSup
        (connectFirst e source.host (supOptionsFor source options) ordered)
      match connectRes with
      | .error err =>
          let _ ← resolveReadyUnit source.name callerPush ready (.error err)
          throw err
      | .ok sup =>
          let _ ← ioSup (supRef.set (some sup))
          let prepareRes ← captureClient (source.prepare sup)
          match prepareRes with
          | .error err =>
              let supErr : AmqpLeanIn.Supervisor.Error := .client err
              let _ ← resolveReadyUnit source.name callerPush ready (.error supErr)
              throw supErr
          | .ok () =>
              let _ ← ioSup (servingRef.set true)
              let _ ← resolveReadyUnit source.name callerPush ready (.ok ())
              let _ ← (LeanIn.Task.EAsync.ofAsync
                  (LeanIn.Task.Async.spawn (pumpLoop src)) :
                LeanIn.Task.EAsync AmqpLeanIn.Supervisor.Error _)
              let _ ← (LeanIn.Task.EAsync.ofAsync
                  (LeanIn.Task.Async.spawn (commandLoop src)) :
                LeanIn.Task.EAsync AmqpLeanIn.Supervisor.Error _)
              serveLoop src []

private def sourceThreadBody (source : AmqpLeanIn.Service.Source)
    (options : AmqpLeanIn.Service.Options)
    (callerPush : LeanIn.Task.Item → BaseIO Unit)
    (lock : Std.Mutex HostLock)
    (owners : Array (LeanIn.Runtime.StreamJobOwner Job Unit))
    (ctl : SourceCtl) : IO (Except IO.Error Unit) := do
  let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
  let result ←
    try
      LeanIn.Runtime.runFresh e
        (sourceBody e source options callerPush lock owners ctl.index ctl.ready
          ctl.servingRef ctl.srcRef)
    catch err =>
      pure (.error (.client (.transport (.net (.io (toString err))))))
  let mapped : Except Error Unit :=
    match result with
    | .ok () => .ok ()
    | .error err => .error (.source source.name err)
  -- Resolve ready first with the same outcome: a no-op after sourceBody resolved it
  -- ok, and the error a start-time exception otherwise leaves Host.start waiting on.
  let _ ← LeanIn.Task.Join.resolveFirst? ctl.ready callerPush mapped
  match ← ctl.srcRef.get with
  | some src => closeSourceCommandsIO src
  | none => pure ()
  let _ ← LeanIn.Task.Join.resolveFirst? ctl.done callerPush mapped
  pure (.ok ())

/-! ## Handler pool thread -/

private def poolThreadBody (workers : Nat)
    (push : LeanIn.Task.Item → BaseIO Unit)
    (ctl : PoolCtl)
    (ownersRef : IO.Ref (Option (Array (LeanIn.Runtime.StreamJobOwner Job Unit)))) :
    IO (Except IO.Error Unit) := do
  let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 workers
  let carriers ← LeanIn.Runtime.startCarriers e workers
  let mut owners : Array (LeanIn.Runtime.StreamJobOwner Job Unit) := #[]
  let mut failure : Option String := none
  for i in List.range workers do
    if failure.isNone then
      match ← LeanIn.Runtime.WorkerBinding.forWorker e i with
      | .error refusal =>
          failure := some s!"worker {i} binding refused: {repr refusal}"
      | .ok binding =>
          match ← LeanIn.Runtime.StreamJobOwner.start binding 1
              (fun job => runJob (LeanIn.Runtime.StreamMailbox.Job.payload job)) with
          | .error refusal =>
              failure := some s!"worker {i} job owner refused: {repr refusal}"
          | .ok owner => owners := owners.push owner
  match failure with
  | some message =>
      LeanIn.Runtime.Carriers.stop carriers
      try LeanIn.Runtime.Carriers.join carriers catch _ => pure ()
      let err := IO.userError message
      resolveJoin ctl.ready push (.error err)
      resolveJoin ctl.done push (.error err)
      pure (.error err)
  | none =>
      ownersRef.set (some owners)
      resolveJoin ctl.ready push (.ok ())
      ctl.state.atomicallyOnce ctl.cv (pred := do return (← get).shutdown) (k := pure ())
      for owner in owners do
        LeanIn.Runtime.StreamJobOwner.close owner
      LeanIn.Runtime.Carriers.stop carriers
      let joinRes : Except IO.Error Unit ←
        try
          LeanIn.Runtime.Carriers.join carriers
          pure (.ok ())
        catch err => pure (.error err)
      match joinRes with
      | .ok () => resolveJoin ctl.done push (.ok ())
      | .error err => resolveJoin ctl.done push (.error err)
      pure joinRes

private def createPool (workers : Nat)
    (push : LeanIn.Task.Item → BaseIO Unit) :
    IO (PoolCtl × IO.Ref (Option (Array (LeanIn.Runtime.StreamJobOwner Job Unit)))) := do
  let state ← Std.Mutex.new ({} : PoolLock)
  let cv ← Std.Condvar.new
  let ready ← LeanIn.Task.Join.new (α := Except IO.Error Unit)
  let done ← LeanIn.Task.Join.new (α := Except IO.Error Unit)
  let ctl : PoolCtl := { state := state, cv := cv, ready := ready, done := done }
  let ownersRef ← IO.mkRef (none : Option (Array (LeanIn.Runtime.StreamJobOwner Job Unit)))
  let _ ← IO.asTask (do
      try
        let _ ← poolThreadBody workers push ctl ownersRef
        pure ()
      catch err =>
        let _ ← LeanIn.Task.Join.resolveFirst? ctl.ready push (.error err)
        let _ ← LeanIn.Task.Join.resolveFirst? ctl.done push (.error err)
        pure ()) _root_.Task.Priority.dedicated
  pure (ctl, ownersRef)

/-! ## Host operations -/

private def configProblem (sources : List AmqpLeanIn.Service.Source)
    (options : AmqpLeanIn.Service.Options) : Option String :=
  if options.concurrency == 0 then
    some "concurrency must be at least one"
  else
    let rec duplicates : List String → List String → Option String
      | [], _ => none
      | name :: rest, seen =>
          if seen.contains name then
            some s!"duplicate source name '{name}'"
          else duplicates rest (name :: seen)
    duplicates (sources.map (fun source => source.name)) []

private def newSourceCtl (source : AmqpLeanIn.Service.Source) (index : Nat) :
    IO SourceCtl := do
  let ready ← LeanIn.Task.Join.new (α := Except Error Unit)
  let done ← LeanIn.Task.Join.new (α := Except Error Unit)
  let servingRef ← IO.mkRef false
  let srcRef ← IO.mkRef (none : Option SrcShared)
  let threadRef ← IO.mkRef (none : Option (_root_.Task (Except IO.Error Unit)))
  pure
    { name := source.name
      index := index
      clock := source.clock
      ready := ready
      done := done
      servingRef := servingRef
      srcRef := srcRef
      threadRef := threadRef }

private def launchSource (ctl : SourceCtl) (source : AmqpLeanIn.Service.Source)
    (options : AmqpLeanIn.Service.Options)
    (push : LeanIn.Task.Item → BaseIO Unit)
    (lock : Std.Mutex HostLock)
    (owners : Array (LeanIn.Runtime.StreamJobOwner Job Unit)) : IO Unit := do
  let task ← IO.asTask (do
      try
        let _ ← sourceThreadBody source options push lock owners ctl
        pure ()
      catch err =>
        let mapped : Except Error Unit :=
          .error (.source source.name (.client (.transport (.net (.io (toString err))))))
        let _ ← LeanIn.Task.Join.resolveFirst? ctl.ready push mapped
        let _ ← LeanIn.Task.Join.resolveFirst? ctl.done push mapped
        pure ()) _root_.Task.Priority.dedicated
  ctl.threadRef.set (some task)

private partial def rollbackSources (ctls : List SourceCtl) (pool : PoolCtl)
    (_push : LeanIn.Task.Item → BaseIO Unit)
    (lock : Std.Mutex HostLock) : LeanIn.Task.EAsync Error Unit := do
  let waiters ← ioHost (lock.atomically do
    let s ← get
    let waiters := s.admission.waiters
    set { s with
      closing := true,
      admission := { s.admission with waiters := [], free := [] } }
    pure waiters)
  for (join, waiterPush) in waiters do
    ioHost (resolveJoin join waiterPush 0)
  for ctl in ctls do
    let serving ← ioHost ctl.servingRef.get
    if serving then
      match ← ioHost ctl.srcRef.get with
      | some src =>
          let reply ← ioHost (LeanIn.Task.Join.new
            (α := Except AmqpLeanIn.Supervisor.Error AmqpLeanIn.Supervisor.Accounting))
          let accepted ← ioHost (queuePush src.commands (.close reply))
          if accepted then
            let doneValue? ← ioHost (LeanIn.Task.Join.value? ctl.done)
            if doneValue?.isNone then
              let _ ← awaitHost reply
              let _ ← awaitHost ctl.done
              pure ()
            else pure ()
          else
            let _ ← awaitHost ctl.done
            pure ()
      | none =>
          let _ ← awaitHost ctl.done
          pure ()
    else
      let _ ← awaitHost ctl.done
      pure ()
  ioHost (pool.state.atomically do
    let s ← get
    set { s with shutdown := true }
    pool.cv.notifyAll)
  let _ ← awaitHost pool.done
  pure ()

private def startCore (sources : List AmqpLeanIn.Service.Source)
    (options : AmqpLeanIn.Service.Options)
    (push : LeanIn.Task.Item → BaseIO Unit) : LeanIn.Task.EAsync Error Host := do
  match configProblem sources options with
  | some message => throw (.config message)
  | none =>
      let initialLock : HostLock :=
        { admission := { free := List.range options.concurrency } }
      let lock ← ioHost (Std.Mutex.new initialLock)
      let (pool, ownersRef) ← ioHost (createPool options.concurrency push)
      match ← awaitHost pool.ready with
      | .error err =>
          throw (internalError s!"the handler worker pool failed to start: {err.toString}")
      | .ok () =>
          let owners ← match ← ioHost ownersRef.get with
            | some owners => pure owners
            | none => throw (internalError
                "the handler worker pool reported ready without its owners")
          let mut ctls : List SourceCtl := []
          let mut failure : Option Error := none
          for source in sources do
            if failure.isNone then
              let ctl ← ioHost (newSourceCtl source ctls.length)
              let _ ← ioHost (launchSource ctl source options push lock owners)
              match ← awaitHost ctl.ready with
              | .ok () =>
                  let _ ← ioHost (lock.atomically do
                    let s ← get
                    set { s with
                      admitted := s.admitted ++ [(source.name, 0)],
                      drainReplied := s.drainReplied ++ [false],
                      suspended := s.suspended ++ [false] })
                  ctls := ctls ++ [ctl]
              | .error err =>
                  ctls := ctls ++ [ctl]
                  failure := some err
            else pure ()
          match failure with
          | some err =>
              let _ ← rollbackSources ctls pool push lock
              throw err
          | none =>
              let impl : HostImpl :=
                { sources := ctls, options := options, lock := lock, pool := pool }
              pure (fun _ => impl)

private def accountingCore (impl : HostImpl)
    (push : LeanIn.Task.Item → BaseIO Unit) :
    LeanIn.Task.EAsync Error (List SourceAccounting) := do
  let blocked ← ioHost (impl.lock.atomically do
    let s ← get
    pure (s.closing || s.closed))
  if blocked then throw .closed
  else
    let mut replies : List (String × LeanIn.Task.Join
        (Except AmqpLeanIn.Supervisor.Error AmqpLeanIn.Supervisor.Accounting)) := []
    for ctl in impl.sources do
      let reply ← ioHost (LeanIn.Task.Join.new
        (α := Except AmqpLeanIn.Supervisor.Error AmqpLeanIn.Supervisor.Accounting))
      let accepted ← match ← ioHost ctl.srcRef.get with
        | some src => ioHost (queuePush src.commands (.accounting reply))
        | none => pure false
      if !accepted then
        let _ ← ioHost (resolveJoin reply push
          (.error (AmqpLeanIn.Supervisor.Error.client .closed)))
        pure ()
      else pure ()
      replies := replies ++ [(ctl.name, reply)]
    let mut rows : List SourceAccounting := []
    for (name, reply) in replies do
      match ← awaitHost reply with
      | .ok accounting =>
          rows := rows ++ [{ source := name, accounting := accounting }]
      | .error err => throw (.source name err)
    pure rows

private def drainCore (impl : HostImpl)
    (push : LeanIn.Task.Item → BaseIO Unit) :
    LeanIn.Task.EAsync Error DrainOutcome := do
  let cell ← ioHost (LeanIn.Task.Join.new (α := Except Error DrainOutcome))
  let started ← ioHost (impl.lock.atomically do
    let s ← get
    if s.closing || s.closed then pure none
    else
      let gen := s.drainGen + 1
      match impl.options.drainDeadline with
      | none =>
          set { s with
            draining := true,
            drainGen := gen,
            drainReplied := s.drainReplied.map (fun _ => false),
            activeDrains := s.activeDrains ++ [(gen, cell)] }
          pure (some gen)
      | some offset =>
          let mut timers : List (Nat × LeanIn.Runtime.HarnessClock × Nat) := []
          for ctl in impl.sources do
            let now ← LeanIn.Runtime.HarnessClock.now ctl.clock
            let instant := now + offset.toInt.toNat * 1000000
            let id ← LeanIn.Runtime.HarnessClock.scheduleId ctl.clock instant
              (fireDrainExpiry impl.lock push gen)
            timers := timers ++ [(gen, ctl.clock, id)]
          set { s with
            draining := true,
            drainGen := gen,
            drainReplied := s.drainReplied.map (fun _ => false),
            activeDrains := s.activeDrains ++ [(gen, cell)],
            drainTimers := s.drainTimers ++ timers }
          pure (some gen))
  match started with
  | none => throw .closed
  | some gen =>
      for ctl in impl.sources do
        let reply ← ioHost (LeanIn.Task.Join.new
          (α := Except AmqpLeanIn.Supervisor.Error Unit))
        let accepted ← match ← ioHost ctl.srcRef.get with
          | some src => ioHost (queuePush src.commands (.drainReceiver reply))
          | none => pure false
        if !accepted then do
          let _ ← ioHost (cancelDrainGen impl.lock gen)
          throw (.source ctl.name (.client .closed))
        else do
          match ← awaitHost reply with
          | .ok () =>
              let _ ← ioHost (impl.lock.atomically do
                let s ← get
                set { s with drainReplied := mapAt ctl.index (fun _ => true) s.drainReplied })
              let _ ← ioHost (drainCompleteCheck impl.lock push)
              pure ()
          | .error err =>
              let _ ← ioHost (cancelDrainGen impl.lock gen)
              throw (.source ctl.name err)
      match ← awaitHost cell with
      | .ok outcome => pure outcome
      | .error err => throw err

private inductive CloseClaim where
  | done (result : Except Error (List SourceAccounting))
  | pending (cell : LeanIn.Task.Join (Except Error (List SourceAccounting)))
  | claimed (cell : LeanIn.Task.Join (Except Error (List SourceAccounting)))

private def finishClose (result : Except Error (List SourceAccounting)) :
    LeanIn.Task.EAsync Error (List SourceAccounting) :=
  match result with
  | .ok rows => pure rows
  | .error err => throw err

private def closeCore (impl : HostImpl)
    (push : LeanIn.Task.Item → BaseIO Unit) :
    LeanIn.Task.EAsync Error (List SourceAccounting) := do
  let claim ← ioHost (impl.lock.atomically do
    let s ← get
    match s.closeResult with
    | some result => pure (CloseClaim.done result)
    | none =>
        match s.closeCell with
        | some cell => pure (CloseClaim.pending cell)
        | none =>
            let cell ← LeanIn.Task.Join.new
              (α := Except Error (List SourceAccounting))
            set { s with closing := true, closeCell := some cell }
            pure (CloseClaim.claimed cell))
  match claim with
  | .done result => finishClose result
  | .pending cell => finishClose (← awaitHost cell)
  | .claimed cell =>
      let join ← ioHost (LeanIn.Task.Join.new (α := Bool))
      let wait? ← ioHost (impl.lock.atomically do
        let s ← get
        if s.admitted.all (fun pair => pair.2 == 0) then pure none
        else
          set { s with closeWaiters := s.closeWaiters ++ [(join, push)] }
          match impl.options.drainDeadline with
          | none => pure (some ([] : List (LeanIn.Runtime.HarnessClock × Nat)))
          | some offset =>
              let mut timers : List (LeanIn.Runtime.HarnessClock × Nat) := []
              for ctl in impl.sources do
                if (getAll ctl.index (("", 0)) s.admitted).2 > 0 then
                  let now ← LeanIn.Runtime.HarnessClock.now ctl.clock
                  let instant := now + offset.toInt.toNat * 1000000
                  let id ← LeanIn.Runtime.HarnessClock.scheduleId ctl.clock instant
                    (resolveJoin join push false)
                  timers := timers ++ [(ctl.clock, id)]
              pure (some timers))
      match wait? with
      | none => pure ()
      | some timers =>
          let _ ← ioHost (closeWaiterCheck impl.lock)
          let settled ← awaitHost join
          for (clock, id) in timers do
            ioHost (try LeanIn.Runtime.HarnessClock.cancelTimer clock id catch _ => pure ())
          if !settled then
            let _ ← ioHost (impl.lock.atomically do
              let s ← get
              set { s with suspended := suspendPending s.admitted s.suspended })
            pure ()
          else pure ()
      let waiters ← ioHost (impl.lock.atomically do
        let s ← get
        let waiters := s.admission.waiters
        set { s with admission := { s.admission with waiters := [], free := [] } }
        pure waiters)
      for (join, waiterPush) in waiters do
        ioHost (resolveJoin join waiterPush 0)
      let mut error? : Option (String × AmqpLeanIn.Supervisor.Error) := none
      let mut rows : List SourceAccounting := []
      for ctl in impl.sources do
        let reply ← ioHost (LeanIn.Task.Join.new
          (α := Except AmqpLeanIn.Supervisor.Error AmqpLeanIn.Supervisor.Accounting))
        match ← ioHost ctl.srcRef.get with
        | some src =>
            let accepted ← ioHost (queuePush src.commands (.close reply))
            if !accepted then
              let _ ← ioHost (resolveJoin reply push
                (.error (AmqpLeanIn.Supervisor.Error.client .closed)))
              pure ()
            else pure ()
            let doneValue? ← ioHost (LeanIn.Task.Join.value? ctl.done)
            if doneValue?.isNone then
              match ← awaitHost reply with
              | .ok accounting =>
                  rows := rows ++ [{ source := ctl.name, accounting := accounting }]
              | .error err =>
                  if error?.isNone then error? := some (ctl.name, err)
              let _ ← awaitHost ctl.done
              pure ()
            else
              match ← ioHost (LeanIn.Task.Join.value? reply) with
              | some (.ok accounting) =>
                  rows := rows ++ [{ source := ctl.name, accounting := accounting }]
              | some (.error err) =>
                  if error?.isNone then error? := some (ctl.name, err)
              | none =>
                  if error?.isNone then error? := some (ctl.name, .client .closed)
        | none =>
            if error?.isNone then error? := some (ctl.name, .client .closed)
      ioHost (impl.pool.state.atomically do
        let s ← get
        set { s with shutdown := true }
        impl.pool.cv.notifyAll)
      let _ ← awaitHost impl.pool.done
      let result : Except Error (List SourceAccounting) :=
        match error? with
        | some (name, err) => .error (.source name err)
        | none => .ok rows
      let drainTimers ← ioHost (impl.lock.atomically do
        let s ← get
        let timers := s.drainTimers
        set { s with
          closed := true,
          closeResult := some result,
          closeCell := none,
          drainTimers := [] }
        pure timers)
      for (_, clock, id) in drainTimers do
        ioHost (try LeanIn.Runtime.HarnessClock.cancelTimer clock id catch _ => pure ())
      ioHost (resolveJoin cell push result)
      finishClose result

/-! ## Public operations -/

/-- Start a host over `sources` with `options`, called from an owner-lane step of the
caller's executor. Sources start in configuration order, each awaited ready before the
next; a source start or prepare failure rolls back the started sources and returns
`.source`. Zero concurrency and duplicate source names are refused with `.config`
before any thread starts. -/
def start (sources : List AmqpLeanIn.Service.Source)
    (options : AmqpLeanIn.Service.Options) : LeanIn.Task.EAsync Error Host :=
  ⟨fun k ctx => (startCore sources options ctx.resumeShared).step k ctx⟩

/-- Report one accounting row per configured source in configuration order. -/
def accounting (host : Host) : LeanIn.Task.EAsync Error (List SourceAccounting) :=
  ⟨fun k ctx => (accountingCore (hostImpl host) ctx.resumeShared).step k ctx⟩

/-- Stop admission, drain every source's receiver, and wait for admitted handlers to
settle under the optional configured drain deadline. -/
def drain (host : Host) : LeanIn.Task.EAsync Error DrainOutcome :=
  ⟨fun k ctx => (drainCore (hostImpl host) ctx.resumeShared).step k ctx⟩

/-- Close every source through its owner-lane close state machine, stop the handler
pool, and report the final accounting rows (or the first typed source error).
Idempotent; a repeated close returns the same result. -/
def close (host : Host) : LeanIn.Task.EAsync Error (List SourceAccounting) :=
  ⟨fun k ctx => (closeCore (hostImpl host) ctx.resumeShared).step k ctx⟩

end AmqpLeanIn.Host
