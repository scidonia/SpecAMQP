import AmqpLeanIn.Client
import LeanIn.Runtime.Clock
import LeanIn.Task.Basic
import LeanIn.Task.Error
import LeanIn.Task.Sync

/-!
# The connection supervisor

This module is the owning layer above `AmqpLeanIn.Client`: one long-lived root on the
caller's carrier loop holds the current connection, and every public operation is a
request to that root. When a read-side transport failure ends the connection, the root
reads the failed client's accounting, closes it through the client's own failure path,
waits on the injected supervisor clock, and connects afresh. The root is not replaced
and the public handle is not reissued: recovery happens under the handle the caller
already has.

The operations are `connect`, `send`, `receive`, `accounting`, and `close`. They are
`Task.EAsync AmqpLeanIn.Client.Error` computations; run them with
`Runtime.runOn` against the carrier loop and executor that also drive the connection's
owner, reader, and writer, exactly as the client's own operations are run.

## What triggers recovery

Only a read-side transport failure does. It is observed where the reader surfaces it:
`receive` returns the client's typed transport failure, and the supervisor asks the root
to replace that connection. A failed write is not a recovery trigger: `send` reports the
client's failure to its caller and the root does not retry it. An authentication or
configuration refusal is the caller's, not a transient transport event, so a reconnect
that the peer or the environment refuses on those grounds ends supervision with that
failure instead of retrying it. A clean peer close is not a transport failure either.

Each recovery attempt calls `Client.connect` with fresh client options, so the AMQP
handshake runs again and the sender and receiver links are attached on the replacement
connection by the client's own connect step. The failed client is never reused.

## The retry schedule

For the active recovery chain, after the first read-side transport failure the root
waits 100 ms before reconnecting. A reconnect that fails transiently doubles the delay
up to a 1 s cap (`min(100 ms × 2^(n−1), 1 s)` for the nth consecutive failure), and the
root keeps retrying while the failure stays transient. There is no total recovery
deadline: only an explicit `close` ends a chain whose peer stays unavailable. A
successful connection resets the delay to its first step.

## The clock boundary

The retry delays run on one `Runtime.Clock` derived from the `HarnessClock` supplied in
`Options`, and that clock is driven from outside the carrier loop. Its `sleep`,
`schedule`, and `scheduleCancel` register deadlines with `HarnessClock.scheduleId` and
retire them with `HarnessClock.cancelTimer`; nothing is installed on the carrier loop's
own timer wheel, and the adapter never calls the built-in `HarnessClock.clock`. The
caller advances the harness clock, so a scenario decides the virtual instant rather than
waiting on host time.

The clock's `scheduleCancel` stores the cancellation dispatch itself: a deadline taken
by `HarnessClock.cancelTimer` runs `onCancel`, not `fire`, when its token is set, and a
deadline that fires runs `fire`. `HarnessClock.cancelTimer` runs the stored action once
and removes the entry, so retiring a pending backoff twice cancels once.

`Client.Options.clock` is deliberately left unset on every connection attempt. The
carrier loop's wheel therefore keeps its live time base for the client's connect,
sender-credit wait, read and write deadlines, and the TLS teardown of a failure-triggered
close. The supervisor's deadlines are never ordered against that wheel: they stay in the
harness list and resume through the runtime's shared route.

This is a supervisor-root and retry-timer bound, not an AMQP idle-timeout or heartbeat:
no heartbeat fields or frames are added here. Root liveness across recovery is the root
computation remaining alive while it waits and reconnects; the retry delay is its only
scheduled event.

The supervisor is unproved runtime code. Its trust base is the client, LeanIn, OpenSSL,
and libuv; its evidence is behavior at the loopback boundary, not a proof.
-/

namespace AmqpLeanIn.Supervisor

/-- What the supervisor needs for its connection attempts and its retry scheduler.

`caFile` and `timeout` are handed to every `Client.connect` attempt unchanged. `clock`
is the harness clock the supervisor derives its off-wheel retry clock from; the caller
drives it, and the supervisor never installs its time base on the carrier loop. -/
structure Options where
  /-- CA bundle added to the platform's default trust roots for every attempt. -/
  caFile : Option System.FilePath := none
  /-- A budget for each connection attempt, as `AmqpLeanIn.Client.Options` reads it. -/
  timeout : Option Std.Time.Millisecond.Offset := none
  /-- The harness clock that drives supervisor retry delays from outside the loop. -/
  clock : LeanIn.Runtime.HarnessClock

/-- The client's typed failure is the supervisor's failure vocabulary. -/
private abbrev Failure := AmqpLeanIn.Client.Error

/-- One connected client and the generation it belongs to. The generation lets a
recovery request name the connection it observed failing, so a request that reaches the
root after another operation already replaced that connection is answered with the
replacement rather than starting a second chain. -/
private abbrev Connected := Nat × AmqpLeanIn.Client.Client

/-- Insert one settled entry into a delivery-number-ordered list. An entry that shares a
number with one already placed is inserted before it, so entries keep the order they
were accumulated in where their numbers coincide. -/
private def insertSettled (entry : AmqpLeanIn.Client.AccountingEntry) :
    List AmqpLeanIn.Client.AccountingEntry → List AmqpLeanIn.Client.AccountingEntry
  | [] => [entry]
  | head :: tail =>
      if entry.deliveryId ≤ head.deliveryId then entry :: head :: tail
      else head :: insertSettled entry tail

/-- Order a settled ledger by delivery-number so a report does not depend on the order
the entries were accumulated in. Two connections' numbers may coincide because a
replacement connection's numbers restart, and the insertion sort is stable, so those
entries keep their relative accumulation order. Immutable lists are short here, and an
insertion sort keeps the definition structural. -/
private def sortedSettled : List AmqpLeanIn.Client.AccountingEntry →
    List AmqpLeanIn.Client.AccountingEntry
  | [] => []
  | head :: tail => insertSettled head (sortedSettled tail)

/-- The accounting the supervisor reports when it has no live connection to ask: every
peer-confirmed delivery it has observed, and nothing outstanding, because no connection
is current to hold any. -/
private def settledAccounting (settled : List AmqpLeanIn.Client.AccountingEntry) :
    AmqpLeanIn.Client.Accounting :=
  { settled := sortedSettled settled, outstanding := [] }

/-- State the root owns, read under one lock so an operation and the root can observe it
without holding the lock across a wait. `current` is the live connection, `settled` is
the peer-confirmed deliveries accumulated across every connection, `settledSeen` records
which delivery-numbers each connection has already contributed so repeated reports merge
idempotently, `failures` counts the consecutive transient failures of the active recovery
chain, `stopped` is set once the supervisor may not start another attempt, and the
backoff fields name the pending retry delay so `close` can retire it. -/
private structure Shared where
  current : Option Connected := none
  /-- Peer-confirmed deliveries accumulated across every connection, in report order. -/
  settled : List AmqpLeanIn.Client.AccountingEntry := []
  /-- Per connection generation, the delivery-numbers already merged from its reports.
  A connection's delivery-numbers restart, so a number identifies an entry only within
  the generation that reported it. -/
  settledSeen : List (Nat × List Nat) := []
  failures : Nat := 0
  generation : Nat := 0
  stopped : Bool := false
  backoffCancel : Option LeanIn.Task.Cancel := none
  backoffRetire : Option (IO Unit) := none

/-- What an operation asks the root to do. `current` is answered behind any recovery the
root is already running; `recover` names the generation the caller saw fail. -/
private inductive Command where
  | current (reply : LeanIn.Task.Join (Except Failure Connected))
  | recover (generation : Nat) (reply : LeanIn.Task.Join (Except Failure Connected))

/-- The key a supervisor's representation is held behind. Its only value is declared
here, so no caller outside this module can apply the public handle's function and reach
the root's mailboxes or state. -/
private inductive SupervisorKey where
  | key

/-- The mailboxes and root a public caller holds. A caller can submit operations and
await the root's teardown; it cannot reach the current client, the root's state, or the
clock. -/
private structure SupervisorImpl where
  /-- The root's command mailbox. Closing it wakes a root parked for work. -/
  commands : LeanIn.Task.Sync.Channel Command
  /-- The root computation, awaited by `close` so the caller observes the root's own
  teardown and its final ledger. -/
  rootTask : LeanIn.Task.Task (Except Failure AmqpLeanIn.Client.Accounting)
  /-- The connection state the root owns. -/
  shared : Std.Mutex Shared
  /-- The stop handed to every connection attempt; resolving it makes an attempt in
  flight observe cancellation at its next phase boundary. -/
  stop : LeanIn.Task.Task Unit

/-- A connection supervisor. The public type is a function from a key this module alone
can produce, so unfolding it yields no reachable representation: a caller cannot
construct one, and every operation the surface exposes is a request to the root. -/
def Supervisor : Type := SupervisorKey → SupervisorImpl

/-- The immutable context one root runs with. -/
private structure Root where
  host : String
  port : UInt16
  options : Options
  /-- The off-wheel clock this root's retry delays use. -/
  clock : LeanIn.Runtime.Clock
  commands : LeanIn.Task.Sync.Channel Command
  shared : Std.Mutex Shared
  stop : LeanIn.Task.Task Unit

/-! ## Sequencing helpers -/

/-- Lift one `IO` action into the failing supervisor computation. -/
private def ioE {α : Type} (act : IO α) : LeanIn.Task.EAsync Failure α :=
  LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.ofIO act)

/-- Lift one `IO` action into the plain supervisor computation. -/
private def ioA {α : Type} (act : IO α) : LeanIn.Task.Async α :=
  LeanIn.Task.Async.ofIO act

/-- Wait on a reply cell. A cell that already holds its value resumes the waiter
in-step rather than parking it. -/
private def awaitCell {α : Type} (cell : LeanIn.Task.Join (Except Failure α)) :
    LeanIn.Task.EAsync Failure α :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady cell ctx (fun result ctx' => k result ctx')⟩

/-- Resolve a reply cell from the resolving step's own route. -/
private def resolveCell {α : Type} (cell : LeanIn.Task.Join (Except Failure α))
    (result : Except Failure α) : LeanIn.Task.EAsync Failure Unit := do
  let push ← LeanIn.Task.EAsync.ofAsync (ε := Failure) LeanIn.Task.Async.push
  ioE (LeanIn.Task.Join.resolve cell push result)

/-- A stop handle whose cell nothing has resolved. -/
private def newStop : IO (LeanIn.Task.Task Unit) := do
  let cell ← LeanIn.Task.Join.new (α := Unit)
  let token ← LeanIn.Task.Cancel.new
  return ⟨cell, token⟩

/-- Read the root's current connection under its lock. -/
private def currentOf (shared : Std.Mutex Shared) : IO (Option Connected) :=
  shared.atomically do pure (← get).current

/-- Read the settled history the root has accumulated. -/
private def settledOf (shared : Std.Mutex Shared) :
    IO (List AmqpLeanIn.Client.AccountingEntry) :=
  shared.atomically do pure (← get).settled

/-- The delivery-numbers one generation has already contributed to the settled history. -/
private def seenOf (seen : List (Nat × List Nat)) (generation : Nat) : List Nat :=
  match seen.find? (fun row => row.1 == generation) with
  | some row => row.2
  | none => []

/-- Merge one generation's reported settled entries into the accumulated history and
return the history as it now stands. An entry whose delivery-number that generation has
already contributed is skipped, so reporting one connection's ledger twice records it
once; comparison stays within the generation that reported a number, so a replacement
connection whose delivery-numbers restart is still recorded. -/
private def mergeSettled (shared : Std.Mutex Shared) (generation : Nat)
    (reported : List AmqpLeanIn.Client.AccountingEntry) :
    IO (List AmqpLeanIn.Client.AccountingEntry) :=
  shared.atomically do
    let state ← get
    let seen := seenOf state.settledSeen generation
    let fresh := reported.filter (fun entry => !seen.contains entry.deliveryId)
    let row := (generation, seen ++ fresh.map (fun entry => entry.deliveryId))
    let settled := state.settled ++ fresh
    set { state with
      settled := settled
      settledSeen := row :: state.settledSeen.filter (fun other => other.1 != generation) }
    pure settled

/-- Whether the supervisor may not start another attempt. Both signals are checked: the
state flag is set by `close` before it touches the stop handle, and the stop cell is what
a connection attempt in flight observes. -/
private def isStopped (ctx : Root) : IO Bool := do
  let flagged ← ctx.shared.atomically do pure (← get).stopped
  if flagged then pure true
  else do
    let resolved ← LeanIn.Task.Join.value? ctx.stop.cell
    pure resolved.isSome

/-! ## The off-wheel clock -/

/-- A millisecond offset as the nanoseconds `HarnessClock` reports and arms. -/
private def offsetNanos (d : Std.Time.Millisecond.Offset) : Nat :=
  d.toInt.toNat * 1000000

/-- The retry clock: a `Runtime.Clock` whose deadlines live only in the harness clock's
list. `now` is the harness instant; `sleep`, `schedule`, and `scheduleCancel` register a
deadline with `HarnessClock.scheduleId`; retirement is `HarnessClock.cancelTimer`. It
never calls the built-in `HarnessClock.clock` and never arms the carrier loop's wheel, so
the loop's live time base is left for the client and its TLS teardown.

`scheduleCancel` stores the cancellation dispatch as the timer's action. A deadline that
`HarnessClock.cancelTimer` takes runs `onCancel` when the token is set and `fire` when it
is not, and the runtime removes the entry as it runs it, so a second retirement is a
no-op. A deadline the advancing thread reaches runs the same dispatch, which keeps the
token check and the fire on the path that owns them. -/
private def harnessClock (hc : LeanIn.Runtime.HarnessClock) : LeanIn.Runtime.Clock :=
  { now := LeanIn.Runtime.HarnessClock.now hc
  , sleep := fun d => ⟨fun k ctx => do
      let start ← LeanIn.Runtime.HarnessClock.now hc
      let _ ← LeanIn.Runtime.HarnessClock.scheduleId hc (start + offsetNanos d) (do
        unless ← LeanIn.Task.Cancel.isSet ctx.cancel do
          ctx.resumeShared (LeanIn.Task.Item.ofDeferred ctx (k ())))
      pure ()⟩
  , schedule := fun d cancel fire => do
      let start ← LeanIn.Runtime.HarnessClock.now hc
      let _ ← LeanIn.Runtime.HarnessClock.scheduleId hc (start + offsetNanos d) (do
        unless ← LeanIn.Task.Cancel.isSet cancel do fire)
      pure ()
  , scheduleCancel := fun d cancel fire onCancel => do
      let start ← LeanIn.Runtime.HarnessClock.now hc
      let id ← LeanIn.Runtime.HarnessClock.scheduleId hc (start + offsetNanos d) (do
        if ← LeanIn.Task.Cancel.isSet cancel then onCancel else fire)
      pure (LeanIn.Runtime.HarnessClock.cancelTimer hc id)
  , swept := false }

/-- The delay after `failures` consecutive transient failures: 100 ms, doubling, capped
at 1 s. The first failure is `failures = 1`, so its retry follows 100 ms; the exponent is
clamped below the cap as well, so an outage long enough to accumulate many failures still
computes a constant. -/
private def backoffDelay (failures : Nat) : Std.Time.Millisecond.Offset :=
  let shift := failures - 1
  let millis := if shift >= 4 then 1000 else Nat.min (100 * 2 ^ shift) 1000
  Std.Time.Millisecond.Offset.ofNat millis

/-- Wait one retry delay on the off-wheel clock. The pending delay is recorded so
`close` can retire it: setting its token and running the retirement makes the stored
dispatch run `onCancel`, which resolves this wait through the shared route. A wait that
the advancing thread reaches resolves the same cell through its `fire`. `resolveFirst`
keeps the two routes from resolving a cell twice. -/
private def waitBackoff (ctx : Root) (delay : Std.Time.Millisecond.Offset) :
    LeanIn.Task.Async Unit := do
  let cancel ← ioA LeanIn.Task.Cancel.new
  let cell ← ioA (LeanIn.Task.Join.new (α := Unit))
  let push ← LeanIn.Task.Async.resumeShared
  let fire : IO Unit := do LeanIn.Task.Join.resolveFirst cell push ()
  let onCancel : IO Unit := do LeanIn.Task.Join.resolveFirst cell push ()
  let retire ← ioA (ctx.clock.scheduleCancel delay cancel fire onCancel)
  ioA (ctx.shared.atomically do
    let state ← get
    set { state with backoffCancel := some cancel, backoffRetire := some retire })
  let _ ← LeanIn.Task.Async.await (⟨cell, cancel⟩ : LeanIn.Task.Task Unit)
  ioA (ctx.shared.atomically do
    let state ← get
    set { state with backoffCancel := none, backoffRetire := none })

/-! ## The root -/

/-- Answer every command still queued when the root finishes with the terminal close
error, so no operation stays parked on a reply cell after the root is gone. The mailbox
is closed first; a send parked on a full mailbox is woken with `.closed` by that close
and reports the same error through its own send result. -/
private def failPending (ctx : Root) : LeanIn.Task.Async Unit := do
  ioA (LeanIn.Task.Sync.Channel.close ctx.commands)
  let pending ← LeanIn.Task.Sync.Channel.drain ctx.commands
  let push ← LeanIn.Task.Async.push
  pending.forM fun command => do
    match command with
    | .current reply => ioA (LeanIn.Task.Join.resolve reply push (.error .closed))
    | .recover _ reply => ioA (LeanIn.Task.Join.resolve reply push (.error .closed))

/-- Finish the supervisor: answer any queued commands, close the current client through
the client's own close path, and report the ledger. When no client is current — a
terminal refusal during recovery, or a stop between attempts — the accumulated settled
ledger is reported, with nothing outstanding because no connection is current. -/
private def finalize (ctx : Root) : LeanIn.Task.EAsync Failure AmqpLeanIn.Client.Accounting := do
  LeanIn.Task.EAsync.ofAsync (ε := Failure) (failPending ctx)
  let snapshot ← ioE (ctx.shared.atomically do
    let state ← get
    set { state with current := none, stopped := true }
    pure (state.current, state.settled))
  match snapshot with
  | (none, settled) => pure (settledAccounting settled)
  | (some (_, client), _) => AmqpLeanIn.Client.close client

/-- One connection attempt in the active recovery chain. `failures` is the number of
consecutive transient failures the chain has seen, so the delay before this attempt is
`backoffDelay failures`. A stop checked before the wait, after it, and after a cancelled
attempt ends the chain without another attempt. A transport failure doubles the chain's
count; any other failure — an authentication or configuration refusal, a protocol
refusal, or the client's own terminal close — is not transient and ends supervision with
that failure rather than retrying it. On success the connection and its generation are
published and the chain resets. -/
private partial def retryChain (ctx : Root) (failures : Nat) :
    LeanIn.Task.EAsync Failure Connected := do
  let stopped ← ioE (isStopped ctx)
  if stopped then throw .closed else pure ()
  LeanIn.Task.EAsync.ofAsync (ε := Failure) (waitBackoff ctx (backoffDelay failures))
  let stopped ← ioE (isStopped ctx)
  if stopped then throw .closed else pure ()
  let clientOptions : AmqpLeanIn.Client.Options :=
    { caFile := ctx.options.caFile
      timeout := ctx.options.timeout
      stop := some ctx.stop
      clock := none }
  let outcome : Except Failure AmqpLeanIn.Client.Client ←
    try
      let client ← AmqpLeanIn.Client.connect ctx.host ctx.port clientOptions
      pure (.ok client)
    catch failure => pure (.error failure)
  match outcome with
  | .ok client =>
      let generation ← ioE (ctx.shared.atomically do
        let state ← get
        let generation := state.generation + 1
        set { state with
          current := some (generation, client)
          generation := generation
          failures := 0 }
        pure generation)
      pure (generation, client)
  | .error failure =>
      match failure with
      | .transport _ =>
          ioE (ctx.shared.atomically do
            let state ← get
            set { state with failures := failures + 1 })
          retryChain ctx (failures + 1)
      | _ =>
          ioE (ctx.shared.atomically do
            let state ← get
            set { state with stopped := true })
          throw failure

/-- Recover the connection a caller observed failing, or return the connection that has
already replaced it. The failed client's accounting is read before it is closed and its
settled entries are merged into the accumulated history, so a delivery the peer settled
on that connection is still reported after another connection replaces it, even though
the failed client's own close reports the stored failure instead of a ledger.

An accounting failure is not an empty ledger. The failed client answers its accounting
from the state it retained through the failure, so an error means the pre-close ledger
could not be obtained and the settled history would silently lose whatever that
connection had confirmed. That failure is propagated to the caller, and no entry is
merged and no retry chain begins.

Closing the failed client is teardown, not recovery evidence. When its ledger has been
read, the close is attempted before the replacement connects; the client's documented
behavior is to run the teardown and then report the connection failure it already
stored, so a thrown close failure is that report and not a skipped close. It is
deliberately not propagated, and the replacement attempt's own outcome decides what the
caller sees. -/
private def recover (ctx : Root) (generation : Nat) :
    LeanIn.Task.EAsync Failure Connected := do
  let stopped ← ioE (isStopped ctx)
  if stopped then throw .closed else pure ()
  let observed ← ioE (currentOf ctx.shared)
  match observed with
  | none => throw .closed
  | some (live, client) =>
      if live != generation then
        pure (live, client)
      else do
        let accounting ← AmqpLeanIn.Client.accounting client
        let _ ← ioE (mergeSettled ctx.shared live accounting.settled)
        let _ ← (try
            let _ ← AmqpLeanIn.Client.close client
            pure ()
          catch _ => pure ())
        let failures ← ioE (ctx.shared.atomically do
          let state ← get
          let next := state.failures + 1
          set { state with current := none, failures := next }
          pure next)
        retryChain ctx failures

/-- The root: one long-lived computation that serves connection requests and completes
recovery, and that only ends when the command mailbox closes or supervision is terminal.
A read-side failure is serviced here rather than by a short-lived reconnect computation,
so the owning root and the caller's handle survive every replacement connection. -/
private partial def rootLoop (ctx : Root) :
    LeanIn.Task.EAsync Failure AmqpLeanIn.Client.Accounting := do
  let received ← LeanIn.Task.EAsync.ofAsync (ε := Failure)
    (LeanIn.Task.Sync.Channel.recv ctx.commands)
  match received with
  | .closed => finalize ctx
  | .empty => rootLoop ctx
  | .value command =>
      match command with
      | .current reply =>
          let current ← ioE (currentOf ctx.shared)
          match current with
          | some connected => resolveCell reply (.ok connected)
          | none => resolveCell reply (.error .closed)
          rootLoop ctx
      | .recover generation reply =>
          let result : Except Failure Connected ←
            try
              let connected ← recover ctx generation
              pure (.ok connected)
            catch failure => pure (.error failure)
          resolveCell reply result
          let stopped ← ioE (isStopped ctx)
          if stopped then finalize ctx else rootLoop ctx

/-! ## The public supervisor -/

/-- The implementation behind one handle. -/
private def implOf (supervisor : Supervisor) : SupervisorImpl :=
  supervisor SupervisorKey.key

/-- Submit one command to the root and wait for its answer. A closed command mailbox is
the root's teardown, and is reported as the client's terminal `closed`. -/
private def submit {α : Type} (supervisor : Supervisor)
    (make : LeanIn.Task.Join (Except Failure α) → Command) :
    LeanIn.Task.EAsync Failure α := do
  let impl := implOf supervisor
  let reply ← ioE (LeanIn.Task.Join.new (α := Except Failure α))
  let mailboxResult ← LeanIn.Task.EAsync.ofAsync (ε := Failure)
    (LeanIn.Task.Sync.Channel.send impl.commands (make reply))
  match mailboxResult with
  | .sent => awaitCell reply
  | .closed => throw .closed
  | .full =>
      throw (.protocol "amqp:internal-error" "unsupported"
        "a blocking supervisor command-mailbox send reported a full channel")

/-- The current connection, answered behind any recovery the root is already running. -/
private def currentConnection (supervisor : Supervisor) :
    LeanIn.Task.EAsync Failure Connected :=
  submit supervisor (fun reply => .current reply)

/-- Connect the supervisor to `host` on `port` and start its root.

The initial connection is an ordinary `Client.connect` with the supplied `caFile` and
`timeout` and the client's clock left unset, so this attempt — like every later one —
runs on the carrier loop's live time base. A refusal here is returned as the client's
typed failure: the supervisor is not yet running, and an authentication or configuration
refusal is not a transient transport event to retry. On success the root is spawned on
the caller's carrier loop and the handle is returned; the caller drives it with
`Runtime.runOn` against that same loop and executor.

The supervisor's harness clock is not consulted by this attempt; it schedules only the
recovery delays, which begin after a read-side failure. -/
def connect (host : String) (port : UInt16) (options : Options) :
    LeanIn.Task.EAsync Failure Supervisor := do
  let stop ← ioE newStop
  let clientOptions : AmqpLeanIn.Client.Options :=
    { caFile := options.caFile
      timeout := options.timeout
      stop := some stop
      clock := none }
  let client ← AmqpLeanIn.Client.connect host port clientOptions
  let commands ← ioE (LeanIn.Task.Sync.Channel.new Command 16)
  let shared ← ioE (Std.Mutex.new
    ({ current := some (0, client) } : Shared))
  let ctx : Root :=
    { host := host
      port := port
      options := options
      clock := harnessClock options.clock
      commands := commands
      shared := shared
      stop := stop }
  let rootTask ← LeanIn.Task.EAsync.ofAsync (ε := Failure)
    (LeanIn.Task.Async.spawn (rootLoop ctx))
  pure (fun _ => ({ commands := commands, rootTask := rootTask,
                    shared := shared, stop := stop } : SupervisorImpl))

/-- Send one message on the current connection and return the delivery-number the client
assigns. A failed write is reported here and is not a recovery trigger: the root does
not replace the connection on this operation's failure. -/
def send (supervisor : Supervisor) (message : AmqpLeanIn.Client.Message) :
    LeanIn.Task.EAsync Failure Nat := do
  let (_, client) ← currentConnection supervisor
  AmqpLeanIn.Client.send client message

/-- Wait for one message the peer delivered, recovering a read-side transport failure
under the same handle.

A transport failure from `receive` is the read-side loss the root recovers: the operation
asks the root to replace that connection and then waits again on the replacement. A
clean close, a protocol refusal, and any other typed failure are reported unchanged and
do not start a recovery chain. -/
private partial def receiveLoop (supervisor : Supervisor) :
    LeanIn.Task.EAsync Failure AmqpLeanIn.Client.Received := do
  let (generation, client) ← currentConnection supervisor
  let outcome : Except Failure AmqpLeanIn.Client.Received ←
    try
      let received ← AmqpLeanIn.Client.receive client
      pure (.ok received)
    catch failure => pure (.error failure)
  match outcome with
  | .ok received => pure received
  | .error failure =>
      match failure with
      | .transport _ =>
          let _ ← submit supervisor (fun reply => .recover generation reply)
          receiveLoop supervisor
      | _ => throw failure

/-- Wait for one message the peer delivered, recovering read-side connection losses. -/
def receive (supervisor : Supervisor) :
    LeanIn.Task.EAsync Failure AmqpLeanIn.Client.Received :=
  receiveLoop supervisor

/-- Report the ledger of the current connection together with every connection before it.

`settled` accumulates what peer dispositions confirmed on every connection the supervisor
has observed, so a delivery settled before a reconnect is still reported after it, and it
is reported ascending by delivery-number. Numbers restart per connection, so two entries
may share one; those keep the order they were accumulated in.
`outstanding` is the current connection's alone. Reporting one connection's ledger twice
records its entries once, because a connection's delivery-numbers identify its reports; a
replacement connection's numbers restart, so they are merged as new entries rather than
mistaken for the earlier connection's.

When the live client cannot answer because its connection failed, the accumulated settled
ledger is reported with nothing outstanding; any other failure is propagated. -/
def accounting (supervisor : Supervisor) :
    LeanIn.Task.EAsync Failure AmqpLeanIn.Client.Accounting := do
  let impl := implOf supervisor
  let (generation, client) ← currentConnection supervisor
  let outcome : Except Failure AmqpLeanIn.Client.Accounting ←
    try
      let accounting ← AmqpLeanIn.Client.accounting client
      pure (.ok accounting)
    catch failure => pure (.error failure)
  match outcome with
  | .ok accounting =>
      let settled ← ioE (mergeSettled impl.shared generation accounting.settled)
      pure { settled := sortedSettled settled, outstanding := accounting.outstanding }
  | .error failure =>
      match failure with
      | .transport _ | .closed =>
          let settled ← ioE (settledOf impl.shared)
          pure (settledAccounting settled)
      | _ => throw failure

/-- Stop the supervisor under the same handle: mark supervision terminal, make an attempt
in flight observe its stop at the next phase boundary, retire a pending retry delay, wake
a root parked on its command mailbox, and await the root's own teardown. The root answers
any queued operation with the terminal close, closes the current client through the
client's own close path, and reports the ledger; a root that had no current client
reports the accumulated settled ledger with nothing outstanding. -/
def close (supervisor : Supervisor) :
    LeanIn.Task.EAsync Failure AmqpLeanIn.Client.Accounting := do
  let impl := implOf supervisor
  let push ← LeanIn.Task.EAsync.ofAsync (ε := Failure) LeanIn.Task.Async.push
  ioE (impl.shared.atomically do
    let state ← get
    set { state with stopped := true })
  let _ ← ioE (LeanIn.Task.Join.resolveFirst? impl.stop.cell push ())
  let pending? ← ioE (impl.shared.atomically do
    let state ← get
    set { state with backoffCancel := none, backoffRetire := none }
    pure (state.backoffCancel, state.backoffRetire))
  match pending? with
  | (some cancel, some retire) =>
      ioE do
        LeanIn.Task.Cancel.set cancel
        retire
  | _ => pure ()
  ioE (LeanIn.Task.Sync.Channel.close impl.commands)
  LeanIn.Task.Async.await impl.rootTask

end AmqpLeanIn.Supervisor
