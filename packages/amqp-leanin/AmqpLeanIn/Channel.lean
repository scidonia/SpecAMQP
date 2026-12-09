import AmqpLeanIn.Error
import LeanIn.Net.Tcp
import LeanIn.Net.Tls
import LeanIn.Runtime.Clock
import LeanIn.Runtime.Time

/-!
# A connected host-and-port channel

`Channel` is an opaque handle on one connected peer. Its operations connect by
host and port, write a complete buffer, read an exact byte count, and close.

`connect` establishes a verified TLS session over the TCP connection. The
peer's certificate must chain to the trust anchors described by
`ConnectOptions.caFile`, and it must name the `host` the caller requested, so a
session is verified against the requested identity rather than against the
resolved peer address. A TCP connect failure is reported as `.net` and a TLS
establishment failure as `.tls`; once connected, the channel's writes, reads,
and close use the TLS stream, whose I/O failures are also reported as `.tls`.
Closing is the one exception: a close whose stream fails with a primary I/O
error also closes the retained TCP client on the transport channel, and when
that client's owning loop has already been released — the one outcome LeanIn
reports structurally as `.closed` — the connection is reported as `.net`
`closed` rather than as `.tls` `io`. An ordinary TLS close I/O failure keeps
`.tls` `io`. Failures are reported on the typed `AmqpLeanIn.Error` channel.

A connection carries a caller budget and a caller stop through
`ConnectOptions`. A budget bounds the whole connection — name resolution, TCP
connect, and TLS establishment — and an expired budget reports `.net`
`deadline`. A resolved stop means no Channel is handed out: a stop already
resolved returns `.net` `cancelled` before any connection work, and one
resolved during native TCP or TLS work lets that work finish — a late client or
established stream is closed — and then reports `.net` `cancelled`. A native
phase failure the stop observes keeps its own carrier, and a failed cleanup
close is reported as `.net` `io` naming both failures.

A read or a write may carry a caller budget and a caller stop through
`OperationOptions`. A read's budget bounds the whole `readExact` call rather
than each accumulated chunk: it is measured once when the read starts, and each
chunk waits only for the milliseconds still owed. A write's budget is one whole
budget for the caller's wait for its send, enforced by `Runtime.withTimeout`
over a wait-only race with a separately spawned send task, and a stop interrupts
that same wait. The write's TLS send runs as the channel's own child task: the
budget and stop never cancel that child, and after either fires the channel is
torn down — beginning with its `open` → `closing` transition, before any other
cleanup — and the child is still awaited, so an interrupted send is never
orphaned and may already have put bytes on the wire. A budget or stop that
interrupts a read or write takes the channel out of service, and the triggering
operation — a read or a write — reports the interruption as `.net` `deadline`
or `cancelled` when the channel's close succeeds, or, when the close itself
fails, as `.net` `io` naming both the trigger and the close failure. A send
that fails with a TLS I/O error is terminal too, though nothing interrupted it:
when no other operation has taken the channel out of service yet, the channel's
close begins at once, and the write reports that `.tls` `io` failure — or `.net`
`closed` when the retained client's typed close reports its owning loop already
released. When a close, a deadline, a stop, or a cancellation has already taken
the channel out of service, the write joins the teardown that operation started
— it never starts a second one — and reports `.net` `closed`, because the
channel was already terminal; the earlier operation still reports its own
close, deadline, or cancellation result. Either way every later read or write
is refused.
Closing is bounded as the package README describes: a stream that cannot become
quiet within the bound reports an I/O close error and may be retained rather
than reclaimed, so the channel does not promise resource reclamation on that path.
The channel also keeps the TCP client its session was established over, and a
stream close that fails with a primary I/O error is followed by that client's
typed transport close: a client whose owning loop has been released is reported
there as `.closed`, and only that outcome replaces the stream's failure, so the
close reports `.net` `closed` and an interruption it triggered names that
closed outcome beside the trigger. A transport close that succeeds, or fails
with any other error, leaves the stream's own failure as the close's outcome.
Every later read or write on the same handle reports `.net` `closed`.

The channel is closed at most once. The first operation to take the channel out
of service starts the channel's own teardown task, and the close's shared
completion is installed before that task can run; an explicit `close` or a read
or write interruption that arrives while it runs waits for the completion and
shares its outcome: a successful close keeps the interruption that triggered it
as that operation's result, and a failed close is retained, so a later `close`
reports that failure instead of a success the teardown never reached. A caller
cancelled while it waits abandons only its own wait, never the teardown.
-/

namespace AmqpLeanIn.Channel

/-- The channel's lifecycle: usable, being torn down with the shared completion
of its single close, or terminally closed with the close's retained outcome
(`none` for a successful close, the teardown's own failure otherwise). The
transition out of `open` happens before the TLS stream is closed, so a later
read or write is refused without touching the stream.

The channel's retained TCP client lives here and nowhere else. It is the client
the TLS session was established over, kept for typed teardown only: when closing
the stream fails with a primary I/O error, that client's transport close reports
whether its owning loop has been released. The `open` → `closing` transition
carries it to the one caller that owns the close, and the terminal `closed`
state drops it. -/
private inductive Lifecycle where
  | open (client : LeanIn.Net.Tcp.Client)
  | closing (client : LeanIn.Net.Tcp.Client)
      (result : LeanIn.Task.Join (Option LeanIn.Net.Error))
  | closed (failure : Option LeanIn.Net.Error)

/-- A connected peer. The constructor is private; only `connect` creates one. -/
structure Channel where
  private mk ::
  /-- The verified TLS session whose reads and writes the channel performs. -/
  private stream : LeanIn.Net.Tls.Stream
  /-- The clock supplied at connect, used for read and write deadline races;
  `none` selects the live clock. -/
  private raceClock : Option LeanIn.Runtime.Clock
  /-- The runtime registrations the read races use. -/
  private hooks : LeanIn.Runtime.Hooks
  /-- The channel's lifecycle; `closing` carries the retained TCP client and
  the shared completion of its single close. -/
  private lifecycle : Std.Mutex Lifecycle

/-- Options for an operation on a connected channel. -/
structure OperationOptions where
  /-- Budget for the whole operation; `none` means no caller deadline.

  `Channel.readExact` measures this budget once, when the read starts, and each
  accumulated chunk waits only for the milliseconds still owed, so a peer that
  delivers one chunk in many pieces cannot extend the read past it.
  `Channel.write` measures it once, when the write starts, as one budget for the
  caller's wait for the write's send; the deadline is armed with
  `Runtime.withTimeout` over a wait-only wrapper of that send, so it does not
  bound or cancel the send itself. This option is currently ignored by
  `Channel.close`. -/
  timeout : Option Std.Time.Millisecond.Offset := none
  /-- Resolving this task cancels the operation.

  For `Channel.readExact` a stop is terminal: the channel is taken out of
  service and the read reports `.net` `cancelled` when the close succeeds,
  `.net` `io` naming the close's failure when it does not. For `Channel.write`
  it interrupts only the caller's wait for the send: the send child is not
  cancelled, and the write reports that interruption, or that close failure,
  by the same rule. This option is currently ignored by `Channel.close`. -/
  stop : Option (LeanIn.Task.Task Unit) := none

/-- Options for `connect`. -/
structure ConnectOptions where
  /-- CA bundle added to the platform's default trust roots, or `none` to use
  the platform defaults alone.

  When the platform default paths load, this file is added to that store rather
  than replacing it. When they cannot be loaded, this file is the sole trust
  anchor: `none` then leaves no anchor, and the handshake fails. -/
  caFile : Option System.FilePath := none
  /-- A whole-connection budget, or `none` for the library's per-phase bounds.

  With `some budget`, the total time for name resolution, TCP connect, and TLS
  establishment is measured from `connect` entry with the live monotonic clock,
  and each phase runs with only the milliseconds still owed; an expired budget
  reports `.net` `deadline`. With `none`, each LeanIn phase keeps its own
  10,000 ms bound, and a TLS handshake that reaches that bound stays `.tls`
  `timeout`. `ConnectOptions.clock` is not this clock. -/
  timeout : Option Std.Time.Millisecond.Offset := none
  /-- Resolving this task cancels the connection attempt.

  No Channel is handed out. A stop already resolved at entry returns `.net`
  `cancelled` before any connection work. A stop resolved during native TCP or
  TLS work does not cancel or race that work: `connect` observes it to its own
  phase bound or the remaining budget, closes a late TCP client or established
  TLS stream, and then reports `.net` `cancelled`. A native phase failure the
  stop observes keeps its own carrier, and a failed cleanup close reports `.net`
  `io` naming both the cancellation and the close failure; a TLS establishment
  failure keeps `.tls` with its embedded cleanup message. -/
  stop : Option (LeanIn.Task.Task Unit) := none
  /-- Clock used for the channel's read and write deadline races; `none`
  selects the live clock.

  The clock is carried into the `Channel` that `connect` returns and is not
  used while connecting. -/
  clock : Option LeanIn.Runtime.Clock := none

/-- A TCP-level computation whose failure is reported as `.net`, the channel's
transport carrier. -/
private def mapNetError {α : Type} (work : LeanIn.Task.EAsync LeanIn.Net.Error α) :
    LeanIn.Task.EAsync AmqpLeanIn.Error α :=
  ⟨fun k ctx => work.step (fun result ctx' =>
    match result with
    | .ok value => k (.ok value) ctx'
    | .error error => k (.error (.net error)) ctx') ctx⟩

/-- One established-stream failure on the channel's error carrier: its I/O
failures are `.tls`, the channel's TLS carrier, while the stream's state
outcomes — deadline, cancellation, close and busy — keep their `.net` carrier,
as do the other transport constructors. -/
private def streamError : LeanIn.Net.Error → AmqpLeanIn.Error
  | .io message => .tls (.io message)
  | error => .net error

/-- An established TLS-stream computation: its failures are reported through
`streamError`. -/
private def mapStreamError {α : Type} (work : LeanIn.Task.EAsync LeanIn.Net.Error α) :
    LeanIn.Task.EAsync AmqpLeanIn.Error α :=
  ⟨fun k ctx => work.step (fun result ctx' =>
    match result with
    | .ok value => k (.ok value) ctx'
    | .error error => k (.error (streamError error)) ctx') ctx⟩

/-- The underlying `Except` of a computation, so a failure can be handled where
the monad would otherwise short-circuit. -/
private def capture {ε α : Type} (work : LeanIn.Task.EAsync ε α) :
    LeanIn.Task.EAsync AmqpLeanIn.Error (Except ε α) :=
  ⟨fun k ctx => work.step (fun result ctx' => k (.ok result) ctx') ctx⟩

/-- Run an `IO` action on the channel's error carrier. -/
private def liftIO {α : Type} (act : IO α) : LeanIn.Task.EAsync AmqpLeanIn.Error α :=
  LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.ofIO act)

/-- A stop handle that is never resolved: a read without a caller stop has
nothing to observe. -/
private def neverStop : IO (LeanIn.Task.Task Unit) := do
  return ⟨← LeanIn.Task.Join.new, ← LeanIn.Task.Cancel.new⟩

/-- Whether the caller's stop handle has been resolved. A read that the stream
reports as closed still owes its own cancellation when the stop had already
fired; the handle's cell is its single resolution point, so it is read under its
own lock instead of being awaited. -/
private def stopResolved (stop : LeanIn.Task.Task Unit) : IO Bool :=
  stop.cell.lock.atomically do
    return (← get).1.isSome

/-- Whether the channel has left `open`, so an operation starting now is
refused. -/
private def isTerminalIO (channel : Channel) : IO Bool :=
  channel.lifecycle.atomically do
    match ← get with
    | .open _ => return false
    | .closing _ _ => return true
    | .closed _ => return true

/-- What a caller of `beginTeardown` learned: the close already finished with
this outcome, a close is in flight with this shared completion to await, or this
caller owns the close — with the retained client that close needs — and must
start it with the installed completion. -/
private inductive CloseClaim where
  | finished (failure : Option LeanIn.Net.Error)
  | waiting (result : LeanIn.Task.Join (Option LeanIn.Net.Error))
  | owner (client : LeanIn.Net.Tcp.Client)
      (result : LeanIn.Task.Join (Option LeanIn.Net.Error))

/-- Take the channel out of service and report whether this caller owns the
single close. A caller that finds the channel `open` installs the close's shared
completion in the same atomic step, so no second caller can claim the close
before that completion exists; a caller that finds `.closing` awaits the
installed completion, and one that finds `.closed` reuses the retained
outcome. -/
private def beginTeardown (channel : Channel) : IO CloseClaim := do
  let fresh ← LeanIn.Task.Join.new (α := Option LeanIn.Net.Error)
  channel.lifecycle.atomically do
    match ← get with
    | .closed failure => return .finished failure
    | .closing _ result => return .waiting result
    | .open client =>
        set (Lifecycle.closing client fresh)
        return .owner client fresh

/-- Record the close's outcome as the channel's terminal state. -/
private def finishTeardown (channel : Channel) (failure : Option LeanIn.Net.Error) : IO Unit :=
  channel.lifecycle.atomically do set (Lifecycle.closed failure)

/-- Await a shared completion, registering this caller's continuation on the
cell. A caller cancelled while parked abandons only its own wait: the
continuation carries the caller's token, so it is skipped, and the close it was
waiting for is unaffected. -/
private def awaitResult {α : Type} (result : LeanIn.Task.Join α) :
    LeanIn.Task.EAsync AmqpLeanIn.Error α :=
  ⟨fun k ctx =>
    LeanIn.Task.Join.onReady result ctx (fun value ctx' => k (.ok value) ctx')⟩

/-- The teardown's own outcome. The TLS stream is closed first and its failure
is kept. A primary `.io` from that close is a wire-level failure, so the
retained TCP client is closed on the transport channel as well: LeanIn reports a
client whose owning loop has been released as `.closed`, and only that
structural outcome replaces the stream's failure, because it says the loop was
already gone rather than that a live session's close failed. A transport close
that succeeds, or fails with any other error — a live session's `.io` included —
leaves the stream's own failure standing. -/
private def closeOutcome (channel : Channel) (client : LeanIn.Net.Tcp.Client) :
    LeanIn.Task.EAsync AmqpLeanIn.Error (Option LeanIn.Net.Error) := do
  match ← capture (LeanIn.Net.Tls.close channel.stream) with
  | .ok () => pure none
  | .error streamFailure =>
      match streamFailure with
      | .io _ => do
          match ← capture (LeanIn.Net.Tcp.transport.close client) with
          | .error .closed => pure (some .closed)
          | _ => pure (some streamFailure)
      | _ => pure (some streamFailure)

/-- The channel's single teardown: close the TLS stream once, record the outcome
as the channel's terminal state, and publish it to every caller parked on the
shared completion. It runs as the channel's own spawned task, so cancelling a
caller — one that started the close included — cannot cancel it or strand the
channel in `.closing`. -/
private def teardownWorker (channel : Channel) (client : LeanIn.Net.Tcp.Client)
    (result : LeanIn.Task.Join (Option LeanIn.Net.Error)) :
    LeanIn.Task.EAsync AmqpLeanIn.Error (Option LeanIn.Net.Error) := do
  let failure ← closeOutcome channel client
  liftIO (finishTeardown channel failure)
  let push ← LeanIn.Task.EAsync.ofAsync LeanIn.Task.Async.push
  liftIO (LeanIn.Task.Join.resolve result push failure)
  return failure

/-- Make the channel's `open` → `closing` transition and, when this caller owns
the close, spawn the channel's single teardown task before returning, so the
close is under way before the caller does any other cleanup. -/
private def beginRunTeardown (channel : Channel) :
    LeanIn.Task.EAsync AmqpLeanIn.Error CloseClaim := do
  match ← liftIO (beginTeardown channel) with
  | .finished failure => return .finished failure
  | .waiting result => return .waiting result
  | .owner client result => do
      let _ ← LeanIn.Task.MonadAsync.spawn (teardownWorker channel client result)
      return .owner client result

/-- Await the completion of a close that `beginRunTeardown` began, or reuse a
finished close's retained outcome. -/
private def awaitClaim (claim : CloseClaim) :
    LeanIn.Task.EAsync AmqpLeanIn.Error (Option LeanIn.Net.Error) :=
  match claim with
  | .finished failure => pure failure
  | .waiting result | .owner _ result => awaitResult result

/-- Report the close's outcome to a caller: a finished close is reused, an
in-flight one is awaited, and a channel still `open` gets the channel's single
teardown task. The shared completion is installed by the claim's atomic
transition, which precedes the worker, so cancelling a caller can abandon only
that caller's wait and never the close itself. -/
private def runTeardown (channel : Channel) :
    LeanIn.Task.EAsync AmqpLeanIn.Error (Option LeanIn.Net.Error) := do
  awaitClaim (← beginRunTeardown channel)

/-- The milliseconds still owed to a read whose budget began at `startNs`,
rounded up so a wait does not end before the deadline it stands for. An expired
budget is clamped to zero instead of being handed to the stream as a negative
wait. -/
private def remainingOffset (nowNs startNs : Nat)
    (budget : Std.Time.Millisecond.Offset) : Std.Time.Millisecond.Offset :=
  let leftNs : Int := budget.toInt * 1000000 - Int.ofNat (nowNs - startNs)
  if leftNs ≤ 0 then
    Std.Time.Millisecond.Offset.ofNat 0
  else
    Std.Time.Millisecond.Offset.ofNat (Int.toNat ((leftNs + 999999) / 1000000))

/-- A transport failure rendered as text, so a terminal-close failure can be
reported beside the interruption that triggered it without widening the error
sum and without a `Repr` instance. -/
private def netText : LeanIn.Net.Error → String
  | .connect message => s!"connect: {message}"
  | .dns message => s!"dns: {message}"
  | .deadline => "deadline"
  | .cancelled => "cancelled"
  | .busy => "busy"
  | .closed => "closed"
  | .io message => s!"io: {message}"

/-- The error that ends an interrupted operation. The trigger is always
reported: a close that succeeds leaves the interruption as the result, and a
close that fails reports both failures — the interruption it was cleaning up
after and the close's own error — on the `.net` `io` carrier, so neither is
discarded. The interruption is never replaced by `.net` `closed`. -/
private def terminalError (primary : String) (interruption : LeanIn.Net.Error)
    (cleanup : Option LeanIn.Net.Error) : AmqpLeanIn.Error :=
  match cleanup with
  | none => .net interruption
  | some failure =>
      .net (.io s!"{primary}; closing the TLS stream also failed: {netText failure}")

/-- End a read that a caller budget or stop interrupted. The close runs once,
whether this read starts it or waits for one already in progress. -/
private def interrupt {α : Type} (channel : Channel) (primary : String)
    (interruption : LeanIn.Net.Error) : LeanIn.Task.EAsync AmqpLeanIn.Error α := do
  let cleanup ← runTeardown channel
  throw (terminalError primary interruption cleanup)

/-- Await the independent send child of a write. A write that a caller budget or
stop interrupted still awaits it after the channel's teardown, so closing the
stream can unblock the send and no child is orphaned. The child's own outcome is
not reported: the caller's trigger is the write's result. -/
private def awaitSend (sent : LeanIn.Task.Task (Except AmqpLeanIn.Error Unit)) :
    LeanIn.Task.EAsync AmqpLeanIn.Error Unit := do
  let _ ← LeanIn.Task.MonadAwait.await sent
  return ()

/-- End a write that a caller budget or stop interrupted. The channel's
teardown begins first — the `open` → `closing` transition and, when this caller
owns it, the teardown task — so the close is under way before anything else and
can unblock the send. The losing wait arms are retired only after that
transition, and the send child is always awaited so it is never orphaned. The
trigger is the write's result unless the close itself failed, in which case both
failures are reported. -/
private def interruptWrite {α : Type} (channel : Channel)
    (sent : LeanIn.Task.Task (Except AmqpLeanIn.Error Unit))
    (retire : LeanIn.Task.EAsync AmqpLeanIn.Error Unit)
    (primary : String) (interruption : LeanIn.Net.Error) :
    LeanIn.Task.EAsync AmqpLeanIn.Error α := do
  let claim ← beginRunTeardown channel
  let _ ← retire
  let cleanup ← awaitClaim claim
  awaitSend sent
  throw (terminalError primary interruption cleanup)

/-- End a write whose send itself failed. A TLS I/O failure is terminal for the
channel, but the write owns that outcome only when it takes the channel out of
service. It claims the channel before doing any other cleanup — the `open` →
`closing` transition and, when this caller owns it, the teardown task — then
retires the losing wait arms and awaits the claimed teardown. A teardown this
write owns closes the stream, following a primary I/O failure there with the
retained TCP client: only that client's typed `.closed` outcome, the structural
sign that its owning loop was already released, replaces the send's failure
with `.net` `closed`, while every other teardown outcome keeps the send's own
`.tls` `io` failure, which is what a live stream's close that fails reports. A
write that instead finds the channel already taken out of service — by a close,
a deadline, a stop, or a cancellation — joins that teardown, never starting
another, and reports `.net` `closed`, because the channel was already
terminal: the later send error must not override the earlier winner, which
still reports its own result. Any other send failure leaves the channel as it
was and is reported unchanged. The caller's trigger has already lost — a
budget or stop ending the wait takes the `interruptWrite` path instead — so a
send outcome the write owns is what it reports. -/
private def writeFailure {α : Type} (channel : Channel)
    (retire : LeanIn.Task.EAsync AmqpLeanIn.Error Unit)
    (failure : AmqpLeanIn.Error) : LeanIn.Task.EAsync AmqpLeanIn.Error α := do
  match failure with
  | .tls (.io message) => do
      let claim ← beginRunTeardown channel
      let _ ← retire
      match claim with
      | .owner _ result =>
          match ← awaitResult result with
          | some .closed => throw (.net .closed)
          | _ => throw (.tls (.io message))
      | .waiting result => do
          let _ ← awaitResult result
          throw (.net .closed)
      | .finished _ =>
          throw (.net .closed)
  | _ => do
      let _ ← retire
      throw failure

/-- Which side ended the wait for one native connection phase. -/
private inductive PhaseWake where
  | done
  | stopped

/-- Run one native connection phase and, when a stop is supplied, run it as its
own child task and wait for either that child or the stop.

Without a stop the phase runs directly: there is nothing to race. With a stop,
the native child is never cancelled or raced: `select` leaves its loser
untouched, both wait arms are auxiliary spawned waits that a winner retires, and
the child itself is always awaited afterwards, so a stop that wins is observed
only once the native operation has reached its own phase bound or the remaining
caller budget. The result says whether the stop won and carries the child's own
outcome. -/
private def awaitConnectPhase {ε α : Type}
    (work : LeanIn.Task.Async (Except ε α)) (stop : Option (LeanIn.Task.Task Unit)) :
    LeanIn.Task.EAsync AmqpLeanIn.Error (Bool × Except ε α) := do
  match stop with
  | none => do
      let result ← LeanIn.Task.EAsync.ofAsync work
      return (false, result)
  | some stop => do
      let native ← LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.spawn work)
      let nativeWake ← LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.spawn (do
        let _ ← LeanIn.Task.Async.await native
        return PhaseWake.done))
      let stopWake ← LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.spawn (do
        let _ ← LeanIn.Task.Async.await stop
        return PhaseWake.stopped))
      let (winner, _) ←
        LeanIn.Task.EAsync.ofAsync (LeanIn.Task.select nativeWake [stopWake])
      -- Both wait arms are auxiliary: retiring them never touches the native
      -- child, which is awaited below and never cancelled.
      let push ← LeanIn.Task.EAsync.ofAsync LeanIn.Task.Async.push
      liftIO (LeanIn.Task.Task.cancel nativeWake push .done)
      liftIO (LeanIn.Task.Task.cancel stopWake push .stopped)
      let result ← LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.await native)
      return (winner != 0, result)

/-- The milliseconds still owed on the caller's whole-connection budget, or
`none` when the caller supplied none. -/
private def connectRemaining (clock : LeanIn.Runtime.Clock) (started? : Option Nat)
    (budget? : Option Std.Time.Millisecond.Offset) :
    LeanIn.Task.EAsync AmqpLeanIn.Error (Option Std.Time.Millisecond.Offset) := do
  match budget?, started? with
  | some budget, some started => do
      let now ← liftIO clock.now
      pure (some (remainingOffset now started budget))
  | _, _ => pure none

/-- Whether a remaining budget has run out; no caller budget never expires. -/
private def budgetExpired (budget? : Option Std.Time.Millisecond.Offset) : Bool :=
  match budget? with
  | some left => decide (left.toInt ≤ 0)
  | none => false

/-- Close a TCP client that a stop or an expired budget left behind, keeping the
close's own failure as text so it can be named beside the connection trigger. -/
private def closeLateClient (client : LeanIn.Net.Tcp.Client) :
    LeanIn.Task.EAsync AmqpLeanIn.Error (Option String) := do
  match ← capture (LeanIn.Net.Tcp.close client) with
  | .ok () => pure none
  | .error error => pure (some (toString error))

/-- The result of a connection stopped or expired after its TCP client was
established: the trigger, or the `.net` `io` failure naming both the trigger and
the explicit close that failed. -/
private def lateClientError (cleanup : Option String) (primary : String)
    (trigger : LeanIn.Net.Error) : AmqpLeanIn.Error :=
  match cleanup with
  | none => .net trigger
  | some message =>
      .net (.io s!"{primary}; closing the TCP client also failed: {message}")

/-- Close a TLS stream established after a stop or an expired budget, keeping
the stream's own failure for the trigger/cleanup aggregate. -/
private def closeLateStream (stream : LeanIn.Net.Tls.Stream) :
    LeanIn.Task.EAsync AmqpLeanIn.Error (Option LeanIn.Net.Error) := do
  match ← capture (LeanIn.Net.Tls.close stream) with
  | .ok () => pure none
  | .error error => pure (some error)

/-- The public result of a TLS establishment outcome. `.timeout` is the caller's
whole-connection budget only when one was supplied; without one it is the
library handshake's own `.tls` `timeout`. Every other TLS failure keeps the
`.tls` carrier and its embedded cleanup message. -/
private def tlsConnectError (budget? : Option Std.Time.Millisecond.Offset) :
    LeanIn.Net.Tls.Error → AmqpLeanIn.Error
  | .timeout =>
      match budget? with
      | some _ => .net .deadline
      | none => .tls .timeout
  | error => .tls error

/-- Connect to `host` on `port` and verify the peer's certificate against the
trust anchors described by `ConnectOptions.caFile`. The requested `host` is the
identity the certificate must name, so an IP literal is verified as an address
and a host name as a host name (and sent as SNI).

`options.timeout` is one live-monotonic budget for the whole connection: name
resolution, TCP connect, and TLS establishment each run with only the
milliseconds still owed, and an expired budget reports `.net` `deadline`.
Without a caller budget, each LeanIn phase keeps its own 10,000 ms bound.

`options.stop` means no Channel is handed out. A stop already resolved at entry
returns `.net` `cancelled` before connection work. A stop resolved during
native TCP or TLS work does not cancel or race that work: `connect` observes it
to its own phase bound or the remaining budget, closes a late TCP client or
established TLS stream, and then reports `.net` `cancelled`. A native phase
failure the stop observes keeps its own carrier, and a failed cleanup close
reports `.net` `io` naming both the cancellation and the close failure; a TLS
establishment failure keeps `.tls` with its embedded cleanup message.
`options.clock`, when supplied, is carried into the returned channel and used
for its read and write deadline races; it is not the connection clock.
-/
def connect (host : String) (port : UInt16)
    (options : ConnectOptions := {}) : LeanIn.Task.EAsync AmqpLeanIn.Error Channel := do
  -- One live-monotonic budget for the whole connection; `options.clock` is
  -- reserved for the returned channel's read and write races.
  let hooks ← liftIO LeanIn.Runtime.Hooks.new
  let clock := LeanIn.Runtime.Clock.live hooks
  let started? ←
    match options.timeout with
    | some _ => do
        let now ← liftIO clock.now
        pure (some now)
    | none => pure none
  match options.stop with
  | some stop =>
      if ← liftIO (stopResolved stop) then throw (.net .cancelled) else pure ()
  | none => pure ()
  -- An already-expired budget starts no connection work at all.
  let tcpBudget? ← connectRemaining clock started? options.timeout
  match tcpBudget? with
  | some left =>
      if left.toInt ≤ 0 then throw (.net .deadline) else pure ()
  | none => pure ()
  let tcpWork :=
    match tcpBudget? with
    | some left => LeanIn.Net.Tcp.connectHost host port left
    | none => LeanIn.Net.Tcp.connectHost host port
  let (tcpStopped, tcpResult) ← awaitConnectPhase (mapNetError tcpWork) options.stop
  let client ←
    match tcpResult with
    | .ok client => pure client
    | .error error => throw error
  if tcpStopped then do
    let cleanup ← closeLateClient client
    throw (lateClientError cleanup "the connection was cancelled" .cancelled)
  else do
    -- A stop resolved after the TCP phase but before the TLS work leaves a
    -- connected client to close instead of starting an unwanted handshake.
    let stopped ←
      match options.stop with
      | some stop => liftIO (stopResolved stop)
      | none => pure false
    if stopped then do
      let cleanup ← closeLateClient client
      throw (lateClientError cleanup "the connection was cancelled" .cancelled)
    else do
      let tlsBudget? ← connectRemaining clock started? options.timeout
      if budgetExpired tlsBudget? then do
        let cleanup ← closeLateClient client
        throw (lateClientError cleanup "the connection deadline expired" .deadline)
      else do
        let config : LeanIn.Net.Tls.Config := { caFile := options.caFile }
        let tlsWork :=
          match tlsBudget? with
          | some left => LeanIn.Net.Tls.start client host config left
          | none => LeanIn.Net.Tls.start client host config
        let (tlsStopped, tlsResult) ← awaitConnectPhase tlsWork options.stop
        match tlsResult with
        | .error error =>
            -- `Tls.start` takes ownership of `client` on every outcome: each
            -- failure path closes the socket and appends that cleanup failure
            -- to the establishment error, so there is nothing left to close
            -- here and the failure is reported without parsing its text.
            throw (tlsConnectError options.timeout error)
        | .ok stream =>
            if tlsStopped then do
              let cleanup ← closeLateStream stream
              throw (terminalError "the connection was cancelled" .cancelled cleanup)
            else do
              -- A handshake may report success in the instant its budget ends;
              -- such a stream is closed instead of being handed out.
              let left? ← connectRemaining clock started? options.timeout
              if budgetExpired left? then do
                let cleanup ← closeLateStream stream
                throw (terminalError "the connection deadline expired" .deadline cleanup)
              else do
                -- A stop resolved after the phase wait but before the hand-off
                -- still wins: close the stream instead of returning a Channel.
                let stopped ←
                  match options.stop with
                  | some stop => liftIO (stopResolved stop)
                  | none => pure false
                if stopped then do
                  let cleanup ← closeLateStream stream
                  throw (terminalError "the connection was cancelled" .cancelled cleanup)
                else do
                  let lifecycle : Std.Mutex Lifecycle ← liftIO (Std.Mutex.new (.open client))
                  return ⟨stream, options.clock, hooks, lifecycle⟩

/-- What ended a write's wait for its send: the send itself or the caller's stop
handle. The caller's deadline is not a `WriteWake`: `Runtime.withTimeout`
reports it by returning `none` from the wait it wraps. -/
private inductive WriteWake where
  | sent (result : Except AmqpLeanIn.Error Unit)
  | cancelled

/-- Retire the auxiliary wait arms a write no longer needs: the wait-only send
wrapper and the stop watcher. Neither is the send child, so cancelling them
never cancels the send itself. Cancelling an arm sets its token, so a stop
watcher's later resolution is skipped and a send wrapper's completion is
ignored instead of resolving after the write has returned. The deadline timer
needs no arm here: `Runtime.withTimeout` arms it with its own cancellation token
and sets that token when either arm wins. -/
private def retireWriteWaiters (hSent : LeanIn.Task.Task WriteWake)
    (stopArm : Option (LeanIn.Task.Task WriteWake)) :
    LeanIn.Task.EAsync AmqpLeanIn.Error Unit := do
  let push ← LeanIn.Task.EAsync.ofAsync LeanIn.Task.Async.push
  liftIO (LeanIn.Task.Task.cancel hSent push .cancelled)
  match stopArm with
  | some handle => liftIO (LeanIn.Task.Task.cancel handle push .cancelled)
  | none => pure ()

/-- Write the complete `bytes` buffer.

A channel that has been taken out of service — closing or closed — refuses the
write with `.net` `closed`.

The TLS send runs as the channel's own child task. `options.timeout` is one
whole budget for the caller's wait for that send, measured once when the write
starts and enforced by `Runtime.withTimeout` over a wait-only wrapper of the
send child — never over the send itself — while `options.stop` interrupts that
same wait; neither cancels the send child. When either fires, the channel's
teardown begins at once, so the `.closing` transition happens before any other
cleanup, the losing wait arms are retired, and the send child is still awaited,
so it is never orphaned. The trigger is terminal for the channel: the write
reports `.net` `deadline` or `.net` `cancelled` when the close succeeds, or
`.net` `io` naming both the trigger and the close's failure when it does not,
and every later read or write reports `.net` `closed`. An interrupted send may
already have put bytes on the wire; the trigger is not a claim that nothing was
sent and not a `close_notify`.

A send that fails with a TLS I/O error is terminal too, though nothing
interrupted it. When this write is the first to take the channel out of
service, the teardown is the channel's single close, begun before the write
does any other cleanup: it closes the stream, follows a primary I/O failure
there with the retained TCP client on the transport channel, and only that
client's typed `.closed` outcome — its owning loop was already released —
replaces the send's failure, so the write reports `.net` `closed`, while any
other teardown outcome leaves the send's `.tls` `io` failure standing. When a
close, a deadline, a stop, or a cancellation has already taken the channel out
of service, the write instead joins that teardown without starting another and
reports `.net` `closed`: the channel was already terminal, so the later send
error does not override the operation that took it there, which still reports
its own result. Either way every later read or write reports `.net` `closed`.
Any other send failure leaves the channel as it was and is reported unchanged. -/
def write (channel : Channel) (bytes : ByteArray)
    (options : OperationOptions := {}) : LeanIn.Task.EAsync AmqpLeanIn.Error Unit := do
  if ← liftIO (isTerminalIO channel) then
    throw (.net .closed)
  else do
    -- The caller's budget starts with the write, before the send child runs, so
    -- it covers the whole wait rather than only the time after the timer arms.
    let clockStart ←
      match options.timeout with
      | some _ =>
          let clock := channel.raceClock.getD (LeanIn.Runtime.Clock.live channel.hooks)
          let started ← liftIO clock.now
          pure (some (clock, started))
      | none => pure none
    let sent ← LeanIn.Task.MonadAsync.spawn
      (mapStreamError (LeanIn.Net.Tls.sendAll channel.stream #[bytes]))
    let deadline? ←
      match options.timeout, clockStart with
      | some budget, some (clock, started) =>
          pure (some (clock, remainingOffset (← liftIO clock.now) started budget))
      | _, _ => pure none
    match options.timeout, options.stop with
    | none, none =>
        -- Nothing bounds the caller's wait: only the send's own outcome can end
        -- it, and it is still awaited on its own (never the caller's) token.
        -- The send's handle carries its `Except` as the value, so the wait is
        -- the join-aware await; `writeFailure` classifies the send's failure.
        -- A `.tls` `io` failure reports `.net` `closed` when the channel was
        -- already taken out of service or the retained client's typed close
        -- reports `.closed`; any other failure is rethrown unchanged.
        match ← LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.await sent) with
        | .ok () => pure ()
        | .error error => writeFailure channel (pure ()) error
    | _, _ => do
        let expired :=
          match deadline? with
          | some (_, left) => decide (left.toInt ≤ 0)
          | none => false
        if expired then
          interruptWrite channel sent (pure ())
            "the write deadline expired" .deadline
        else do
          -- The racing arm is a wait-only wrapper over the send's join cell,
          -- never the send child itself: `Runtime.withTimeout` cancels the
          -- computation it is given, so the send must not be that computation.
          let hSent : LeanIn.Task.Task WriteWake ←
            LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.spawn (do
              let result ← LeanIn.Task.Async.await sent
              return WriteWake.sent result))
          let stopArm ←
            match options.stop with
            | some stop => do
                let arm : LeanIn.Task.Async WriteWake := do
                  let _ ← LeanIn.Task.Async.await stop
                  return .cancelled
                let handle ← LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.spawn arm)
                pure (some handle)
            | none => pure none
          -- The caller's wait is a selection over the send wrapper and the stop
          -- watcher; the deadline, when there is one, is `Runtime.withTimeout`
          -- over that selection, so it is armed on the clock as a timer that
          -- cancels only the selection and never the send child. Both wait arms
          -- are auxiliary, so a loser is cancelled after a winner.
          let waitWake : LeanIn.Task.Async WriteWake :=
            match stopArm with
            | some stopHandle => do
                let (_, wake) ← LeanIn.Task.select hSent [stopHandle]
                return wake
            | none => LeanIn.Task.Async.await hSent
          let retire := retireWriteWaiters hSent stopArm
          let wake ←
            match deadline? with
            | some (clock, left) => do
                let outcome ← LeanIn.Task.EAsync.ofAsync
                  (LeanIn.Runtime.withTimeout clock left waitWake)
                match outcome with
                | some wake => pure wake
                | none =>
                    interruptWrite channel sent retire
                      "the write deadline expired" .deadline
            | none => LeanIn.Task.EAsync.ofAsync waitWake
          match wake with
          | .sent result =>
              match result with
              | .ok () => do
                  let _ ← retire
                  pure ()
              | .error error => writeFailure channel retire error
          | .cancelled =>
              interruptWrite channel sent retire
                "the write was cancelled" .cancelled

/-- Accumulate successive stream reads into a buffer reserved for the requested
byte count until `remaining` bytes have arrived. Each chunk waits only for the
milliseconds still owed on `timeout`, measured from `started`, so one budget
covers the whole read; a stop or an exhausted budget takes the channel out of
service and reports the interruption. -/
private partial def readExactGo (channel : Channel) (clock : LeanIn.Runtime.Clock)
    (stop : LeanIn.Task.Task Unit) (timeout : Option Std.Time.Millisecond.Offset)
    (started : Option Nat) (remaining : Nat) (acc : ByteArray) :
    LeanIn.Task.EAsync AmqpLeanIn.Error ByteArray := do
  if remaining == 0 then
    return acc
  else do
    let deadline ←
      match timeout, started with
      | some budget, some start => do
          let now ← liftIO clock.now
          let left := remainingOffset now start budget
          if left.toInt ≤ 0 then
            interrupt channel "the read deadline expired" .deadline
          else
            pure (some left)
      | _, _ => pure none
    let request := UInt64.ofNat (min remaining 65536)
    match ← capture (mapStreamError
        (LeanIn.Net.Tls.recvSized? channel.stream request channel.hooks clock stop deadline)) with
    | .ok none =>
        interrupt channel "the read was cancelled" .cancelled
    | .ok (some none) =>
        throw (.tls (.io
          "AmqpLeanIn.Channel.readExact: the peer closed before the requested byte count was read"))
    | .ok (some (some chunk)) =>
        if chunk.isEmpty then
          throw (.tls (.io
            "AmqpLeanIn.Channel.readExact: a read returned no bytes before the requested byte count was read"))
        else do
          let taken := min remaining chunk.size
          readExactGo channel clock stop timeout started (remaining - taken)
            (chunk.copySlice 0 acc acc.size taken)
    | .error (.net .closed) =>
        -- A close that won the stream's readiness race must not replace this
        -- read's own trigger: an exhausted budget or an already resolved stop
        -- is reported instead, sharing whatever outcome that close recorded.
        let expired ←
          match timeout, started with
          | some budget, some start => do
              let now ← liftIO clock.now
              pure (decide ((remainingOffset now start budget).toInt ≤ 0))
          | _, _ => pure false
        if expired then
          interrupt channel "the read deadline expired" .deadline
        else if ← liftIO (stopResolved stop) then
          interrupt channel "the read was cancelled" .cancelled
        else
          throw (.net .closed)
    | .error (.net .deadline) =>
        interrupt channel "the read deadline expired" .deadline
    | .error error => throw error

/-- Read exactly `count` bytes, accumulating successive reads into a buffer
reserved for `count` bytes.

`options.timeout` is one budget for the whole call: each chunk waits only for
the remaining part of it. `options.stop` cancels the call. Either ending is
terminal — the channel is taken out of service, the read reports `.net`
`deadline` or `.net` `cancelled` when the close succeeds or `.net` `io` naming
both the trigger and the close failure when it does not, and every later read
or write reports `.net` `closed`. -/
def readExact (channel : Channel) (count : Nat)
    (options : OperationOptions := {}) : LeanIn.Task.EAsync AmqpLeanIn.Error ByteArray := do
  if ← liftIO (isTerminalIO channel) then
    throw (.net .closed)
  else do
    let clock := channel.raceClock.getD (LeanIn.Runtime.Clock.live channel.hooks)
    let stop ←
      match options.stop with
      | some stop => pure stop
      | none => liftIO neverStop
    let started ←
      match options.timeout with
      | some _ => do
          let now ← liftIO clock.now
          pure (some now)
      | none => pure none
    readExactGo channel clock stop options.timeout started count
      (ByteArray.emptyWithCapacity count)

/-- Close the connection.

The close runs once. A success is idempotent: a later `close` returns without
touching the stream, and a later read or write reports `.net` `closed`. A failed
close is retained, so a repeated `close` reports that same failure rather than a
success the teardown never reached, and a read that a budget or stop interrupted
shares the outcome instead of starting a second close. The stream's own I/O
failure is reported as `.tls` `io`; when the retained TCP client's owning loop
is already released, that structured outcome is reported instead, as `.net`
`closed`. The close runs as the channel's own task, so a caller cancelled while
it waits stops waiting without aborting the teardown. -/
def close (channel : Channel) : LeanIn.Task.EAsync AmqpLeanIn.Error Unit := do
  match ← runTeardown channel with
  | none => return ()
  | some failure => throw (streamError failure)

end AmqpLeanIn.Channel
