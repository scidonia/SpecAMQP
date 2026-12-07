import AmqpLeanIn.Error
import LeanIn.Net.Tcp
import LeanIn.Net.Tls
import LeanIn.Runtime.Clock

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
Failures are reported on the typed `AmqpLeanIn.Error` channel.

A read may carry a caller budget and a caller stop through `OperationOptions`.
The budget bounds the whole `readExact` call rather than each accumulated chunk:
it is measured once when the read starts, and each chunk waits only for the
milliseconds still owed. A budget or stop that interrupts a read is terminal
for the channel: the TLS stream is closed and the interruption is reported as
`.net` `deadline` or `cancelled`, while every later read or write on the same
handle reports `.net` `closed`.

The channel is closed at most once. The first operation to take the channel out
of service starts the channel's own teardown task, and the close's shared
completion is installed before that task can run; an explicit `close` or a read
interruption that arrives while it runs waits for the completion and shares its
outcome: a successful close keeps the interruption that triggered it as the
read's result, and a failed close is retained, so a later `close` reports that
failure instead of a success the teardown never reached. A caller cancelled
while it waits abandons only its own wait, never the teardown.
-/

namespace AmqpLeanIn.Channel

/-- The channel's lifecycle: usable, being torn down with the shared completion
of its single close, or terminally closed with the close's retained outcome
(`none` for a successful close, the stream's own failure otherwise). The
transition out of `open` happens before the TLS stream is closed, so a later
read or write is refused without touching the stream. -/
private inductive Lifecycle where
  | open
  | closing (result : LeanIn.Task.Join (Option LeanIn.Net.Error))
  | closed (failure : Option LeanIn.Net.Error)

/-- A connected peer. The constructor is private; only `connect` creates one. -/
structure Channel where
  private mk ::
  /-- The verified TLS stream, which owns the TCP client and the session. -/
  private stream : LeanIn.Net.Tls.Stream
  /-- The clock supplied at connect, used for read deadline races; `none`
  selects the live clock. -/
  private raceClock : Option LeanIn.Runtime.Clock
  /-- The runtime registrations the read races use. -/
  private hooks : LeanIn.Runtime.Hooks
  /-- The channel's lifecycle; `closing` carries the shared completion of its
  single close. -/
  private lifecycle : Std.Mutex Lifecycle

/-- Options for an operation on a connected channel. -/
structure OperationOptions where
  /-- Budget for the whole operation; `none` means no caller deadline.

  `Channel.readExact` measures this budget once, when the read starts, and each
  accumulated chunk waits only for the milliseconds still owed, so a peer that
  delivers one chunk in many pieces cannot extend the read past it. This
  option is currently ignored by `Channel.write` and `Channel.close`. -/
  timeout : Option Std.Time.Millisecond.Offset := none
  /-- Resolving this task cancels the operation.

  For `Channel.readExact` a stop is terminal: the TLS stream is closed and the
  read reports `.net` `cancelled`. This option is currently ignored by
  `Channel.write` and `Channel.close`. -/
  stop : Option (LeanIn.Task.Task Unit) := none

/-- Options for `connect`. -/
structure ConnectOptions where
  /-- CA bundle added to the platform's default trust roots, or `none` to use
  the platform defaults alone.

  When the platform default paths load, this file is added to that store rather
  than replacing it. When they cannot be loaded, this file is the sole trust
  anchor: `none` then leaves no anchor, and the handshake fails. -/
  caFile : Option System.FilePath := none
  /-- Relative budget for establishing the connection; `none` means no caller deadline.

  This option is currently ignored by `Channel.connect`: `LeanIn.Net.Tcp.connectHost`
  and `LeanIn.Net.Tls.start` each use their own default bound of 10,000 ms rather
  than this budget. -/
  timeout : Option Std.Time.Millisecond.Offset := none
  /-- Resolving this task cancels the connection attempt.

  This option is currently ignored by `Channel.connect`, which runs neither the
  TCP connect nor the TLS handshake under a caller cancellation. -/
  stop : Option (LeanIn.Task.Task Unit) := none
  /-- Clock used for the channel's read deadline races; `none` selects the live
  clock.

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
    | .open => return false
    | .closing _ | .closed _ => return true

/-- What a caller of `beginTeardown` learned: the close already finished with
this outcome, a close is in flight with this shared completion to await, or this
caller owns the close and must start it with the installed completion. -/
private inductive CloseClaim where
  | finished (failure : Option LeanIn.Net.Error)
  | waiting (result : LeanIn.Task.Join (Option LeanIn.Net.Error))
  | owner (result : LeanIn.Task.Join (Option LeanIn.Net.Error))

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
    | .closing result => return .waiting result
    | .open =>
        set (Lifecycle.closing fresh)
        return .owner fresh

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

/-- The channel's single teardown: close the TLS stream once, record the outcome
as the channel's terminal state, and publish it to every caller parked on the
shared completion. It runs as the channel's own spawned task, so cancelling a
caller — one that started the close included — cannot cancel it or strand the
channel in `.closing`. -/
private def teardownWorker (channel : Channel)
    (result : LeanIn.Task.Join (Option LeanIn.Net.Error)) :
    LeanIn.Task.EAsync AmqpLeanIn.Error (Option LeanIn.Net.Error) := do
  let closed ← capture (LeanIn.Net.Tls.close channel.stream)
  let failure : Option LeanIn.Net.Error :=
    match closed with
    | .ok () => none
    | .error error => some error
  liftIO (finishTeardown channel failure)
  let push ← LeanIn.Task.EAsync.ofAsync LeanIn.Task.Async.push
  liftIO (LeanIn.Task.Join.resolve result push failure)
  return failure

/-- Report the close's outcome to a caller: a finished close is reused, an
in-flight one is awaited, and a channel still `open` gets the channel's single
teardown task. The shared completion is installed by the claim's atomic
transition, which precedes the worker, so cancelling a caller can abandon only
that caller's wait and never the close itself. -/
private def runTeardown (channel : Channel) :
    LeanIn.Task.EAsync AmqpLeanIn.Error (Option LeanIn.Net.Error) := do
  match ← liftIO (beginTeardown channel) with
  | .finished failure => return failure
  | .waiting result => awaitResult result
  | .owner result => do
      let _ ← LeanIn.Task.MonadAsync.spawn (teardownWorker channel result)
      awaitResult result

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

/-- End a read that a caller budget or stop interrupted. The close runs once,
whether this read starts it or waits for one already in progress. The trigger
is always reported: a close that succeeds leaves the interruption as the
result, and a close that fails reports both failures — the interruption it was
cleaning up after and the close's own error — on the `.net` `io` carrier, so
neither is discarded. The interruption is never replaced by `.net` `closed`. -/
private def interrupt {α : Type} (channel : Channel) (primary : String)
    (interruption : LeanIn.Net.Error) : LeanIn.Task.EAsync AmqpLeanIn.Error α := do
  match ← runTeardown channel with
  | none => throw (.net interruption)
  | some cleanup =>
      throw (.net (.io s!"{primary}; closing the TLS stream also failed: {netText cleanup}"))

/-- Connect to `host` on `port` and verify the peer's certificate against the
trust anchors described by `ConnectOptions.caFile`. The requested `host` is the
identity the certificate must name, so an IP literal is verified as an address
and a host name as a host name (and sent as SNI).

The TCP connect and the TLS handshake each run under their own default bound of
10,000 ms; `options.timeout` does not shorten or extend either, and
`options.stop` does not cancel the attempt. `options.clock`, when supplied, is
carried into the returned channel and used for its read deadline races. -/
def connect (host : String) (port : UInt16)
    (options : ConnectOptions := {}) : LeanIn.Task.EAsync AmqpLeanIn.Error Channel := do
  let client ← mapNetError (LeanIn.Net.Tcp.connectHost host port)
  match ← capture (LeanIn.Net.Tls.start client host { caFile := options.caFile }) with
  | .ok stream => do
      let hooks ← liftIO LeanIn.Runtime.Hooks.new
      let lifecycle : Std.Mutex Lifecycle ← liftIO (Std.Mutex.new .open)
      return ⟨stream, options.clock, hooks, lifecycle⟩
  | .error error =>
      -- `Tls.start` takes ownership of `client`: every failure path it reports
      -- closes the socket itself, appending a cleanup failure to the returned
      -- establishment failure rather than discarding it. The client here comes
      -- straight from `connectHost` and has no aliases and no prior I/O, so it
      -- is fresh and its handoff claim cannot be refused. Nothing is left for
      -- the caller to close, and the establishment failure is reported as-is.
      throw (.tls error)

/-- Write the complete `bytes` buffer.

A channel that has been taken out of service — closing or closed — refuses the
write with `.net` `closed`; `options.timeout` and `options.stop` do not bound a
write. -/
def write (channel : Channel) (bytes : ByteArray)
    (options : OperationOptions := {}) : LeanIn.Task.EAsync AmqpLeanIn.Error Unit := do
  if ← liftIO (isTerminalIO channel) then
    throw (.net .closed)
  mapStreamError (LeanIn.Net.Tls.sendAll channel.stream #[bytes])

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
terminal — the channel is closed, the read reports `.net` `deadline` or `.net`
`cancelled`, and every later read or write reports `.net` `closed`. -/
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
shares the outcome instead of starting a second close. The close runs as the
channel's own task, so a caller cancelled while it waits stops waiting without
aborting the teardown. -/
def close (channel : Channel) : LeanIn.Task.EAsync AmqpLeanIn.Error Unit := do
  match ← runTeardown channel with
  | none => return ()
  | some failure => throw (streamError failure)

end AmqpLeanIn.Channel
