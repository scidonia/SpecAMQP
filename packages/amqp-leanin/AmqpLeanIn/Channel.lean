import LeanIn.Runtime.Net
import Tls
import Tls.Server
import AmqpLeanIn.Error

/-!
# Verified TLS byte carrier on the connection owner lane

A `Channel` drives one `sc_tls` client or server record session over a `PinnedConn`. Every
session call runs on the connection's owner lane under one session gate that also drains the
session's queued ciphertext in order through `sendAllAsync`; a read gate serializes whole
`Channel.read` operations so at most one native read is ever accepted. Reads own the input
path: ciphertext is received with `recvWithPinned`, fed to the session, and the session's read
is retried; a raw transport end calls `inputEof` once before retrying. Writes never read
input: a write that reports `wantRead` settles `.writeNeedsRead` and terminalizes the handle.
A deadline or stop control settles `.deadline`/`.cancelled` and terminalizes the handle
without closing the socket or recalling the accepted native read. Clean `close_notify` alone
yields `.eof`; an abrupt end yields the session's typed truncation.
-/

open LeanIn

namespace AmqpLeanIn

-- `Pinned` has no public `Inhabited` instance; the recursive session loops below are `partial`
-- and only ever return through their pinned error channel.
private instance : Inhabited (Runtime.Pinned α) :=
  ⟨Runtime.Pinned.fail default⟩

/-- Options for opening a channel: the clock used by the handshake receive controls, the
handshake deadline and stop control, and the ciphertext read size. -/
structure OpenOptions where
  clock : Runtime.Clock
  deadline : Option Std.Time.Millisecond.Offset := none
  stop : Option (Task.Task Unit) := none
  chunkSize : UInt64 := 65536

/-- Per-read controls: plaintext bound, deadline, and stop control. -/
structure ReadOptions where
  maxBytes : Nat := 65536
  deadline : Option Std.Time.Millisecond.Offset := none
  stop : Option (Task.Task Unit) := none

/-- One read outcome: plaintext bytes, or the peer's clean `close_notify`. -/
inductive ReadOutcome where
  | data (bytes : ByteArray)
  | eof
  deriving BEq

-- This Lean toolchain has no `Repr ByteArray`; the read outcome renders its byte count instead
-- of the payload, and contracts bind the bytes structurally.
instance : Repr ReadOutcome where
  reprPrec outcome _ :=
    match outcome with
    | .data bytes => s!"AmqpLeanIn.ReadOutcome.data (size {bytes.size})"
    | .eof => "AmqpLeanIn.ReadOutcome.eof"

/-- What a local TLS half-close did. -/
inductive ShutdownOutcome where
  | queued
  | wantRead
  | refused
  deriving BEq, Repr

/-! ## Runtime bridges -/

private def asAsync {ε α : Type} (a : LeanIn.Task.EAsync ε α) :
    LeanIn.Task.Async (Except ε α) :=
  ⟨fun k ctx => a.step (fun r ctx' => k r ctx') ctx⟩

private def awaitE {ε α : Type} (a : LeanIn.Task.EAsync ε α) :
    Runtime.Pinned (Except ε α) :=
  Runtime.Pinned.awaitTask (asAsync a)

private def awaitJoin {α : Type} (cell : LeanIn.Task.Join α) : LeanIn.Task.Async α :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady cell ctx k⟩

private def resolveJoin {α : Type} (cell : LeanIn.Task.Join α)
    (push : LeanIn.Task.Item → BaseIO Unit) (value : α) : IO Unit := do
  let _ ← LeanIn.Task.Join.resolveFirst? cell push value
  pure ()

private def pinnedAsync {α : Type} (a : LeanIn.Task.Async α) : Runtime.Pinned α :=
  Runtime.Pinned.awaitShared (Runtime.Shared.ofEAsync
    (LeanIn.Task.EAsync.ofAsync a))

private def pinnedIO {α : Type} (act : IO α) : Runtime.Pinned α :=
  pinnedAsync (LeanIn.Task.Async.ofIO act)

private def pinnedLift {α : Type} (act : IO α) : Runtime.Pinned α :=
  Runtime.PinnedConn.liftIO act

/-! ## Owner-lane gate -/

private structure LaneLockState where
  held : Bool := false
  waiters : Array (LeanIn.Task.Join Unit) := #[]

private structure LaneLock where
  state : Std.Mutex LaneLockState

private def LaneLock.new : IO LaneLock := do
  pure { state := ← Std.Mutex.new ({} : LaneLockState) }

private partial def LaneLock.acquire (lock : LaneLock) : Runtime.Pinned Unit := do
  let waiter? ← pinnedLift do
    lock.state.atomically do
      let st ← get
      if !st.held then
        set { st with held := true }
        pure (none : Option (LeanIn.Task.Join Unit))
      else
        let cell ← LeanIn.Task.Join.new (α := Unit)
        set { st with waiters := st.waiters.push cell }
        pure (some cell)
  match waiter? with
  | none => pure ()
  | some cell =>
      pinnedAsync (awaitJoin cell)
      LaneLock.acquire lock

private def LaneLock.release (lock : LaneLock)
    (push : LeanIn.Task.Item → BaseIO Unit) : Runtime.Pinned Unit := do
  let waiters ← pinnedLift do
    lock.state.atomically do
      let st ← get
      set { st with held := false, waiters := #[] }
      pure st.waiters
  for cell in waiters do
    pinnedIO (resolveJoin cell push ())

private def ownerPush (pc : Runtime.PinnedConn) : LeanIn.Task.Item → BaseIO Unit :=
  let route := Runtime.PinnedConn.route pc
  fun item => do
    let _ ← route.admissionPush item
    pure ()

/-! ## Session calls and error mapping -/

private inductive SessionFail where
  | client (e : Tls.Error)
  | server (e : Tls.Server.Error)
  | io (message : String)

private def SessionFail.toError : SessionFail → Error
  | .client e => .tls e
  | .server e => .serverTls e
  | .io message => .net (.io message)

private structure SessionOps where
  handshake : IO (Except SessionFail Tls.HandshakeStep)
  feed : ByteArray → IO (Except SessionFail Unit)
  inputEof : IO Unit
  read : Nat → IO (Except SessionFail Tls.ReadOutcome)
  write : ByteArray → USize → IO (Except SessionFail Tls.WriteOutcome)
  shutdown : IO Tls.ShutdownOutcome
  takeOutput : IO ByteArray
  free : IO Unit
  truncated : Error
  recordFailure : Error

private def clientOps (session : Tls.Session) : SessionOps where
  handshake := do
    match ← Tls.Session.handshake session with
    | .ok step => pure (.ok step)
    | .error e => pure (.error (.client e))
  feed bytes := do
    match ← Tls.Session.feed session bytes with
    | .ok () => pure (.ok ())
    | .error e => pure (.error (.client e))
  inputEof := Tls.Session.inputEof session
  read max := do
    match ← Tls.Session.read session max with
    | .ok outcome => pure (.ok outcome)
    | .error e => pure (.error (.client e))
  write data offset := do
    match ← Tls.Session.write session data offset with
    | .ok outcome => pure (.ok outcome)
    | .error e => pure (.error (.client e))
  shutdown := Tls.Session.shutdown session
  takeOutput := Tls.Session.takeOutput session
  free := Tls.Session.free session
  truncated := .tls .truncated
  recordFailure := .tls .record

private def serverOps (session : Tls.Server.Session) : SessionOps where
  handshake := do
    match ← Tls.Server.Session.handshake session with
    | .ok step => pure (.ok step)
    | .error e => pure (.error (.server e))
  feed bytes := do
    match ← Tls.Server.Session.feed session bytes with
    | .ok () => pure (.ok ())
    | .error e => pure (.error (.server e))
  inputEof := Tls.Server.Session.inputEof session
  read max := do
    match ← Tls.Server.Session.read session max with
    | .ok outcome => pure (.ok outcome)
    | .error e => pure (.error (.server e))
  write data offset := do
    match ← Tls.Server.Session.write session data offset with
    | .ok outcome => pure (.ok outcome)
    | .error e => pure (.error (.server e))
  shutdown := Tls.Server.Session.shutdown session
  takeOutput := Tls.Server.Session.takeOutput session
  free := Tls.Server.Session.free session
  truncated := .serverTls (.refused .truncated none)
  recordFailure := .serverTls (.refused .record none)

private def netErrorToError : LeanIn.Net.Error → Error
  | .closed => .closed
  | .cancelled => .cancelled
  | .deadline => .deadline
  | .io message => .net (.io message)
  | other => .net other

private def exceptionError (e : IO.Error) : Error :=
  if Runtime.isConnClosed e then .closed
  else if e.toString == Runtime.pinnedClosedMessage then .closed
  else .net (.io (toString e))

private def protect {α : Type} (op : Runtime.Pinned (Except Error α)) :
    Runtime.Pinned (Except Error α) :=
  Runtime.Pinned.handle op (fun e => pure (.error (exceptionError e)))

/-! ## Channel state -/

private structure ChannelState where
  pc : Runtime.PinnedConn
  ops : SessionOps
  push : LeanIn.Task.Item → BaseIO Unit
  clock : Runtime.Clock
  chunkSize : UInt64
  sessionGate : LaneLock
  readGate : LaneLock
  closed : IO.Ref Bool
  closeStarted : IO.Ref Bool
  transportEof : IO.Ref Bool
  sessionFreed : IO.Ref Bool
  writeEnded : IO.Ref Bool

/-- An opaque owner-lane TLS carrier. Its state and constructor are private. -/
structure Channel where
  private mk ::
  private state : ChannelState

private def newState (pc : Runtime.PinnedConn) (ops : SessionOps) (opts : OpenOptions) :
    Runtime.Pinned ChannelState := do
  let sessionGate ← pinnedLift LaneLock.new
  let readGate ← pinnedLift LaneLock.new
  let closed ← pinnedLift (IO.mkRef false)
  let closeStarted ← pinnedLift (IO.mkRef false)
  let transportEof ← pinnedLift (IO.mkRef false)
  let sessionFreed ← pinnedLift (IO.mkRef false)
  let writeEnded ← pinnedLift (IO.mkRef false)
  pure {
    pc := pc
    ops := ops
    push := ownerPush pc
    clock := opts.clock
    chunkSize := opts.chunkSize
    sessionGate := sessionGate
    readGate := readGate
    closed := closed
    closeStarted := closeStarted
    transportEof := transportEof
    sessionFreed := sessionFreed
    writeEnded := writeEnded }

/-- Mark the handle terminal and release the session once; the owner-lane exception to
`Channel.close`'s caller responsibility, run after a typed failure. -/
private def markTerminal (state : ChannelState) : Runtime.Pinned Unit := do
  pinnedLift (state.closed.set true)
  let shouldFree ← pinnedLift do
    let freed ← state.sessionFreed.get
    if freed then pure false
    else
      state.sessionFreed.set true
      pure true
  if shouldFree then pinnedLift state.ops.free

private def terminalHeld {α : Type} (state : ChannelState) (e : Error) :
    Runtime.Pinned (Except Error α) := do
  markTerminal state
  pure (.error e)

private partial def drainOutput (state : ChannelState) :
    Runtime.Pinned (Except Error Unit) := do
  let chunk ← pinnedLift state.ops.takeOutput
  if chunk.isEmpty then pure (.ok ())
  else
    match ← awaitE (Runtime.PinnedConn.sendAllAsync state.pc #[chunk]) with
    | .ok () => drainOutput state
    | .error e => pure (.error (netErrorToError e))

/-- The single session-call helper: invoke one session call on the owner lane, then drain
`takeOutput` until empty and send each chunk through `sendAllAsync`, even after a failed call
that queued an alert. -/
private def runSessionCall {α : Type} (state : ChannelState)
    (call : IO (Except SessionFail α)) : Runtime.Pinned (Except Error α) := do
  let result ← pinnedLift do
    try pure (← call)
    catch e => pure (.error (.io (toString e)))
  match ← drainOutput state with
  | .ok () =>
      match result with
      | .ok value => pure (.ok value)
      | .error fail => pure (.error fail.toError)
  | .error sendError =>
      match result with
      | .error fail => pure (.error fail.toError)
      | .ok _ => pure (.error sendError)

/-- Run a critical section under the session gate, refusing a handle that is already closed. -/
private def withSession {α : Type} (state : ChannelState)
    (body : Runtime.Pinned (Except Error α)) : Runtime.Pinned (Except Error α) := do
  LaneLock.acquire state.sessionGate
  let result ←
    try
      let closed ← pinnedLift state.closed.get
      if closed then pure (.ok (.error .closed : Except Error α))
      else
        let value ← body
        pure (.ok value : Except IO.Error (Except Error α))
    catch e => pure (.error e)
  LaneLock.release state.sessionGate state.push
  match result with
  | .ok value => pure value
  | .error e => throw e

private def withReadGate {α : Type} (state : ChannelState)
    (body : Runtime.Pinned (Except Error α)) : Runtime.Pinned (Except Error α) := do
  LaneLock.acquire state.readGate
  let result ←
    try
      let value ← body
      pure (.ok value : Except IO.Error (Except Error α))
    catch e => pure (.error e)
  LaneLock.release state.readGate state.push
  match result with
  | .ok value => pure value
  | .error e => throw e

private def inputEofCall (state : ChannelState) : IO (Except SessionFail Unit) := do
  try
    state.ops.inputEof
    pure (.ok ())
  catch e => pure (.error (.io (toString e)))

private def feedCiphertext (state : ChannelState) (bytes : ByteArray) :
    Runtime.Pinned (Except Error Unit) :=
  withSession state do
    match ← runSessionCall state (state.ops.feed bytes) with
    | .ok () => pure (.ok ())
    | .error e => terminalHeld state e

/-- Report the raw transport end to the session once and retry the read/handshake; a second
raw end after `inputEof` returns the session-typed truncation without calling it again. -/
private def transportEofStep (state : ChannelState) :
    Runtime.Pinned (Except Error Unit) :=
  withSession state do
    let already ← pinnedLift state.transportEof.get
    if already then
      terminalHeld state state.ops.truncated
    else do
      pinnedLift (state.transportEof.set true)
      match ← runSessionCall state (inputEofCall state) with
      | .ok () => pure (.ok ())
      | .error e => terminalHeld state e

/-! ## Handshake -/

private partial def handshakeLoop (state : ChannelState) (opts : OpenOptions) :
    Runtime.Pinned (Except Error Unit) := do
  let step ← withSession state do
    match ← runSessionCall state state.ops.handshake with
    | .ok step => pure (.ok step)
    | .error e => terminalHeld state e
  match step with
  | .error e => pure (.error e)
  | .ok step =>
      match step with
      | .complete => pure (.ok ())
      | .wantOutput => handshakeLoop state opts
      | .wantInput =>
          let controls : Runtime.PinnedRecvControls :=
            { size := state.chunkSize, deadline := opts.deadline, stop := opts.stop }
          match ← Runtime.PinnedConn.recvWithPinned state.pc state.clock controls with
          | .ok (some (some bytes)) =>
              match ← feedCiphertext state bytes with
              | .ok () => handshakeLoop state opts
              | .error e => pure (.error e)
          | .ok (some none) =>
              match ← transportEofStep state with
              | .ok () => handshakeLoop state opts
              | .error e => pure (.error e)
          | .ok none =>
              withSession state (terminalHeld state .deadline)
          | .error e =>
              withSession state (terminalHeld state (netErrorToError e))

/-! ## Constructors -/

/-- Open a client TLS channel and run the handshake on the connection owner lane. On any
handshake failure the session is freed and the typed error returned; no channel is created. -/
def Channel.client (pc : Runtime.PinnedConn) (cfg : Tls.Config)
    (opts : OpenOptions) : Runtime.Pinned (Except Error Channel) :=
  protect do
    match ← pinnedLift (Tls.Session.new cfg) with
    | .error e => pure (.error (.tls e))
    | .ok session =>
        let state ← newState pc (clientOps session) opts
        match ← handshakeLoop state opts with
        | .error e => pure (.error e)
        | .ok () => pure (.ok (Channel.mk state))

/-- Open a server TLS channel on an accepted connection and run the handshake on the
connection owner lane. On any handshake failure the session is freed and the typed error
returned; no channel is created. -/
def Channel.server (pc : Runtime.PinnedConn) (ctx : Tls.Server.Context)
    (opts : OpenOptions) : Runtime.Pinned (Except Error Channel) :=
  protect do
    match ← pinnedLift (Tls.Server.Session.new ctx) with
    | .error e => pure (.error (.serverTls e))
    | .ok session =>
        let state ← newState pc (serverOps session) opts
        match ← handshakeLoop state opts with
        | .error e => pure (.error e)
        | .ok () => pure (.ok (Channel.mk state))

/-! ## Read -/

private partial def readBody (state : ChannelState) (opts : ReadOptions) :
    Runtime.Pinned (Except Error ReadOutcome) := do
  let step ← withSession state do
    match ← runSessionCall state (state.ops.read opts.maxBytes) with
    | .ok outcome => pure (.ok outcome)
    | .error e => terminalHeld state e
  match step with
  | .error e => pure (.error e)
  | .ok outcome =>
      match outcome with
      | .data bytes => pure (.ok (.data bytes))
      | .eof => pure (.ok .eof)
      | .wantWrite => readBody state opts
      | .wantRead =>
          let controls : Runtime.PinnedRecvControls :=
            { size := state.chunkSize, deadline := opts.deadline, stop := opts.stop }
          match ← Runtime.PinnedConn.recvWithPinned state.pc state.clock controls with
          | .ok (some (some bytes)) =>
              match ← feedCiphertext state bytes with
              | .ok () => readBody state opts
              | .error e => pure (.error e)
          | .ok (some none) =>
              match ← transportEofStep state with
              | .ok () => readBody state opts
              | .error e => pure (.error e)
          | .ok none =>
              withSession state (terminalHeld state .deadline)
          | .error e =>
              withSession state (terminalHeld state (netErrorToError e))

/-- Read pending plaintext, driving the TLS session's input path. Serialized by the read
gate so at most one native read is accepted at a time. -/
def Channel.read (c : Channel) (opts : ReadOptions := {}) :
    Runtime.Pinned (Except Error ReadOutcome) :=
  protect do
    let state := c.state
    let closed ← pinnedLift state.closed.get
    if closed then pure (.error .closed)
    else withReadGate state (readBody state opts)

/-! ## Write -/

private partial def writeLoop (state : ChannelState) (data : ByteArray) (offset : Nat) :
    Runtime.Pinned (Except Error Unit) := do
  match ← runSessionCall state (state.ops.write data (USize.ofNat offset)) with
  | .error e => terminalHeld state e
  | .ok outcome =>
      match outcome with
      | .written n =>
          let next := offset + n.toNat
          if next >= data.size then pure (.ok ())
          else if n.toNat == 0 then terminalHeld state state.ops.recordFailure
          else writeLoop state data next
      | .wantWrite => writeLoop state data offset
      | .wantRead => terminalHeld state .writeNeedsRead

/-- Write one whole buffer. A write never submits a native read: `wantRead` settles
`.writeNeedsRead` and terminalizes the handle. -/
def Channel.write (c : Channel) (data : ByteArray) :
    Runtime.Pinned (Except Error Unit) :=
  protect do
    let state := c.state
    let closed ← pinnedLift state.closed.get
    if closed then pure (.error .closed)
    else
      withSession state do
        let ended ← pinnedLift state.writeEnded.get
        if ended then pure (.error .closed)
        else writeLoop state data 0

/-! ## Shutdown and close -/

private def shutdownCall (state : ChannelState) :
    IO (Except SessionFail Tls.ShutdownOutcome) := do
  try
    let outcome ← state.ops.shutdown
    pure (.ok outcome)
  catch e => pure (.error (.io (toString e)))

private partial def shutdownLoop (state : ChannelState) :
    Runtime.Pinned (Except Error ShutdownOutcome) := do
  match ← runSessionCall state (shutdownCall state) with
  | .error e => terminalHeld state e
  | .ok outcome =>
      match outcome with
      | .queued => pure (.ok .queued)
      | .wantWrite => shutdownLoop state
      | .wantRead => pure (.ok .wantRead)
      | .refused => pure (.ok .refused)

/-- Local TLS half-close: start `close_notify`, drain/send output, and return the typed
outcome. `queued` means this side's `close_notify` was sent; the read side stays usable.
Local writes after `shutdown` return `.closed`. -/
def Channel.shutdown (c : Channel) :
    Runtime.Pinned (Except Error ShutdownOutcome) :=
  protect do
    let state := c.state
    let closed ← pinnedLift state.closed.get
    if closed then pure (.error .closed)
    else
      withSession state do
        pinnedLift (state.writeEnded.set true)
        shutdownLoop state

/-- Terminal local close: idempotent, frees the TLS session once and closes the underlying
`PinnedConn`; later read/write/shutdown on this handle return `.error .closed`. Does not send
`close_notify`. -/
def Channel.close (c : Channel) : Runtime.Pinned Unit := do
  let state := c.state
  let started ← pinnedIO state.closeStarted.get
  if started then pure ()
  else do
    pinnedLift (state.closeStarted.set true)
    pinnedLift (state.closed.set true)
    LaneLock.acquire state.sessionGate
    let result ←
      try
        let shouldFree ← pinnedLift do
          let freed ← state.sessionFreed.get
          if freed then pure false
          else
            state.sessionFreed.set true
            pure true
        if shouldFree then pinnedLift state.ops.free
        pure (.ok () : Except IO.Error Unit)
      catch e => pure (.error e)
    LaneLock.release state.sessionGate state.push
    match result with
    | .ok () => Runtime.PinnedConn.close state.pc
    | .error e => throw e

end AmqpLeanIn
