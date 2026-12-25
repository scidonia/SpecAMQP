import LeanIn
import LeanIn.Runtime.Net
import LeanIn.Async

/-!
# A loopback round trip through `Runtime.connectPinned` and `PinnedConn`

The package's executable and runtime smoke: a dedicated listener thread serves
one loopback connection with `Runtime.serveGroupCarriers`, echoing complete
length-prefixed frames on the connection's owner lane; a client episode on
`Runtime.connectPinned` sends one framed payload through one `sendAllAsync`
writer, reads with at most one `PinnedConn.readEvent` in flight at a time,
compares the echoed frame with the payload, closes the connection, and succeeds
only when the echo is byte-identical.

The payload contains each byte value once, so a path that treats the connection
as text, stops at NUL, or truncates cannot report a successful round trip. No
broker, TLS session, clock, or randomness is involved: the listener is bound
before the client connects, and both ends complete once the fixed exchange
finishes.

This is unproved runtime code. It is not part of the root package's build, and
it makes no protocol claim; the adapter's protocol behavior is stated by the
behaviour contracts that land with it.
-/

open LeanIn

namespace AmqpLeanIn

/-- Every byte value once, in ascending order. -/
def payload : ByteArray :=
  (Array.range 256).foldl (fun bytes value => bytes.push value.toUInt8) ByteArray.empty

/-- Encode one frame as a 4-byte big-endian length prefix followed by the payload. -/
private def encodeFrame (body : ByteArray) : ByteArray :=
  let n := body.size
  let header := ByteArray.mk #[
    UInt8.ofNat (n / 16777216 % 256),
    UInt8.ofNat (n / 65536 % 256),
    UInt8.ofNat (n / 256 % 256),
    UInt8.ofNat (n % 256)]
  header ++ body

@[inline] private def be32 (b : ByteArray) (off : Nat) : Nat :=
  (b[off]!).toNat * 16777216 +
  (b[off + 1]!).toNat * 65536 +
  (b[off + 2]!).toNat * 256 +
  (b[off + 3]!).toNat

/-- Decode as many complete frames as the buffer holds. Returns the frames in
order and the unconsumed tail. -/
private partial def decodeGo (buf : ByteArray) (acc : List ByteArray) (fuel : Nat) :
    List ByteArray × ByteArray :=
  if fuel == 0 || buf.size < 4 then
    (acc.reverse, buf)
  else
    let len := be32 buf 0
    if buf.size < 4 + len then
      (acc.reverse, buf)
    else
      let body := buf.extract 4 (4 + len)
      decodeGo (buf.extract (4 + len) buf.size) (body :: acc) (fuel - 1)

private def decodeFrames (buf : ByteArray) : List ByteArray × ByteArray :=
  decodeGo buf [] (buf.size + 1)

private abbrev Exec := LeanIn.Sched.Executor LeanIn.Task.Item 256

/-- A one-shot readiness gate for the listener thread. -/
private structure Event where
  state : Std.Mutex Bool
  cv : Std.Condvar

private def Event.new : IO Event := do
  pure { state := ← Std.Mutex.new false, cv := ← Std.Condvar.new }

private def Event.signal (ev : Event) : IO Unit := do
  ev.state.atomically do
    set true
    ev.cv.notifyAll

private def Event.wait (ev : Event) : IO Unit := do
  ev.state.atomicallyOnce ev.cv (pred := do return (← get)) (k := pure ())

/-- `Task.EAsync ε α` as a `Task.Async (Except ε α)` so `Pinned.awaitTask` can
carry it. -/
private def asAsync {ε α : Type} (a : LeanIn.Task.EAsync ε α) :
    LeanIn.Task.Async (Except ε α) :=
  ⟨fun k ctx => a.step (fun r ctx' => k r ctx') ctx⟩

/-- Await an `EAsync` inside a `Pinned` computation, returning its `Except`. -/
private def awaitE {ε α : Type} (a : LeanIn.Task.EAsync ε α) :
    Runtime.Pinned (Except ε α) :=
  Runtime.Pinned.awaitTask (asAsync a)

private def awaitJoin {α : Type} (j : LeanIn.Task.Join α) : LeanIn.Task.Async α :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady j ctx (fun v ctx' => k v ctx')⟩

/-- A runtime context on worker 0 matching what the runtime builds for a root
step: sufficient for `Runtime.connectPinned` in a standalone driver. -/
private def mkCtx (e : Exec) (tok : LeanIn.Task.Cancel) : LeanIn.Task.Ctx :=
  LeanIn.Task.Ctx.at tok
    (fun _ it => Runtime.sharedPush e it)
    (Runtime.sharedPush e)
    (fun n it => Sched.Executor.tryPushPinnedRaw e n (LeanIn.Task.Item.sendable it).val)
    (Sched.Executor.ownerToken e)
    ({} : LeanIn.Task.Local)
    0
    none
    (some (Sched.Executor.ownerStop e (Sched.Executor.workerId e 0)))
    (Runtime.ownerIdentities e)

/-- Run one `Runtime.connectPinned` episode on a fresh single-worker executor,
driving that executor on the calling thread (`Runtime.runFresh`). The body
receives the executor so it can use `Runtime.sharedPush e` wake cells. -/
private def runPinnedEpisode {α : Type} (addr : Std.Net.SocketAddress)
    (body : Exec → Runtime.PinnedConn → Runtime.Pinned (Except IO.Error α)) :
    IO (Except IO.Error α) := do
  let e ← Sched.Executor.new LeanIn.Task.Item 256 1
  let tok ← LeanIn.Task.Cancel.new
  let resultCell ← Std.Mutex.new (none : Option (Except IO.Error α))
  let caller : LeanIn.Task.Async Unit := do
    let ctx := mkCtx e tok
    let cell ← LeanIn.Task.Join.new
      (α := Except Runtime.Io.ConnectFailure (Runtime.PinnedBodyExit α))
    (Runtime.connectPinned e addr (10000 : UInt32) (body e)).step
      (fun res _ => do
        let _ ← LeanIn.Task.Join.resolveFirst? cell (Runtime.sharedPush e) res
        pure ()) ctx
    let res ← awaitJoin cell
    LeanIn.Task.Async.ofIO do
      resultCell.atomically do
        match res with
        | .ok (.done v) => set (some (.ok v : Except IO.Error α))
        | .ok (.lost err) => set (some (.error err : Except IO.Error α))
        | .error _ => set (some (.error (IO.userError "connectPinned refused") : Except IO.Error α))
    LeanIn.Task.Async.ofIO (Sched.Executor.stop e)
    pure ()
  Runtime.runFresh e caller
  let r ← resultCell.atomically do pure (← get)
  match r with
  | some v => pure v
  | none => pure (.error (IO.userError "runPinnedEpisode: episode produced no result"))

/-- Run a blocking IO action on a dedicated OS thread and return its handle. -/
private def onThread {α : Type} (act : IO α) :
    IO (_root_.Task (Except IO.Error α)) := do
  let t ← IO.asTask act _root_.Task.Priority.dedicated
  pure t

/-- The echo server body: one owner-lane loop that decodes complete frames and
echoes them in order, returning when the client closes. -/
private partial def echoBody (pc : Runtime.PinnedConn) (dec : ByteArray := ByteArray.empty) :
    Runtime.Pinned Unit := do
  match ← Runtime.PinnedConn.recv pc 65536 with
  | none => pure ()
  | some bytes =>
      let (frames, rest) := decodeFrames (dec ++ bytes)
      if frames.isEmpty then
        echoBody pc rest
      else
        match ← awaitE (Runtime.PinnedConn.sendAllAsync pc (frames.map encodeFrame).toArray) with
        | .error _ => throw (IO.userError "echo sendAllAsync failed")
        | .ok () => echoBody pc rest

/-- Start the echo listener on an ephemeral loopback port and return the bound
port beside the listener task. -/
private def startEchoServer (e : Exec) (hooks : Runtime.Hooks) :
    IO (Nat × _root_.Task (Except IO.Error (Except IO.Error Unit))) := do
  let portCell ← Std.Mutex.new (none : Option Nat)
  let ready ← Event.new
  let announce : Std.Net.SocketAddress → Runtime.ListenerRoute → IO Unit := fun addr _ => do
    match addr with
    | .v4 a =>
        portCell.atomically do set (some a.port.toNat)
        ready.signal
    | .v6 _ => throw (IO.userError "expected IPv4 loopback")
  let task ← onThread (show IO (Except IO.Error Unit) from do
    let (_, outcome) ← Runtime.serveGroupCarriers e hooks 1 (Runtime.loopback 0) (some 1) true
      announce (fun pc => echoBody pc)
    pure outcome)
  ready.wait
  let port ← portCell.atomically do pure ((← get).getD 0)
  pure (port, task)

/-- The client episode's read loop: at most one `readEvent` in flight at a
time. The first decoded frame is compared with the payload; on a match the
connection is closed and the episode succeeds with no further IO. -/
private partial def readEcho (pc : Runtime.PinnedConn) (dec : ByteArray) :
    Runtime.Pinned (Except IO.Error Unit) := do
  match ← awaitE (Runtime.PinnedConn.readEvent pc 65536) with
  | .error _ => pure (.error (IO.userError "readEvent failed"))
  | .ok .peerClose =>
      pure (.error (IO.userError "peer closed before the echoed frame completed"))
  | .ok .peerReset =>
      pure (.error (IO.userError "peer reset before the echoed frame completed"))
  | .ok (.readable bytes) =>
      let (frames, rest) := decodeFrames (dec ++ bytes)
      match frames with
      | [] => readEcho pc rest
      | [echoed] =>
          if echoed == payload then
            let _ ← Runtime.PinnedConn.close pc
            pure (.ok ())
          else
            pure (.error (IO.userError
              s!"the echoed frame did not match the {payload.size}-octet payload"))
      | _ =>
          pure (.error (IO.userError "received more than one echoed frame"))

/-- One connection episode: a single writer sends the framed payload, then the
one-read loop awaits its echo. -/
private def clientBody (pc : Runtime.PinnedConn) (data : ByteArray) :
    Runtime.Pinned (Except IO.Error Unit) := do
  let frame := encodeFrame data
  match ← awaitE (Runtime.PinnedConn.sendAllAsync pc #[frame]) with
  | .error _ => pure (.error (IO.userError "client sendAllAsync failed"))
  | .ok () => readEcho pc ByteArray.empty

end AmqpLeanIn

open AmqpLeanIn

/-- Run the loopback echo. The exit status is zero only when the echoed frame
equals the payload and the server loop finished cleanly. -/
public def main : IO UInt32 := do
  let executor ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
  let hooks ← Runtime.Hooks.new
  let (port, serverTask) ← startEchoServer executor hooks
  let addr := Runtime.loopback port.toUInt16
  let clientRes ← runPinnedEpisode addr (fun _ pc => clientBody pc payload)
  let serverRes ← IO.wait serverTask
  Runtime.Io.stop
  match clientRes, serverRes with
  | .ok (), .ok (.ok ()) =>
      IO.println s!"amqp-leanin-echo: round-tripped {payload.size} octets"
      pure 0
  | .error err, _ =>
      IO.eprintln s!"amqp-leanin-echo: {err}"
      pure 1
  | .ok (), .ok (.error err) =>
      IO.eprintln s!"amqp-leanin-echo: server error: {err}"
      pure 1
  | .ok (), .error err =>
      IO.eprintln s!"amqp-leanin-echo: server task failed: {err}"
      pure 1
