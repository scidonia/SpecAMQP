import LeanIn
import LeanIn.Runtime.Net
import LeanIn.Runtime.Clock
import LeanIn.Async
import Tls
import Tls.Server
import AmqpLeanIn.Channel
import AmqpLeanIn.Error

/-!
# Channel behavior-contract driver

Compiled caller for the `AmqpLeanIn.Channel` contracts CH1–CH11. The scenario
identifier is the single command-line argument. Exit status 0 means the
scenario's own assertion holds, 1 means its own assertion failed, and 2 means a
setup failure that never reached the assertion.

Every scenario drives the public `AmqpLeanIn.Channel` boundary only. The
independent peer is the Python standard-library TLS process `peer.py` on
loopback, or in CH5 a Lean client and server channel over one loopback
connection. Payloads, fixtures, and peer report lines are fixed here and in
`peer.py`. No assertion reads elapsed time or random input; `HarnessClock`
supplies virtual time where a deadline is armed, and peer socket timeouts only
bound setup and teardown.
-/

open LeanIn
open AmqpLeanIn

namespace ChannelContract

private abbrev Exec := LeanIn.Sched.Executor LeanIn.Task.Item 256

private def raiseAssert {m : Type → Type} [MonadExcept IO.Error m] {α : Type}
    (msg : String) : m α :=
  throw (IO.userError ("ASSERT: " ++ msg))

private def raiseSetup {m : Type → Type} [MonadExcept IO.Error m] {α : Type}
    (msg : String) : m α :=
  throw (IO.userError ("SETUP: " ++ msg))

/-! ## Fixed payloads -/

private def fixedPayload (size mul add : Nat) : ByteArray :=
  Id.run do
    let mut arr : Array UInt8 := Array.emptyWithCapacity size
    for i in [0:size] do
      arr := arr.push (UInt8.ofNat ((i * mul + add) % 256))
    return ByteArray.mk arr

private def payloadA : ByteArray := fixedPayload 70000 37 11
private def payloadB : ByteArray := fixedPayload 33333 53 7
private def truncPrefix : ByteArray := fixedPayload 64 19 5

private def payloadASize : Nat := 70000
private def payloadBSize : Nat := 33333
private def truncPrefixSize : Nat := 64

/-! ## Byte/hex/string helpers -/

private def chomp (s : String) : String :=
  String.ofList ((s.toList.reverse.dropWhile
    (fun c => c == '\n' || c == '\r' || c == ' ' || c == '\t')).reverse)

private def stripPrefix (pre s : String) : Option String :=
  let pl := pre.toList
  let sl := s.toList
  if sl.take pl.length == pl then some (String.ofList (sl.drop pl.length)) else none

private def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def hexDecode (s : String) : Option ByteArray :=
  let rec go (cs : List Char) (acc : ByteArray) : Option ByteArray :=
    match cs with
    | [] => some acc
    | a :: b :: rest => do
        let hi ← hexDigit a
        let lo ← hexDigit b
        go rest (acc.push (UInt8.ofNat (hi * 16 + lo)))
    | [_] => none
  go s.toList ByteArray.empty

private def parsePort (line : String) : Option Nat :=
  match stripPrefix "READY " line with
  | some rest => (chomp rest).toNat?
  | none => none

/-! ## Peer process and line queue -/

private structure LineQueue where
  lock : Std.Mutex (List String × Bool)
  cv : Std.Condvar

private def LineQueue.new : IO LineQueue := do
  pure { lock := ← Std.Mutex.new ([], false), cv := ← Std.Condvar.new }

private partial def pumpLines (h : IO.FS.Handle) (q : LineQueue) : IO Unit := do
  let line ← h.getLine
  let endsNl := line.endsWith "\n"
  let cleaned := chomp line
  if !line.isEmpty then
    q.lock.atomically do
      let (lines, eof) ← get
      set (lines ++ [cleaned], eof || !endsNl)
      q.cv.notifyAll
  if endsNl then
    pumpLines h q
  else
    q.lock.atomically do
      let (lines, _) ← get
      set (lines, true)
      q.cv.notifyAll

private partial def LineQueue.nextLine (q : LineQueue) : IO (Option String) := do
  q.lock.atomicallyOnce q.cv
    (pred := do
      let (lines, eof) ← get
      return !lines.isEmpty || eof)
    (k := pure ())
  q.lock.atomically do
    let (lines, eof) ← get
    match lines with
    | line :: rest =>
        set (rest, eof)
        pure (some line)
    | [] => pure (if eof then none else none)

private structure Peer where
  stdin : IO.FS.Handle
  q : LineQueue
  stop : IO Unit

private def spawnPeer (args : Array String) : IO Peer := do
  let child ← IO.Process.spawn {
    cmd := "python3"
    args := #["peer.py"] ++ args
    stdin := .piped
    stdout := .piped
    stderr := .inherit }
  let (stdin, child) ← child.takeStdin
  let stdout := child.stdout
  let q ← LineQueue.new
  let reader ← IO.asTask (pumpLines stdout q) Task.Priority.dedicated
  let stop : IO Unit := do
    try child.kill catch _ => pure ()
    try
      let _ ← child.wait
      pure ()
    catch _ => pure ()
    try
      let _ ← IO.wait reader
      pure ()
    catch _ => pure ()
  pure { stdin := stdin, q := q, stop := stop }

private def Peer.sendLine (p : Peer) (line : String) : IO Unit := do
  p.stdin.putStrLn line
  p.stdin.flush

private def Peer.nextLine (p : Peer) : IO (Option String) :=
  p.q.nextLine

private def Peer.expectSomeLine (p : Peer) (what : String) : IO String := do
  match ← p.nextLine with
  | some line => pure line
  | none => raiseSetup s!"peer closed before {what}"

private def expectLine (p : Peer) (expected : String) : IO Unit := do
  let line ← p.expectSomeLine expected
  if line == expected then pure ()
  else if line.startsWith "ERROR" then raiseSetup s!"peer reported {line}"
  else raiseAssert s!"expected peer line '{expected}', got '{line.take 100}'"

private def expectPeerHex (p : Peer) (tag : String) (expected : ByteArray)
    (what : String) : IO Unit := do
  let line ← p.expectSomeLine what
  if line.startsWith "ERROR" then raiseSetup s!"peer reported {line}"
  match stripPrefix (tag ++ " ") line with
  | none => raiseAssert s!"{what}: expected '{tag} <hex>', got '{line.take 100}'"
  | some hex =>
      match hexDecode hex with
      | none => raiseAssert s!"{what}: malformed hex"
      | some bytes =>
          if bytes == expected then pure ()
          else raiseAssert s!"{what}: reported {bytes.size} bytes differ from expected {expected.size}"

private def expectClosedLine (p : Peer) (what : String) : IO Unit := do
  let line ← p.expectSomeLine "CLOSED"
  if line.startsWith "ERROR" then raiseSetup s!"peer reported {line}"
  if line == "CLOSED timeout" || !line.startsWith "CLOSED" then
    raiseAssert s!"{what} peer did not observe connection end: {line}"

private def withPeer {α : Type} (args : Array String) (body : Peer → IO α) : IO α := do
  let peer ← spawnPeer args
  try body peer
  finally peer.stop

private def leadPort (p : Peer) : IO Nat := do
  let line ← p.expectSomeLine "READY"
  match parsePort line with
  | some port => pure port
  | none => raiseSetup s!"expected READY <port>, got '{line.take 100}'"

private def pSend (p : Peer) (line : String) : Runtime.Pinned Unit :=
  Runtime.PinnedConn.liftIO (p.sendLine line)

private def pNext (p : Peer) (what : String) : Runtime.Pinned String :=
  Runtime.PinnedConn.liftIO (p.expectSomeLine what)

private def pExpectLine (p : Peer) (expected : String) : Runtime.Pinned Unit :=
  Runtime.PinnedConn.liftIO (expectLine p expected)

private def pExpectHex (p : Peer) (tag : String) (expected : ByteArray)
    (what : String) : Runtime.Pinned Unit :=
  Runtime.PinnedConn.liftIO (expectPeerHex p tag expected what)

/-! ## Executor episode helpers -/

private def asAsync {ε α : Type} (a : LeanIn.Task.EAsync ε α) :
    LeanIn.Task.Async (Except ε α) :=
  ⟨fun k ctx => a.step (fun r ctx' => k r ctx') ctx⟩

private def awaitJoin {α : Type} (cell : LeanIn.Task.Join α) : LeanIn.Task.Async α :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady cell ctx k⟩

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

private def runPinnedEpisodeOn (e : Exec) (addr : Std.Net.SocketAddress)
    (body : Runtime.PinnedConn → Runtime.Pinned (Except IO.Error Unit)) :
    IO (Except IO.Error Unit) := do
  let tok ← LeanIn.Task.Cancel.new
  let resultCell ← Std.Mutex.new (none : Option (Except IO.Error Unit))
  let caller : LeanIn.Task.Async Unit := do
    let ctx := mkCtx e tok
    let cell ← LeanIn.Task.Join.new
      (α := Except Runtime.Io.ConnectFailure (Runtime.PinnedBodyExit Unit))
    (Runtime.connectPinned e addr (10000 : UInt32) (body)).step
      (fun res _ => do
        let _ ← LeanIn.Task.Join.resolveFirst? cell (Runtime.sharedPush e) res
        pure ()) ctx
    let res ← awaitJoin cell
    LeanIn.Task.Async.ofIO do
      resultCell.atomically do
        match res with
        | .ok (.done ()) => set (some (.ok () : Except IO.Error Unit))
        | .ok (.lost err) => set (some (.error err : Except IO.Error Unit))
        | .error _ => set (some (.error (IO.userError "connectPinned refused") : Except IO.Error Unit))
    LeanIn.Task.Async.ofIO (Sched.Executor.stop e)
    pure ()
  Runtime.runFresh e caller
  let r ← resultCell.atomically do pure (← get)
  pure (r.getD (.error (IO.userError "runPinnedEpisodeOn: episode produced no result")))

private def runClientEpisode (addr : Std.Net.SocketAddress)
    (body : Exec → Runtime.PinnedConn → Runtime.Pinned (Except IO.Error Unit)) :
    IO (Except IO.Error Unit) := do
  let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
  runPinnedEpisodeOn e addr (body e)

private def unwrapEpisode (r : Except IO.Error Unit) : IO Unit :=
  match r with
  | .ok () => pure ()
  | .error e => throw e

/-! ## Server listener helper -/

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

private def onThread {α : Type} (act : IO α) :
    IO (_root_.Task (Except IO.Error α)) := do
  IO.asTask act _root_.Task.Priority.dedicated

private def startServer (addr : Std.Net.SocketAddress) (hooks : Runtime.Hooks)
    (count? : Option Nat) (body : Runtime.PinnedConn → Runtime.Pinned Unit) :
    IO (Nat × _root_.Task (Except IO.Error (Except IO.Error Unit))) := do
  let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
  let portCell ← Std.Mutex.new (none : Option Nat)
  let ready ← Event.new
  let announce : Std.Net.SocketAddress → Runtime.ListenerRoute → IO Unit := fun addr _ => do
    match addr with
    | .v4 a =>
        portCell.atomically do set (some a.port.toNat)
        ready.signal
    | .v6 _ => throw (IO.userError "expected IPv4 loopback")
  let task ← onThread (show IO (Except IO.Error Unit) from do
    let (_, outcome) ← Runtime.serveGroupCarriers e hooks 1 addr count? true announce body
    pure outcome)
  ready.wait
  let port ← portCell.atomically do pure ((← get).getD 0)
  pure (port, task)

private def unwrapServerTask (task : _root_.Task (Except IO.Error (Except IO.Error Unit))) :
    IO Unit := do
  match ← IO.wait task with
  | .error e => throw e
  | .ok outcome => unwrapEpisode outcome

/-! ## TLS and channel helpers -/

private def newClock : IO Runtime.Clock := do
  let hc ← Runtime.HarnessClock.new
  pure (Runtime.HarnessClock.clock hc)

private def clientConfig (host : String) (caFile : String) : Tls.Config :=
  { host := host, caFile := some caFile }

private def newServerContext : IO Tls.Server.Context := do
  let cfg : Tls.Server.Config := {
    serverCertFile := "fixtures/trusted-leaf.pem"
    serverKeyFile := "fixtures/trusted-leaf-key.pem"
    alpn := #[]
    alpnPolicy := .allowNone }
  match ← Tls.Server.Context.new cfg with
  | .ok ctx => pure ctx
  | .error e => raiseSetup s!"server context refused: {repr e}"

private partial def readExactlyP (ch : Channel) (need : Nat) (acc : ByteArray) :
    Runtime.Pinned ByteArray := do
  if acc.size >= need then pure acc
  else
    let remaining := need - acc.size
    match ← Channel.read ch { maxBytes := remaining } with
    | .ok (.data bytes) =>
        if bytes.isEmpty then raiseAssert "read returned empty data"
        else readExactlyP ch need (acc ++ bytes)
    | .ok .eof => raiseAssert s!"eof before {need} bytes (got {acc.size})"
    | .error e => raiseAssert s!"read error before {need} bytes: {repr e}"

private partial def drainToTerminalP (ch : Channel) (acc : ByteArray) :
    Runtime.Pinned (ByteArray × Except Error ReadOutcome) := do
  match ← Channel.read ch { maxBytes := 65536 } with
  | .ok (.data bytes) => drainToTerminalP ch (acc ++ bytes)
  | .ok .eof => pure (acc, .ok .eof)
  | .error e => pure (acc, .error e)

private def closeSucceedsP (ch : Channel) : Runtime.Pinned Bool :=
  Runtime.Pinned.handle (do Channel.close ch; pure true) (fun _ => pure false)

private def expectShutdownQueuedP (ch : Channel) (what : String) : Runtime.Pinned Unit := do
  match ← Channel.shutdown ch with
  | .ok .queued => pure ()
  | .ok other => raiseAssert s!"{what}: shutdown returned {repr other}, expected queued"
  | .error e => raiseAssert s!"{what}: shutdown refused {repr e}"

private def expectEofP (ch : Channel) (what : String) : Runtime.Pinned Unit := do
  match ← Channel.read ch {} with
  | .ok .eof => pure ()
  | .ok (.data bytes) => raiseAssert s!"{what}: read data ({bytes.size} bytes) instead of eof"
  | .error e => raiseAssert s!"{what}: read error {repr e} instead of eof"

private def expectClosedReadP (ch : Channel) (what : String) : Runtime.Pinned Unit := do
  match ← Channel.read ch {} with
  | .error .closed => pure ()
  | .ok .eof => raiseAssert s!"{what}: read returned eof, expected .closed"
  | .ok (.data bytes) => raiseAssert s!"{what}: read returned {bytes.size} bytes, expected .closed"
  | .error e => raiseAssert s!"{what}: read returned {repr e}, expected .closed"

private def expectClosedWriteP (ch : Channel) (what : String) : Runtime.Pinned Unit := do
  match ← Channel.write ch payloadB with
  | .error .closed => pure ()
  | .ok () => raiseAssert s!"{what}: write succeeded, expected .closed"
  | .error e => raiseAssert s!"{what}: write returned {repr e}, expected .closed"

/-! ## CH1 — verified client exchange -/

private def scenarioCH1 : IO Unit :=
  withPeer #["tls-exchange", "fixtures/trusted-leaf.pem", "fixtures/trusted-leaf-key.pem"]
    fun peer => do
      let port ← leadPort peer
      let clock ← newClock
      let addr := Runtime.loopback port.toUInt16
      let res ← runClientEpisode addr fun _ pc => do
        match ← Channel.client pc (clientConfig "localhost" "fixtures/trusted-ca.pem")
            { clock := clock } with
        | .error e => raiseAssert s!"CH1 client handshake refused: {repr e}"
        | .ok ch =>
            match ← Channel.write ch payloadA with
            | .error e => raiseAssert s!"CH1 write refused: {repr e}"
            | .ok () =>
                let got ← readExactlyP ch payloadBSize ByteArray.empty
                if got != payloadB then
                  raiseAssert s!"CH1 response differs ({got.size} of {payloadB.size} bytes)"
                Channel.close ch
                pure (.ok ())
      unwrapEpisode res
      expectLine peer "HANDSHAKE ok"
      expectPeerHex peer "REQUEST" payloadA "CH1 request"
      expectPeerHex peer "RESPONSE" payloadB "CH1 response"

/-! ## CH2 — verified server exchange -/

private def scenarioCH2 : IO Unit := do
  let clock ← newClock
  let serverCtx ← newServerContext
  let hooks ← Runtime.Hooks.new
  let body : Runtime.PinnedConn → Runtime.Pinned Unit := fun pc => do
    match ← Channel.server pc serverCtx { clock := clock } with
    | .error e => raiseAssert s!"CH2 server handshake refused: {repr e}"
    | .ok ch =>
        let got ← readExactlyP ch payloadASize ByteArray.empty
        if got != payloadA then
          raiseAssert s!"CH2 server read differs ({got.size} of {payloadA.size} bytes)"
        match ← Channel.write ch payloadB with
        | .error e => raiseAssert s!"CH2 server write refused: {repr e}"
        | .ok () =>
            Channel.close ch
            pure ()
  let (port, serverTask) ← startServer (Runtime.loopback 0) hooks (some 1) body
  withPeer #["tls-client-exchange", toString port, "fixtures/trusted-ca.pem"] fun peer => do
    expectLine peer "HANDSHAKE ok"
    expectPeerHex peer "SENT" payloadA "CH2 sent request"
    expectPeerHex peer "RECEIVED" payloadB "CH2 received response"
    unwrapServerTask serverTask
  Tls.Server.Context.free serverCtx

/-! ## CH3 — untrusted CA refused -/

private def scenarioCH3 : IO Unit :=
  withPeer #["tls-handshake", "fixtures/untrusted-leaf.pem", "fixtures/untrusted-leaf-key.pem"]
    fun peer => do
      let port ← leadPort peer
      let clock ← newClock
      let addr := Runtime.loopback port.toUInt16
      let res ← runClientEpisode addr fun _ pc => do
        match ← Channel.client pc (clientConfig "localhost" "fixtures/trusted-ca.pem")
            { clock := clock } with
        | .ok ch =>
            let _ ← closeSucceedsP ch
            let _ ← Runtime.PinnedConn.close pc
            raiseAssert "CH3 expected .tls .untrustedCa, but a channel opened"
        | .error (.tls .untrustedCa) =>
            let _ ← Runtime.PinnedConn.close pc
            pure (.ok ())
        | .error e =>
            let _ ← Runtime.PinnedConn.close pc
            raiseAssert s!"CH3 expected .tls .untrustedCa, got {repr e}"
      unwrapEpisode res

/-! ## CH4 — hostname mismatch refused -/

private def scenarioCH4 : IO Unit :=
  withPeer #["tls-handshake", "fixtures/mismatch-leaf.pem", "fixtures/mismatch-leaf-key.pem"]
    fun peer => do
      let port ← leadPort peer
      let clock ← newClock
      let addr := Runtime.loopback port.toUInt16
      let res ← runClientEpisode addr fun _ pc => do
        match ← Channel.client pc (clientConfig "localhost" "fixtures/trusted-ca.pem")
            { clock := clock } with
        | .ok ch =>
            let _ ← closeSucceedsP ch
            let _ ← Runtime.PinnedConn.close pc
            raiseAssert "CH4 expected .tls .hostnameMismatch, but a channel opened"
        | .error (.tls .hostnameMismatch) =>
            let _ ← Runtime.PinnedConn.close pc
            pure (.ok ())
        | .error e =>
            let _ ← Runtime.PinnedConn.close pc
            raiseAssert s!"CH4 expected .tls .hostnameMismatch, got {repr e}"
      unwrapEpisode res

/-! ## CH5 — clean close_notify yields .eof on both ends -/

private def scenarioCH5 : IO Unit := do
  let clock ← newClock
  let serverCtx ← newServerContext
  let hooks ← Runtime.Hooks.new
  let body : Runtime.PinnedConn → Runtime.Pinned Unit := fun pc => do
    match ← Channel.server pc serverCtx { clock := clock } with
    | .error e => raiseAssert s!"CH5 server handshake refused: {repr e}"
    | .ok ch =>
        let got ← readExactlyP ch payloadASize ByteArray.empty
        if got != payloadA then
          raiseAssert s!"CH5 server read differs ({got.size} of {payloadA.size} bytes)"
        match ← Channel.write ch payloadB with
        | .error e => raiseAssert s!"CH5 server write refused: {repr e}"
        | .ok () =>
            expectShutdownQueuedP ch "CH5 server"
            expectEofP ch "CH5 server"
            Channel.close ch
            pure ()
  let (port, serverTask) ← startServer (Runtime.loopback 0) hooks (some 1) body
  let addr := Runtime.loopback port.toUInt16
  let clientRes ← runClientEpisode addr fun _ pc => do
    match ← Channel.client pc (clientConfig "localhost" "fixtures/trusted-ca.pem")
        { clock := clock } with
    | .error e => raiseAssert s!"CH5 client handshake refused: {repr e}"
    | .ok ch =>
        match ← Channel.write ch payloadA with
        | .error e => raiseAssert s!"CH5 client write refused: {repr e}"
        | .ok () =>
            let got ← readExactlyP ch payloadBSize ByteArray.empty
            if got != payloadB then
              raiseAssert s!"CH5 client read differs ({got.size} of {payloadB.size} bytes)"
            expectShutdownQueuedP ch "CH5 client"
            expectEofP ch "CH5 client"
            Channel.close ch
            pure (.ok ())
  unwrapEpisode clientRes
  unwrapServerTask serverTask
  Tls.Server.Context.free serverCtx

/-! ## CH6 — abrupt transport close on the server -/

private def scenarioCH6 : IO Unit := do
  let clock ← newClock
  let serverCtx ← newServerContext
  let hooks ← Runtime.Hooks.new
  let body : Runtime.PinnedConn → Runtime.Pinned Unit := fun pc => do
    match ← Channel.server pc serverCtx { clock := clock } with
    | .error e => raiseAssert s!"CH6 server handshake refused: {repr e}"
    | .ok ch =>
        let (data, term) ← drainToTerminalP ch ByteArray.empty
        if data != truncPrefix then
          raiseAssert s!"CH6 server read differs from the fixed prefix ({data.size} of {truncPrefixSize} bytes)"
        match term with
        | .ok .eof => raiseAssert "CH6 server read returned clean eof after abrupt close"
        | .ok (.data _) => raiseAssert "CH6 server read returned data after terminal accumulation"
        | .error (.serverTls (.refused .truncated _)) =>
            let _ ← closeSucceedsP ch
            pure ()
        | .error e =>
            raiseAssert s!"CH6 expected .serverTls (.refused .truncated _), got {repr e}"
  let (port, serverTask) ← startServer (Runtime.loopback 0) hooks (some 1) body
  withPeer #["tls-abrupt", toString port, "fixtures/trusted-ca.pem"] fun peer => do
    expectLine peer "HANDSHAKE ok"
    expectPeerHex peer "PREFIX" truncPrefix "CH6 prefix"
    expectLine peer s!"ABRUPT {truncPrefixSize}"
    unwrapServerTask serverTask
  Tls.Server.Context.free serverCtx

/-! ## CH7 — abrupt transport close on the client -/

private def scenarioCH7 : IO Unit :=
  withPeer #["tls-truncate", "fixtures/trusted-leaf.pem", "fixtures/trusted-leaf-key.pem"]
    fun peer => do
      let port ← leadPort peer
      let clock ← newClock
      let addr := Runtime.loopback port.toUInt16
      let res ← runClientEpisode addr fun _ pc => do
        match ← Channel.client pc (clientConfig "localhost" "fixtures/trusted-ca.pem")
            { clock := clock } with
        | .error e => raiseAssert s!"CH7 client handshake refused: {repr e}"
        | .ok ch =>
            let (data, term) ← drainToTerminalP ch ByteArray.empty
            if data != truncPrefix then
              raiseAssert s!"CH7 client read differs from the fixed prefix ({data.size} of {truncPrefixSize} bytes)"
            match term with
            | .ok .eof => raiseAssert "CH7 client read returned clean eof after abrupt close"
            | .ok (.data _) => raiseAssert "CH7 client read returned data after terminal accumulation"
            | .error (.tls .truncated) =>
                let _ ← closeSucceedsP ch
                pure (.ok ())
            | .error e =>
                raiseAssert s!"CH7 expected .tls .truncated, got {repr e}"
      unwrapEpisode res
      expectLine peer "HANDSHAKE ok"
      expectPeerHex peer "PREFIX" truncPrefix "CH7 prefix"
      expectLine peer s!"ABRUPT {truncPrefixSize}"

/-! ## CH8 — deadline without recalling the accepted native read -/

private partial def advanceDeadline (hc : Runtime.HarnessClock)
    (stopRef : IO.Ref Bool) : IO Unit := do
  if ← stopRef.get then pure ()
  else
    let pending ← Runtime.HarnessClock.pending hc
    if pending == 0 then advanceDeadline hc stopRef
    else
      let moved ← Runtime.HarnessClock.advance hc
      if moved then pure ()
      else advanceDeadline hc stopRef

private def scenarioCH8 : IO Unit := do
  let hc ← Runtime.HarnessClock.new
  let clock := Runtime.HarnessClock.clock hc
  withPeer #["tls-withhold", "fixtures/trusted-leaf.pem", "fixtures/trusted-leaf-key.pem"]
    fun peer => do
      let port ← leadPort peer
      let addr := Runtime.loopback port.toUInt16
      let stopRef ← IO.mkRef false
      let helper ← IO.asTask (advanceDeadline hc stopRef) Task.Priority.dedicated
      let res ← try
        runClientEpisode addr fun _ pc => do
          match ← Channel.client pc (clientConfig "localhost" "fixtures/trusted-ca.pem")
              { clock := clock } with
          | .error e => raiseAssert s!"CH8 client handshake refused: {repr e}"
          | .ok ch =>
              pExpectLine peer "HANDSHAKE ok"
              match ← Channel.read ch
                  { maxBytes := 4096
                    deadline := some (1000 : Std.Time.Millisecond.Offset)
                    stop := none } with
              | .error .deadline => pure ()
              | .error e => raiseAssert s!"CH8 read returned {repr e}, expected .deadline"
              | .ok .eof => raiseAssert "CH8 read returned eof, expected .deadline"
              | .ok (.data bytes) =>
                  raiseAssert s!"CH8 read returned {bytes.size} bytes, expected .deadline"
              expectClosedReadP ch "CH8 post-deadline"
              expectClosedWriteP ch "CH8 post-deadline"
              pSend peer "CHECK_OPEN"
              pExpectLine peer "OPEN ok"
              let closedOk ← closeSucceedsP ch
              if !closedOk then raiseAssert "CH8 close failed"
              pure (.ok ())
      finally
        stopRef.set true
        try
          let _ ← IO.wait helper
          pure ()
        catch _ => pure ()
      unwrapEpisode res
      peer.sendLine "RELEASE"
      expectClosedLine peer "CH8"

/-! ## CH9 — stop control without recalling the accepted native read -/

private partial def cancelWhenParked (task : LeanIn.Task.Task Unit)
    (stopRef : IO.Ref Bool) (e : Exec) : IO Unit := do
  if ← stopRef.get then pure ()
  else
    let waiting ← LeanIn.Task.Join.waiterCount task.cell
    if waiting > 0 then
      LeanIn.Task.Task.cancel task (Runtime.sharedPush e) ()
    else
      cancelWhenParked task stopRef e

private def scenarioCH9 : IO Unit := do
  let clock ← newClock
  withPeer #["tls-withhold", "fixtures/trusted-leaf.pem", "fixtures/trusted-leaf-key.pem"]
    fun peer => do
      let port ← leadPort peer
      let addr := Runtime.loopback port.toUInt16
      let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
      let cell ← LeanIn.Task.Join.new (α := Unit)
      let token ← LeanIn.Task.Cancel.new
      let stopTask : LeanIn.Task.Task Unit := ⟨cell, token⟩
      let stopRef ← IO.mkRef false
      let helper ← IO.asTask (cancelWhenParked stopTask stopRef e) Task.Priority.dedicated
      let res ← try
        runPinnedEpisodeOn e addr fun pc => do
          match ← Channel.client pc (clientConfig "localhost" "fixtures/trusted-ca.pem")
              { clock := clock } with
          | .error e => raiseAssert s!"CH9 client handshake refused: {repr e}"
          | .ok ch =>
              pExpectLine peer "HANDSHAKE ok"
              match ← Channel.read ch
                  { maxBytes := 4096
                    deadline := none
                    stop := some stopTask } with
              | .error .cancelled => pure ()
              | .error e => raiseAssert s!"CH9 read returned {repr e}, expected .cancelled"
              | .ok .eof => raiseAssert "CH9 read returned eof, expected .cancelled"
              | .ok (.data bytes) =>
                  raiseAssert s!"CH9 read returned {bytes.size} bytes, expected .cancelled"
              expectClosedReadP ch "CH9 post-cancel"
              expectClosedWriteP ch "CH9 post-cancel"
              pSend peer "CHECK_OPEN"
              pExpectLine peer "OPEN ok"
              let closedOk ← closeSucceedsP ch
              if !closedOk then raiseAssert "CH9 close failed"
              pure (.ok ())
      finally
        stopRef.set true
        try
          let _ ← IO.wait helper
          pure ()
        catch _ => pure ()
      unwrapEpisode res
      peer.sendLine "RELEASE"
      expectClosedLine peer "CH9"

/-! ## CH10 — post-close operations and idempotent close -/

private def scenarioCH10 : IO Unit :=
  withPeer #["tls-exchange", "fixtures/trusted-leaf.pem", "fixtures/trusted-leaf-key.pem"]
    fun peer => do
      let port ← leadPort peer
      let clock ← newClock
      let addr := Runtime.loopback port.toUInt16
      let res ← runClientEpisode addr fun _ pc => do
        match ← Channel.client pc (clientConfig "localhost" "fixtures/trusted-ca.pem")
            { clock := clock } with
        | .error e => raiseAssert s!"CH10 client handshake refused: {repr e}"
        | .ok ch =>
            match ← Channel.write ch payloadA with
            | .error e => raiseAssert s!"CH10 write refused: {repr e}"
            | .ok () =>
                let got ← readExactlyP ch payloadBSize ByteArray.empty
                if got != payloadB then
                  raiseAssert s!"CH10 response differs ({got.size} of {payloadB.size} bytes)"
                let close1 ← closeSucceedsP ch
                if !close1 then raiseAssert "CH10 first close failed"
                let close2 ← closeSucceedsP ch
                if !close2 then raiseAssert "CH10 second close failed"
                expectClosedReadP ch "CH10 post-close"
                expectClosedWriteP ch "CH10 post-close"
                pure (.ok ())
      unwrapEpisode res
      expectLine peer "HANDSHAKE ok"
      expectPeerHex peer "REQUEST" payloadA "CH10 request"
      expectPeerHex peer "RESPONSE" payloadB "CH10 response"

/-! ## CH11 — output-drain barriers at handshake, write, and shutdown -/

private def scenarioCH11 : IO Unit :=
  withPeer #["tls-hello-gate", "fixtures/trusted-leaf.pem", "fixtures/trusted-leaf-key.pem"]
    fun peer => do
      let port ← leadPort peer
      let clock ← newClock
      let addr := Runtime.loopback port.toUInt16
      let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
      let epTask ← IO.asTask (runPinnedEpisodeOn e addr fun pc => do
        match ← Channel.client pc (clientConfig "localhost" "fixtures/trusted-ca.pem")
            { clock := clock } with
        | .error e => raiseAssert s!"CH11 client handshake refused: {repr e}"
        | .ok ch =>
            pExpectLine peer "HANDSHAKE ok"
            match ← Channel.write ch payloadB with
            | .error e => raiseAssert s!"CH11 write refused: {repr e}"
            | .ok () =>
                let requestLine ← pNext peer "REQUEST"
                if requestLine.startsWith "ERROR" then raiseSetup s!"peer reported {requestLine}"
                match stripPrefix "REQUEST " requestLine with
                | none =>
                    raiseAssert s!"CH11 expected REQUEST <hex>, got '{requestLine.take 100}'"
                | some hex =>
                    match hexDecode hex with
                    | none => raiseAssert "CH11 malformed REQUEST hex"
                    | some bytes =>
                        if bytes != payloadB then
                          raiseAssert s!"CH11 peer parsed {bytes.size} request bytes differing from payload"
                expectShutdownQueuedP ch "CH11"
                let closeLine ← pNext peer "CLOSE"
                if closeLine.startsWith "ERROR" then raiseSetup s!"peer reported {closeLine}"
                if closeLine != "CLOSE clean" then
                  raiseAssert s!"CH11 peer did not observe clean close_notify: {closeLine}"
                expectEofP ch "CH11"
                Channel.close ch
                pure (.ok ())) Task.Priority.dedicated
      let helloLine ← peer.expectSomeLine "CLIENT_HELLO"
      if helloLine.startsWith "ERROR" then raiseSetup s!"peer reported {helloLine}"
      if helloLine != "CLIENT_HELLO" then
        raiseAssert s!"CH11 expected CLIENT_HELLO before release, got '{helloLine.take 100}'"
      peer.sendLine "RELEASE"
      match ← IO.wait epTask with
      | .error e => throw e
      | .ok inner => unwrapEpisode inner

end ChannelContract

open ChannelContract

public def main (args : List String) : IO UInt32 := do
  let runOne (id : String) : IO Unit :=
    match id with
    | "CH1" => scenarioCH1
    | "CH2" => scenarioCH2
    | "CH3" => scenarioCH3
    | "CH4" => scenarioCH4
    | "CH5" => scenarioCH5
    | "CH6" => scenarioCH6
    | "CH7" => scenarioCH7
    | "CH8" => scenarioCH8
    | "CH9" => scenarioCH9
    | "CH10" => scenarioCH10
    | "CH11" => scenarioCH11
    | _ => raiseSetup s!"unknown scenario '{id}'"
  let id := match args with
    | [id] => id
    | _ => ""
  let status ←
    try
      if id.isEmpty then
        raiseSetup "usage: amqp-leanin-channel-contract CH1..CH11"
      runOne id
      IO.println s!"{id}: pass"
      pure (0 : UInt32)
    catch e =>
      let msg := toString e
      IO.eprintln s!"{id}: {msg}"
      if msg.startsWith "ASSERT:" then pure (1 : UInt32)
      else pure (2 : UInt32)
  try Runtime.Io.stop catch _ => pure ()
  pure status
