import LeanIn
import LeanIn.Runtime.Net
import LeanIn.Runtime.Clock
import Tls
import AmqpLeanIn.Channel
import AmqpLeanIn.Error
import AmqpLeanIn.Client
import Client.Sasl
import Client.Profile.RabbitMQ

/-!
# Client behavior-contract driver

Compiled caller for the `AmqpLeanIn.Client` contracts AC1–AC20. The scenario
identifier is the single command-line argument. Exit status 0 means the
scenario's own assertion holds, 1 means its own assertion failed, and 2 means a
setup failure that never reached the assertion.

Every scenario drives the public `AmqpLeanIn.Client` boundary and the
independent loopback peer `peer.py`. Payloads, fixtures, and peer report lines
are fixed here and in `peer.py`. No assertion reads elapsed time or random
input; `HarnessClock` supplies virtual time where a deadline or stop is armed.
-/

open LeanIn
open AmqpLeanIn

namespace ClientContract

private abbrev Exec := LeanIn.Sched.Executor LeanIn.Task.Item 256

private abbrev ClientHandle := AmqpLeanIn.Client.Client
private abbrev ClientError := AmqpLeanIn.Client.Error
private abbrev CMessage := AmqpLeanIn.Client.Message
private abbrev COptions := AmqpLeanIn.Client.Options
private abbrev CAccounting := AmqpLeanIn.Client.Accounting
private abbrev CEntry := AmqpLeanIn.Client.AccountingEntry
private abbrev CObs := AmqpLeanIn.Client.Observations
private abbrev CReceived := AmqpLeanIn.Client.Received
private abbrev CDelivery := AmqpLeanIn.Client.Delivery

private instance : Inhabited (Runtime.Pinned α) :=
  ⟨Runtime.Pinned.fail default⟩

private abbrev EA (α : Type) := LeanIn.Task.EAsync IO.Error α

private def failAssert {α : Type} (msg : String) : EA α :=
  throw (IO.userError ("ASSERT: " ++ msg))

private def failSetup {α : Type} (msg : String) : EA α :=
  throw (IO.userError ("SETUP: " ++ msg))

private def ioA {α : Type} (act : IO α) : EA α :=
  LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.ofIO act)

private def capture {α : Type} (a : LeanIn.Task.EAsync ClientError α) :
    EA (Except ClientError α) :=
  LeanIn.Task.EAsync.ofAsync a

private def require (cond : Bool) (msg : String) : EA Unit :=
  if cond then pure () else failAssert msg

private def requireSetup (cond : Bool) (msg : String) : EA Unit :=
  if cond then pure () else failSetup msg

private def optionSetup {α : Type} (o : Option α) (msg : String) : EA α :=
  match o with
  | some v => pure v
  | none => failSetup msg

private def yieldEA : EA Unit := do
  let h ← LeanIn.Task.MonadAsync.spawn (pure () : EA Unit)
  LeanIn.Task.MonadAwait.await h

private def expectOk {α : Type} (res : Except ClientError α) (what : String) : EA α :=
  match res with
  | .ok v => pure v
  | .error e => failSetup s!"{what} failed: {repr e}"

private def expectProtocol {α : Type} (res : Except ClientError α)
    (cond reason what : String) : EA Unit :=
  match res with
  | .error (.protocol c r _) =>
      require (c == cond && r == reason)
        s!"{what}: expected protocol ({cond}, {reason}), got ({c}, {r})"
  | .error e => failAssert s!"{what}: expected protocol ({cond}, {reason}), got {repr e}"
  | .ok _ => failAssert s!"{what}: expected protocol ({cond}, {reason}), got success"

private def protocolError? {α : Type} (res : Except ClientError α) :
    Option (String × String × String) :=
  match res with
  | .error (.protocol c r m) => some (c, r, m)
  | _ => none

private def expectClosed {α : Type} (res : Except ClientError α) (what : String) : EA Unit :=
  match res with
  | .error .closed => pure ()
  | .error e => failAssert s!"{what}: expected Error.closed, got {repr e}"
  | .ok _ => failAssert s!"{what}: expected Error.closed, got success"

private def illegalStateCond : String := SpecAMQP.Client.Session.illegalStateCondition
private def invalidFieldCond : String := SpecAMQP.Client.Session.invalidFieldCondition
private def unattachedHandleCond : String := SpecAMQP.Client.Link.unattachedHandleCondition
private def framingErrorCond : String := SpecAMQP.Spec.Connection.framingError

/-! ## Fixed payloads and message helpers -/

private def fixedPayload (size mul add : Nat) : ByteArray :=
  Id.run do
    let mut arr : Array UInt8 := Array.emptyWithCapacity size
    for i in [0:size] do
      arr := arr.push (UInt8.ofNat ((i * mul + add) % 256))
    return ByteArray.mk arr

private def msgA : ByteArray := fixedPayload 41 29 7
private def msgB : ByteArray := fixedPayload 67 37 19
private def msgD : ByteArray := fixedPayload 23 13 3
private def msgD0 : ByteArray := fixedPayload 19 17 5
private def msgD1 : ByteArray := fixedPayload 31 23 11
private def msgD2 : ByteArray := fixedPayload 43 31 13
private def msgD3 : ByteArray := fixedPayload 59 41 17
private def msgBar1 : ByteArray := fixedPayload 17 7 1
private def msgBar2 : ByteArray := fixedPayload 29 11 2
private def msgFatal : ByteArray := fixedPayload 11 3 9
private def msgEpoch1 : ByteArray := fixedPayload 19 17 5
private def msgEpoch2 : ByteArray := fixedPayload 31 23 11

private def descriptorCode (typeName : String) : Nat :=
  match SpecAMQP.Generated.Oasis.descriptorOf typeName with
  | some d => d.domain * 2 ^ 32 + d.code
  | none => 0

private def dataMessage (payload : ByteArray) : CMessage :=
  { sections :=
      [ .described (.ulong (descriptorCode "data")) (.binary payload.data) ] }

private def messageData? (m : CMessage) : Option ByteArray :=
  match m.sections with
  | [sec] =>
      match sec with
      | .described (.ulong code) (.binary payload) =>
          if code == descriptorCode "data" then some (ByteArray.mk payload) else none
      | _ => none
  | _ => none

private def outcomeValue (typeName : String) : SpecAMQP.Spec.Codec.Value :=
  .described (.ulong (descriptorCode typeName)) (.list [])

private def outcomeMarker (typeName : String) : String :=
  s!"described:{descriptorCode typeName}:list:0"

private def be32Tag (n : Nat) : ByteArray :=
  ByteArray.mk #[
    UInt8.ofNat ((n / 2 ^ 24) % 256),
    UInt8.ofNat ((n / 2 ^ 16) % 256),
    UInt8.ofNat ((n / 2 ^ 8) % 256),
    UInt8.ofNat (n % 256)]

private def entryMatches (e : CEntry) (epoch id : Nat) (tag : ByteArray)
    (outcome : Option SpecAMQP.Spec.Codec.Value) : Bool :=
  e.epoch == epoch && e.deliveryId == id && e.deliveryTag == tag.data &&
    e.outcome == outcome

private def entryEq (a b : CEntry) : Bool :=
  a.epoch == b.epoch && a.deliveryId == b.deliveryId &&
    a.deliveryTag == b.deliveryTag && a.outcome == b.outcome

private def entriesEq (xs ys : List CEntry) : Bool :=
  xs.length == ys.length && (xs.zip ys).all (fun pair => entryEq pair.1 pair.2)

/-! ## Byte, string, and line helpers -/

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

private def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (n + '0'.toNat)
  else Char.ofNat (n - 10 + 'a'.toNat)

private def toHex (bytes : ByteArray) : String :=
  String.join (bytes.data.toList.map fun b =>
    String.ofList [hexChar (b.toNat / 16), hexChar (b.toNat % 16)])

private def parsePort (line : String) : Option Nat :=
  match stripPrefix "READY " line with
  | some rest => (chomp rest).toNat?
  | none => none

private def tokensOf (s : String) : List String :=
  (s.splitOn " ").filter (fun t => !t.isEmpty)

private def afterWord (word : String) (line : String) : Option (List String) :=
  let rec go : List String → Option (List String)
    | [] => none
    | t :: rest => if t == word then some rest else go rest
  go (tokensOf line)

private def parseKV (tok : String) : Option (String × String) :=
  match tok.splitOn "=" with
  | [k, v] => some (k, v)
  | _ => none

private def kvsAfter (word : String) (line : String) : List (String × String) :=
  match afterWord word line with
  | some toks => toks.filterMap parseKV
  | none => []

private def kv? (kvs : List (String × String)) (key : String) : Option String :=
  (kvs.find? (fun pair => pair.1 == key)).map (fun pair => pair.2)

private def parseOutboundLine (word : String) (line : String) :
    Option (Nat × ByteArray × Nat × ByteArray × Nat) :=
  match afterWord word line with
  | some [idS, tagS, fmtS, dataS, othersS] => do
      let id ← idS.toNat?
      let tag ← hexDecode tagS
      let fmt ← fmtS.toNat?
      let data ← hexDecode dataS
      let others ← othersS.toNat?
      pure (id, tag, fmt, data, others)
  | _ => none

private def parseEpochTransferLine (line : String) :
    Option (Nat × ByteArray × Nat × ByteArray × Nat) :=
  match afterWord "TRANSFER" line with
  | some toks =>
      let kvs := toks.filterMap parseKV
      match kv? kvs "id", kv? kvs "tag", kv? kvs "format",
          kv? kvs "data", kv? kvs "others" with
      | some idS, some tagS, some fmtS, some dataS, some othersS => do
          let id ← idS.toNat?
          let tag ← hexDecode tagS
          let fmt ← fmtS.toNat?
          let data ← hexDecode dataS
          let others ← othersS.toNat?
          pure (id, tag, fmt, data, others)
      | _, _, _, _, _ => none
  | none => none

private def parseInboundLine (line : String) : Option (Nat × ByteArray × ByteArray) :=
  match afterWord "INBOUND" line with
  | some [idS, tagS, dataS] => do
      let id ← idS.toNat?
      let tag ← hexDecode tagS
      let data ← hexDecode dataS
      pure (id, tag, data)
  | _ => none

private def parseFatalLine (line : String) :
    Option (Nat × Nat × ByteArray × ByteArray) :=
  match afterWord "FATAL_SENT" line with
  | some toks =>
      let kvs := toks.filterMap parseKV
      match kv? kvs "handle", kv? kvs "id", kv? kvs "tag", kv? kvs "data" with
      | some hS, some idS, some tagS, some dataS => do
          let h ← hS.toNat?
          let id ← idS.toNat?
          let tag ← hexDecode tagS
          let data ← hexDecode dataS
          pure (h, id, tag, data)
      | _, _, _, _ => none
  | none => none

private structure FlowFields where
  nextIncoming : Option Nat := none
  incomingWindow : Option Nat := none
  nextOutgoing : Option Nat := none
  outgoingWindow : Option Nat := none
  handle : Option Nat := none
  deliveryCount : Option Nat := none
  linkCredit : Option Nat := none
  drain : Option Bool := none

private def optNatToken (s : String) : Option Nat :=
  if s == "-" then none else s.toNat?

private def optBoolToken (s : String) : Option Bool :=
  if s == "true" || s == "True" then some true
  else if s == "false" || s == "False" then some false
  else none

private def parseFlowFieldsTokens (toks : List String) : Option FlowFields :=
  match toks with
  | [a, b, c, d, e, f, g, h] =>
      some { nextIncoming := optNatToken a, incomingWindow := optNatToken b,
             nextOutgoing := optNatToken c, outgoingWindow := optNatToken d,
             handle := optNatToken e, deliveryCount := optNatToken f,
             linkCredit := optNatToken g, drain := optBoolToken h }
  | _ => none

private def parseFlowLine (word : String) (line : String) : Option FlowFields :=
  match afterWord word line with
  | some toks => parseFlowFieldsTokens (toks.take 8)
  | none => none

private def parseEpochFramesLine (line : String) : Option String :=
  match afterWord "FRAMES" line with
  | some toks => some (String.intercalate " " toks)
  | none => none

private def parseAppOctetsLine (line : String) : Option Nat :=
  match afterWord "APP_OCTETS" line with
  | some [nS] => nS.toNat?
  | _ => none

private def stateValueOfMarker (s : String) : Option SpecAMQP.Spec.Codec.Value :=
  match s.splitOn ":" with
  | ["described", codeS, "list", "0"] => do
      let code ← codeS.toNat?
      pure (.described (.ulong code) (.list []))
  | _ => none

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
  | none => throw (IO.userError s!"SETUP: peer closed before {what}")

private def withPeer {α : Type} (args : Array String) (body : Peer → IO α) : IO α := do
  let peer ← spawnPeer args
  try body peer
  finally peer.stop

private def awaitJoin {α : Type} (cell : LeanIn.Task.Join α) : LeanIn.Task.Async α :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady cell ctx k⟩

private def awaitJoinEA {α : Type} (cell : LeanIn.Task.Join α) : EA α :=
  LeanIn.Task.EAsync.ofAsync (awaitJoin cell)

private def peerLine (p : Peer) (what : String) : EA String := do
  let cell ← ioA (LeanIn.Task.Join.new (α := Except IO.Error String))
  let push ← LeanIn.Task.EAsync.ofAsync LeanIn.Task.Async.resumeShared
  let _ ← ioA (IO.asTask (do
    let res : Except IO.Error String ←
      try pure (.ok (← p.expectSomeLine what))
      catch err => pure (.error err)
    let _ ← LeanIn.Task.Join.resolveFirst? cell push res
    pure ()) Task.Priority.dedicated)
  let line ← match (← awaitJoinEA cell) with
    | .ok line => pure line
    | .error err => throw err
  if line.startsWith "ERROR" || line.startsWith "PEER " then
    failSetup s!"peer reported {line}"
  else pure line

private def peerLineIO (p : Peer) (what : String) : IO String := do
  let line ← p.expectSomeLine what
  if line.startsWith "ERROR" || line.startsWith "PEER " then
    throw (IO.userError s!"SETUP: peer reported {line}")
  else pure line

private def pSendLine (p : Peer) (line : String) : EA Unit :=
  ioA (p.sendLine line)

private def expectPeer (p : Peer) (expected : String) : EA Unit := do
  let line ← peerLine p expected
  if line == expected then pure ()
  else failAssert s!"expected peer line '{expected}', got '{line.take 120}'"

private def expectPeerSetup (p : Peer) (expected : String) : EA Unit := do
  let line ← peerLine p expected
  if line == expected then pure ()
  else failSetup s!"expected peer line '{expected}', got '{line.take 120}'"

private def peerPort (p : Peer) : EA Nat := do
  let line ← ioA (p.expectSomeLine "READY")
  match parsePort line with
  | some port => pure port
  | none => failSetup s!"expected READY <port>, got '{line.take 100}'"

private def expectCloseFrames (p : Peer) (what : String) : EA Unit := do
  expectPeer p "FRAME detach"
  expectPeer p "FRAME detach"
  expectPeer p "FRAME end"
  expectPeer p "FRAME close"
  let line ← peerLine p "TEARDOWN"
  require (line.startsWith "TEARDOWN eof") s!"{what}: peer did not observe connection end: {line}"

/-! ## Executor episode helpers -/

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

private def runProgramOn (e : Exec) (prog : EA Unit) : IO (Except IO.Error Unit) := do
  let tok ← LeanIn.Task.Cancel.new
  let resultCell ← Std.Mutex.new (none : Option (Except IO.Error Unit))
  let caller : LeanIn.Task.Async Unit := do
    let ctx := mkCtx e tok
    let cell ← LeanIn.Task.Join.new (α := Except IO.Error Unit)
    prog.step (fun r _ => do
      let _ ← LeanIn.Task.Join.resolveFirst? cell (Runtime.sharedPush e) r
      pure ()) ctx
    let r ← awaitJoin cell
    LeanIn.Task.Async.ofIO do
      resultCell.atomically do
        set (some r)
    LeanIn.Task.Async.ofIO (Sched.Executor.stop e)
    pure ()
  Runtime.runFresh e caller
  let r ← resultCell.atomically do pure (← get)
  pure (r.getD (.error (IO.userError "owner program produced no result")))

private def runEpisode (prog : Exec → EA Unit) : IO Unit := do
  let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
  match ← runProgramOn e (prog e) with
  | .ok () => pure ()
  | .error err => throw err

private def newClockIO : IO Runtime.Clock := do
  let hc ← Runtime.HarnessClock.new
  pure (Runtime.HarnessClock.clock hc)

private def newClock : EA Runtime.Clock :=
  ioA newClockIO

private def optionsFor (clock : Runtime.Clock) (epoch : Nat := 1)
    (mode : AmqpLeanIn.Client.ReceiveMode := .autoSettle)
    (batch : Nat := 16384) : COptions :=
  { clock := clock
    caFile := some "../channel/fixtures/trusted-ca.pem"
    receiveMode := mode
    epoch := epoch
    writeBatchBytes := batch }

private def connectOk (e : Exec) (addr : Std.Net.SocketAddress)
    (opts : COptions) (what : String) : EA ClientHandle := do
  let res ← capture (AmqpLeanIn.Client.connect e addr "localhost" opts)
  expectOk res what

/-! ## SASL handler for AC9 and AC10 -/

private abbrev PM (α : Type) := Runtime.Pinned (Except ClientError α)

private def pmBind {α β : Type} (a : PM α) (f : α → PM β) : PM β :=
  Runtime.Pinned.bind a (fun r =>
    match r with
    | Except.ok v => f v
    | Except.error e => Runtime.Pinned.ret (Except.error e))

private def pmPure {α : Type} (v : α) : PM α :=
  Runtime.Pinned.ret (Except.ok v)

private def pmThrow {α : Type} (e : ClientError) : PM α :=
  Runtime.Pinned.ret (Except.error e)

private instance : Monad PM where
  pure := pmPure
  bind := pmBind

private instance : MonadExcept ClientError PM where
  throw := pmThrow
  tryCatch := fun a h =>
    Runtime.Pinned.bind a (fun r =>
      match r with
      | Except.ok v => Runtime.Pinned.ret (Except.ok v)
      | Except.error e => h e)

private def pmLift {α : Type} (a : Runtime.Pinned α) : PM α :=
  Runtime.Pinned.bind a (fun v => Runtime.Pinned.ret (Except.ok v))

private def saslResponseBytes : ByteArray :=
  ByteArray.mk (([0] ++ "tester".toUTF8.data.toList ++ [0] ++
    "fixed-secret".toUTF8.data.toList).toArray)

private def saslProfile : SpecAMQP.Client.Profile.RabbitMQ.Profile := {}

private def saslRefusalError (r : SpecAMQP.Spec.Connection.Refusal) : ClientError :=
  if r.reasonClass == "auth" then
    .authentication "PLAIN" "invalid-credentials"
  else
    .transport (.net (.io (r.reasonClass ++ ": " ++ r.detail)))

private def effectsBytes (effects : List (SpecAMQP.Client.State.Effect Empty)) : ByteArray :=
  Id.run do
    let mut acc := ByteArray.empty
    for eff in effects do
      match eff with
      | .octets data => acc := acc ++ ByteArray.mk data
      | _ => pure ()
    return acc

private def writeSaslEffects (ch : AmqpLeanIn.Channel)
    (effects : List (SpecAMQP.Client.State.Effect Empty)) : PM Unit := do
  let bytes := effectsBytes effects
  if bytes.isEmpty then pure ()
  else
    let r ← pmLift (AmqpLeanIn.Channel.write ch bytes)
    match r with
    | .ok () => pure ()
    | .error ce => throw (.transport ce)

private def saslReadSome (ch : AmqpLeanIn.Channel) : PM ByteArray := do
  let r ← pmLift (AmqpLeanIn.Channel.read ch { maxBytes := 65536 })
  match r with
  | .ok (.data bytes) => pure bytes
  | .ok .eof => throw (.transport .closed)
  | .error ce => throw (.transport ce)

private def be32Bytes (bytes : ByteArray) (start : Nat) : Nat :=
  (bytes.data.extract start (start + 4)).foldl
    (fun acc byte => acc * 256 + byte.toNat) 0

private partial def saslRun (profile : SpecAMQP.Client.Profile.RabbitMQ.Profile)
    (ch : AmqpLeanIn.Channel) (engine : SpecAMQP.Client.Sasl.Engine)
    (buf : ByteArray) (headerDone sentInit : Bool) : PM Unit := do
  if !headerDone then
    if buf.size < 8 then do
      let more ← saslReadSome ch
      saslRun profile ch engine (buf ++ more) false sentInit
    else do
      let hdr := buf.extract 0 8
      let rest := buf.extract 8 buf.size
      match SpecAMQP.Client.Sasl.step profile engine (.octets hdr.data) with
      | .error refusal => throw (saslRefusalError refusal)
      | .ok (engine', effects) => do
          writeSaslEffects ch effects
          saslRun profile ch engine' rest true sentInit
  else
    if buf.size >= 4 then do
      let size := be32Bytes buf 0
      if size >= 8 && buf.size >= size then do
        let frameBytes := buf.extract 0 size
        let rest := buf.extract size buf.size
        match SpecAMQP.Client.Sasl.step profile engine (.octets frameBytes.data) with
        | .error refusal => throw (saslRefusalError refusal)
        | .ok (engine', effects) => do
            writeSaslEffects ch effects
            if engine'.endpoint.layer == .amqp && engine'.endpoint.phase == .absent then
              pure ()
            else if !sentInit &&
                engine'.endpoint.phase == SpecAMQP.Spec.Connection.SaslPhase.mechanismsKnown then do
              match SpecAMQP.Client.Sasl.step profile engine'
                  (.request (.initiateWithResponse saslResponseBytes.data)) with
              | .error refusal => throw (saslRefusalError refusal)
              | .ok (engine'', effects2) => do
                  writeSaslEffects ch effects2
                  saslRun profile ch engine'' rest true true
            else
              saslRun profile ch engine' rest true sentInit
      else do
        let more ← saslReadSome ch
        saslRun profile ch engine (buf ++ more) true sentInit
    else do
      let more ← saslReadSome ch
      saslRun profile ch engine (buf ++ more) true sentInit

private def saslHandler : AmqpLeanIn.Client.SaslHandler := fun ch =>
  Runtime.Pinned.handle
    (match SpecAMQP.Client.Sasl.step saslProfile SpecAMQP.Client.Sasl.Engine.initial
        (.request .sendHeader) with
     | .error refusal => Runtime.Pinned.ret (.error (saslRefusalError refusal))
     | .ok (engine, effects) =>
         pmBind (writeSaslEffects ch effects) (fun _ =>
           saslRun saslProfile ch engine ByteArray.empty false false))
    (fun ioErr => pure (.error (.transport (.net (.io (toString ioErr))))))

/-! ## Accounting and observation assertions -/

private def checkOutstandingOne (acct : CAccounting) (epoch id : Nat)
    (tag : ByteArray) (outcome : Option SpecAMQP.Spec.Codec.Value)
    (what : String) : EA Unit := do
  require acct.settled.isEmpty s!"{what}: settled should be empty, got {repr acct.settled}"
  require acct.receivedUnsettled.isEmpty
    s!"{what}: receivedUnsettled should be empty, got {repr acct.receivedUnsettled}"
  match acct.outstanding with
  | [e] =>
      require (entryMatches e epoch id tag outcome)
        s!"{what}: outstanding entry differs: {repr e}"
  | _ => failAssert s!"{what}: expected one outstanding entry, got {repr acct.outstanding}"

private def checkSettledOne (acct : CAccounting) (epoch id : Nat)
    (tag : ByteArray) (outcome : Option SpecAMQP.Spec.Codec.Value)
    (what : String) : EA Unit := do
  require acct.outstanding.isEmpty
    s!"{what}: outstanding should be empty, got {repr acct.outstanding}"
  require acct.receivedUnsettled.isEmpty
    s!"{what}: receivedUnsettled should be empty, got {repr acct.receivedUnsettled}"
  match acct.settled with
  | [e] =>
      require (entryMatches e epoch id tag outcome)
        s!"{what}: settled entry differs: {repr e}"
  | _ => failAssert s!"{what}: expected one settled entry, got {repr acct.settled}"

private def checkTwoOutstanding (acct : CAccounting) (epoch : Nat)
    (what : String) : EA Unit := do
  require acct.settled.isEmpty s!"{what}: settled should be empty"
  require acct.receivedUnsettled.isEmpty s!"{what}: receivedUnsettled should be empty"
  match acct.outstanding with
  | [e0, e1] =>
      require (entryMatches e0 epoch 0 (be32Tag 0) none) s!"{what}: entry 0 differs: {repr e0}"
      require (entryMatches e1 epoch 1 (be32Tag 1) none) s!"{what}: entry 1 differs: {repr e1}"
  | _ => failAssert s!"{what}: expected two outstanding entries, got {repr acct.outstanding}"

/-! ## AC1 — loopback exchange -/

private def scenarioAC1 (e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let clock ← newClock
  let epoch := 5
  let opts := optionsFor clock epoch
  let client ← connectOk e (Runtime.loopback port.toUInt16) opts "AC1 connect"
  let sentId ← expectOk (← capture (AmqpLeanIn.Client.send client (dataMessage msgA))) "AC1 send"
  let outLine ← peerLine peer "OUTBOUND"
  let (outId, outTag, outFmt, outData, outOthers) ←
    optionSetup (parseOutboundLine "OUTBOUND" outLine) s!"AC1 malformed OUTBOUND line: {outLine}"
  require (outId == sentId) s!"AC1 outbound id {outId} differs from returned id {sentId}"
  require (outTag == be32Tag sentId) s!"AC1 outbound tag differs from big-endian id {sentId}"
  require (outFmt == 0) s!"AC1 outbound format {outFmt} is not 0"
  require (outData == msgA) s!"AC1 outbound payload differs from message A"
  require (outOthers == 0) s!"AC1 outbound carries {outOthers} non-Data section(s)"
  let acct0 ← expectOk (← capture (AmqpLeanIn.Client.accounting client)) "AC1 accounting before settlement"
  checkOutstandingOne acct0 epoch sentId (be32Tag sentId) none "AC1 before settlement"
  pSendLine peer "SETTLE"
  let dispSentLine ← peerLine peer "DISPOSITION_SENT"
  let kvs := kvsAfter "DISPOSITION_SENT" dispSentLine
  let acceptedMark := outcomeMarker "accepted"
  require (kv? kvs "role" == some "receiver") s!"AC1 peer disposition role differs: {dispSentLine}"
  require (kv? kvs "first" == some (toString sentId)) s!"AC1 peer disposition first differs: {dispSentLine}"
  require (kv? kvs "last" == some (toString sentId)) s!"AC1 peer disposition last differs: {dispSentLine}"
  require (kv? kvs "settled" == some "true") s!"AC1 peer disposition settled differs: {dispSentLine}"
  require (kv? kvs "state" == some acceptedMark) s!"AC1 peer disposition state differs: {dispSentLine}"
  let inLine ← peerLine peer "INBOUND"
  let (inId, inTag, inPayload) ← optionSetup (parseInboundLine inLine) s!"AC1 malformed INBOUND line: {inLine}"
  requireSetup (inId == 0 && inTag == be32Tag 0 && inPayload == msgB)
    s!"AC1 peer inbound fixture differs: {inLine}"
  let received ← expectOk (← capture (AmqpLeanIn.Client.receive client)) "AC1 receive"
  require (received.deliveryId == inId) s!"AC1 received delivery id differs"
  require (received.deliveryTag == inTag.data) s!"AC1 received delivery tag differs"
  require (received.epoch == epoch) s!"AC1 received epoch {received.epoch} differs from {epoch}"
  match messageData? received.message with
  | some data =>
      require (data == inPayload) s!"AC1 received payload differs from peer-reported inbound payload"
  | none => failAssert "AC1 received message is not one Data section"
  let dispLine ← peerLine peer "DISPOSITION"
  let recvKvs := kvsAfter "DISPOSITION" dispLine
  require (kv? recvKvs "role" == some "receiver") s!"AC1 client disposition role differs: {dispLine}"
  require (kv? recvKvs "first" == some (toString inId)) s!"AC1 client disposition first differs: {dispLine}"
  require (kv? recvKvs "last" == some (toString inId)) s!"AC1 client disposition last differs: {dispLine}"
  require (kv? recvKvs "settled" == some "true") s!"AC1 client disposition settled differs: {dispLine}"
  require (kv? recvKvs "state" == some acceptedMark) s!"AC1 client disposition state differs: {dispLine}"
  let acct1 ← expectOk (← capture (AmqpLeanIn.Client.accounting client)) "AC1 accounting after settlement"
  let acceptedValue := outcomeValue "accepted"
  checkSettledOne acct1 epoch sentId (be32Tag sentId) (some acceptedValue) "AC1 accounting after settlement"
  let closeAcct ← expectOk (← capture (AmqpLeanIn.Client.close client)) "AC1 close"
  checkSettledOne closeAcct epoch sentId (be32Tag sentId) (some acceptedValue) "AC1 close ledger"
  expectCloseFrames peer "AC1"

/-! ## AC2 — one read arm in flight -/

private def scenarioAC2 (e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let clock ← newClock
  let epoch := 1
  let opts := optionsFor clock epoch
  let client ← connectOk e (Runtime.loopback port.toUInt16) opts "AC2 connect"
  let o1 ← expectOk (← capture (AmqpLeanIn.Client.observations client)) "AC2 observations O1"
  require (o1.inFlightReads == 1 && o1.maxInFlightReads == 1 &&
      o1.readStarts == 1 && o1.readCompletions == 0)
    s!"AC2 O1 read-arm counters differ: {repr o1}"
  let sentId ← expectOk (← capture (AmqpLeanIn.Client.send client (dataMessage msgA))) "AC2 send"
  let outLine ← peerLine peer "OUTBOUND"
  let (outId, outTag, outFmt, outData, outOthers) ← optionSetup (parseOutboundLine "OUTBOUND" outLine) s!"AC2 malformed OUTBOUND line: {outLine}"
  require (outId == sentId) s!"AC2 outbound id differs from returned id"
  require (outTag == be32Tag sentId) s!"AC2 outbound tag differs"
  require (outFmt == 0 && outData == msgA && outOthers == 0)
    s!"AC2 outbound Transfer fields differ"
  let o2 ← expectOk (← capture (AmqpLeanIn.Client.observations client)) "AC2 observations O2"
  require (o2.inFlightReads == 1 && o2.maxInFlightReads == 1 &&
      o2.readStarts == 1 && o2.readCompletions == 0)
    s!"AC2 O2 read-arm counters changed by send: {repr o2}"
  pSendLine peer "RELEASE"
  let inLine ← peerLine peer "INBOUND"
  let (inId, inTag, inPayload) ← optionSetup (parseInboundLine inLine) s!"AC2 malformed INBOUND line: {inLine}"
  let received ← expectOk (← capture (AmqpLeanIn.Client.receive client)) "AC2 receive"
  match messageData? received.message with
  | some data => require (data == inPayload) s!"AC2 received payload differs"
  | none => failAssert "AC2 received message is not one Data section"
  require (received.deliveryId == inId && received.deliveryTag == inTag.data)
    s!"AC2 received delivery fields differ"
  let o3 ← expectOk (← capture (AmqpLeanIn.Client.observations client)) "AC2 observations O3"
  require (o3.readCompletions == 1 && o3.maxInFlightReads == 1 &&
      o3.readStarts >= 1 && o3.readStarts <= 2)
    s!"AC2 O3 read-arm counters differ: {repr o3}"
  let dispLine ← peerLine peer "DISPOSITION"
  let recvKvs := kvsAfter "DISPOSITION" dispLine
  require (kv? recvKvs "role" == some "receiver" &&
      kv? recvKvs "first" == some (toString inId) &&
      kv? recvKvs "last" == some (toString inId) &&
      kv? recvKvs "settled" == some "true" &&
      kv? recvKvs "state" == some (outcomeMarker "accepted"))
    s!"AC2 client auto-settle disposition differs: {dispLine}"
  let _ ← expectOk (← capture (AmqpLeanIn.Client.close client)) "AC2 close"
  expectCloseFrames peer "AC2"

/-! ## AC2b — drainReceiver does not start or replace the parked read -/

private def scenarioAC2b (e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let clock ← newClock
  let epoch := 3
  let opts := optionsFor clock epoch .deferred
  let client ← connectOk e (Runtime.loopback port.toUInt16) opts "AC2b connect"
  let initLine ← peerLine peer "INITIAL_FLOW"
  let initFlow ← optionSetup (parseFlowLine "INITIAL_FLOW" initLine) s!"AC2b malformed INITIAL_FLOW line: {initLine}"
  requireSetup (initFlow.handle.isSome)
    s!"AC2b peer initial receiver flow has no handle: {initLine}"
  let o1 ← expectOk (← capture (AmqpLeanIn.Client.observations client)) "AC2b observations O1"
  require (o1.inFlightReads == 1 && o1.maxInFlightReads == 1 &&
      o1.readStarts == 1 && o1.readCompletions == 0)
    s!"AC2b O1 read-arm counters differ: {repr o1}"
  let _ ← expectOk (← capture (AmqpLeanIn.Client.drainReceiver client)) "AC2b drainReceiver"
  let drainLine ← peerLine peer "DRAIN_FLOW"
  let drainFlow ← optionSetup (parseFlowLine "DRAIN_FLOW" drainLine) s!"AC2b malformed DRAIN_FLOW line: {drainLine}"
  require (drainFlow.drain == some true) s!"AC2b drain flag differs: {drainLine}"
  require (drainFlow.handle == initFlow.handle) s!"AC2b drain handle differs from initial flow: {drainLine}"
  require (drainFlow.deliveryCount == some 0 && drainFlow.linkCredit == some 8)
    s!"AC2b drain flow counts differ: {drainLine}"
  let o2 ← expectOk (← capture (AmqpLeanIn.Client.observations client)) "AC2b observations O2"
  require (o2.inFlightReads == 1 && o2.maxInFlightReads == 1 &&
      o2.readStarts == 1 && o2.readCompletions == 0)
    s!"AC2b O2 read-arm counters changed by drainReceiver: {repr o2}"
  pSendLine peer "RELEASE"
  let inLine ← peerLine peer "INBOUND"
  let (inId, inTag, inPayload) ← optionSetup (parseInboundLine inLine) s!"AC2b malformed INBOUND line: {inLine}"
  let delivery ← expectOk (← capture (AmqpLeanIn.Client.receiveDeferred client)) "AC2b receiveDeferred"
  require (delivery.deliveryId == inId) s!"AC2b deferred delivery id differs"
  require (delivery.deliveryTag == inTag.data) s!"AC2b deferred delivery tag differs"
  require (delivery.epoch == epoch) s!"AC2b deferred epoch differs"
  match messageData? (AmqpLeanIn.Client.Delivery.message delivery) with
  | some data => require (data == inPayload) s!"AC2b deferred payload differs"
  | none => failAssert "AC2b deferred message is not one Data section"
  let o3 ← expectOk (← capture (AmqpLeanIn.Client.observations client)) "AC2b observations O3"
  require (o3.readCompletions == 1 && o3.maxInFlightReads == 1)
    s!"AC2b O3 read-arm counters differ: {repr o3}"
  let _ ← expectOk (← capture (AmqpLeanIn.Client.close client)) "AC2b close"
  expectCloseFrames peer "AC2b"

/-! ## AC3 — concurrent senders serialized -/

private def resolveJoinUnit (e : Exec) (j : LeanIn.Task.Join Unit) : EA Unit :=
  ioA (do
    let _ ← LeanIn.Task.Join.resolveFirst? j (Runtime.sharedPush e) ()
    pure ())

private def scenarioAC3 (e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let clock ← newClock
  let epoch := 2
  let opts := optionsFor clock epoch
  let client ← connectOk e (Runtime.loopback port.toUInt16) opts "AC3 connect"
  let gateA ← ioA (LeanIn.Task.Join.new (α := Unit))
  let gateB ← ioA (LeanIn.Task.Join.new (α := Unit))
  let child (msg : CMessage) (gate : LeanIn.Task.Join Unit) : EA (Except ClientError Nat) := do
    let _ ← awaitJoinEA gate
    capture (AmqpLeanIn.Client.send client msg)
  let hA ← LeanIn.Task.MonadAsync.spawn (child (dataMessage msgA) gateA)
  let hB ← LeanIn.Task.MonadAsync.spawn (child (dataMessage msgB) gateB)
  resolveJoinUnit e gateA
  resolveJoinUnit e gateB
  let rA ← LeanIn.Task.MonadAwait.await hA
  let rB ← LeanIn.Task.MonadAwait.await hB
  let idA ← expectOk rA "AC3 send A"
  let idB ← expectOk rB "AC3 send B"
  require (idA != idB) s!"AC3 returned ids are not distinct: {idA} and {idB}"
  require ((idA == 0 && idB == 1) || (idA == 1 && idB == 0))
    s!"AC3 returned ids are not 0 and 1: {idA}, {idB}"
  let line0 ← peerLine peer "OUTBOUND 0"
  let line1 ← peerLine peer "OUTBOUND 1"
  let p0 ← optionSetup (parseOutboundLine "OUTBOUND" line0) s!"AC3 malformed first OUTBOUND: {line0}"
  let p1 ← optionSetup (parseOutboundLine "OUTBOUND" line1) s!"AC3 malformed second OUTBOUND: {line1}"
  let (id0, tag0, fmt0, data0, others0) := p0
  let (id1, tag1, fmt1, data1, others1) := p1
  require (id0 == 0 && id1 == 1) s!"AC3 peer transfer order is not 0 then 1: {id0}, {id1}"
  let expected0 := if id0 == idA then msgA else msgB
  let expected1 := if id1 == idA then msgA else msgB
  require (tag0 == be32Tag 0 && fmt0 == 0 && data0 == expected0 && others0 == 0)
    s!"AC3 first outbound transfer differs"
  require (tag1 == be32Tag 1 && fmt1 == 0 && data1 == expected1 && others1 == 0)
    s!"AC3 second outbound transfer differs"
  let acct ← expectOk (← capture (AmqpLeanIn.Client.accounting client)) "AC3 accounting"
  checkTwoOutstanding acct epoch "AC3 accounting"
  let closeAcct ← expectOk (← capture (AmqpLeanIn.Client.close client)) "AC3 close"
  checkTwoOutstanding closeAcct epoch "AC3 close ledger"
  expectCloseFrames peer "AC3"

/-! ## AC4 — end-of-turn and before-parking flushes -/

private def scenarioAC4 (e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let clock ← newClock
  let epoch := 1
  let opts := optionsFor clock epoch .autoSettle 16384
  let client ← connectOk e (Runtime.loopback port.toUInt16) opts "AC4 connect"
  let o1 ← expectOk (← capture (AmqpLeanIn.Client.observations client)) "AC4 observations O1"
  require (o1.preParkFlushes >= 1 && o1.turnFlushes >= 1)
    s!"AC4 O1 flush counters differ: {repr o1}"
  let sentId ← expectOk (← capture (AmqpLeanIn.Client.send client (dataMessage msgA))) "AC4 send"
  let eventHeader ← peerLine peer "EVENT header"
  require (eventHeader == "EVENT header hex=414d515000010000")
    s!"AC4 client protocol header differs: {eventHeader}"
  let eventOpen ← peerLine peer "EVENT open"
  require (eventOpen == "EVENT open container=amqp-leanin-client")
    s!"AC4 client open container differs: {eventOpen}"
  let eventBegin ← peerLine peer "EVENT begin"
  require (eventBegin == "EVENT begin channel=0") s!"AC4 begin channel differs: {eventBegin}"
  let eventAttach1 ← peerLine peer "EVENT attach"
  require (eventAttach1 == "EVENT attach name=send role=sender initial-delivery-count=0")
    s!"AC4 sender attach differs: {eventAttach1}"
  let eventAttach2 ← peerLine peer "EVENT attach"
  require (eventAttach2 == "EVENT attach name=receive role=receiver initial-delivery-count=absent")
    s!"AC4 receiver attach differs: {eventAttach2}"
  let eventFlow ← peerLine peer "EVENT receiver_flow"
  require (eventFlow.startsWith "EVENT receiver_flow ") s!"AC4 receiver flow event differs: {eventFlow}"
  let eventTransfer ← peerLine peer "EVENT transfer"
  let tf := match afterWord "transfer" eventTransfer with
    | some toks => toks.filterMap parseKV
    | none => []
  match kv? tf "id", kv? tf "tag", kv? tf "format", kv? tf "data", kv? tf "others" with
  | some idS, some tagS, some fmtS, some dataS, some othersS => do
      let data ← match hexDecode dataS with | some d => pure d | none => failSetup "AC4 bad transfer data hex"
      require (idS.toNat? == some sentId) s!"AC4 event transfer id differs: {eventTransfer}"
      match hexDecode tagS with
      | some tagBytes =>
          require (tagBytes == be32Tag sentId) s!"AC4 event transfer tag differs"
      | none => failSetup s!"AC4 bad transfer tag hex: {eventTransfer}"
      require (fmtS == "0" && data == msgA && othersS == "0")
        s!"AC4 event transfer fields differ: {eventTransfer}"
  | _, _, _, _, _ => failSetup s!"AC4 malformed transfer event: {eventTransfer}"
  let o2 ← expectOk (← capture (AmqpLeanIn.Client.observations client)) "AC4 observations O2"
  require (o2.turnFlushes == o1.turnFlushes + 1)
    s!"AC4 O2 turnFlushes {o2.turnFlushes} is not O1 {o1.turnFlushes} + 1"
  require (o2.preParkFlushes == o1.preParkFlushes)
    s!"AC4 O2 preParkFlushes changed: {o2.preParkFlushes} vs {o1.preParkFlushes}"
  pSendLine peer "RELEASE"
  let inboundEvent ← peerLine peer "EVENT inbound"
  require (inboundEvent == s!"EVENT inbound id=0 tag=00000000 data={toHex msgB}")
    s!"AC4 peer inbound event differs"
  let received ← expectOk (← capture (AmqpLeanIn.Client.receive client)) "AC4 receive"
  match messageData? received.message with
  | some data => require (data == msgB) s!"AC4 received payload differs"
  | none => failAssert "AC4 received message is not one Data section"
  let dispEvent ← peerLine peer "EVENT disposition"
  let df := match afterWord "disposition" dispEvent with
    | some toks => toks.filterMap parseKV
    | none => []
  require (kv? df "role" == some "receiver" &&
      kv? df "first" == some "0" && kv? df "last" == some "0" &&
      kv? df "settled" == some "true" &&
      kv? df "state" == some (outcomeMarker "accepted"))
    s!"AC4 disposition event differs: {dispEvent}"
  expectPeer peer "TRACE_COMPLETE"
  let o3 ← expectOk (← capture (AmqpLeanIn.Client.observations client)) "AC4 observations O3"
  require (o3.turnFlushes == o2.turnFlushes + 1)
    s!"AC4 O3 turnFlushes {o3.turnFlushes} is not O2 {o2.turnFlushes} + 1"
  let _ ← expectOk (← capture (AmqpLeanIn.Client.close client)) "AC4 close"

/-! ## AC5 — threshold flush and threshold-off control -/

private def scenarioAC5 : IO Unit :=
  withPeer #["amqp-threshold"] fun peer => do
    let port ← match parsePort (← peer.expectSomeLine "READY") with
      | some p => pure p
      | none => throw (IO.userError "SETUP: expected READY <port>")
    let addr := Runtime.loopback port.toUInt16
    let runEpisodeWith (label : String) (batch : Nat) : IO Unit := do
      let prog : Exec → EA Unit := fun e => do
        let clock ← newClock
        let opts := optionsFor clock 1 .autoSettle batch
        let client ← connectOk e addr opts s!"AC5 {label} connect"
        let o1 ← expectOk (← capture (AmqpLeanIn.Client.observations client)) s!"AC5 {label} O1"
        let sentId ← expectOk (← capture (AmqpLeanIn.Client.send client (dataMessage msgA))) s!"AC5 {label} send"
        let transferLine ← peerLine peer (label ++ " TRANSFER")
        let transferLine := match stripPrefix (label ++ " ") transferLine with
          | some rest => rest
          | none => transferLine
        let parsed ← optionSetup (parseEpochTransferLine transferLine) s!"AC5 {label} malformed TRANSFER line"
        let (id, tag, fmt, data, others) := parsed
        require (id == sentId) s!"AC5 {label} transfer id differs from returned id"
        require (tag == be32Tag sentId) s!"AC5 {label} transfer tag differs"
        require (fmt == 0 && data == msgA && others == 0)
          s!"AC5 {label} transfer fields differ"
        let framesLine ← peerLine peer (label ++ " FRAMES")
        let frames ← optionSetup (parseEpochFramesLine framesLine) s!"AC5 {label} malformed FRAMES line"
        require (frames == "header,open,begin,attach:send,attach:receive,receiver_flow,transfer")
          s!"AC5 {label} frame sequence differs: '{frames}'"
        let octetsLine ← peerLine peer (label ++ " APP_OCTETS")
        let peerOctets ← optionSetup (parseAppOctetsLine octetsLine) s!"AC5 {label} malformed APP_OCTETS line"
        let o2 ← expectOk (← capture (AmqpLeanIn.Client.observations client)) s!"AC5 {label} O2"
        require (o2.octetsWritten == peerOctets)
          s!"AC5 {label} octetsWritten {o2.octetsWritten} differs from peer {peerOctets}"
        if batch == 0 then do
          require (o1.thresholdFlushes >= 1)
            s!"AC5 {label} O1 thresholdFlushes {o1.thresholdFlushes} is not positive"
          require (o2.thresholdFlushes == o1.thresholdFlushes + 1)
            s!"AC5 {label} thresholdFlushes did not increase by one on send"
        else do
          require (o1.thresholdFlushes == 0 && o2.thresholdFlushes == 0)
            s!"AC5 {label} thresholdFlushes is nonzero under the large threshold"
          require (o2.turnFlushes == o1.turnFlushes + 1)
            s!"AC5 {label} turnFlushes did not increase on send"
        let _ ← expectOk (← capture (AmqpLeanIn.Client.close client)) s!"AC5 {label} close"
      let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
      match ← runProgramOn e (prog e) with
      | .ok () => pure ()
      | .error err => throw err
    runEpisodeWith "E1" 0
    runEpisodeWith "E2" 1048576

/-! ## AC6 — close with in-flight read and unsettled ledger -/

private def scenarioAC6 (e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let clock ← newClock
  let epoch := 9
  let opts := optionsFor clock epoch .deferred
  let client ← connectOk e (Runtime.loopback port.toUInt16) opts "AC6 connect"
  let inLine ← peerLine peer "INBOUND"
  let (inId, inTag, inPayload) ← optionSetup (parseInboundLine inLine) s!"AC6 malformed INBOUND line: {inLine}"
  let o1 ← expectOk (← capture (AmqpLeanIn.Client.observations client)) "AC6 observations O1"
  require (o1.inFlightReads == 1 && o1.readStarts == 1 && o1.readCompletions == 0)
    s!"AC6 O1 read-arm counters differ: {repr o1}"
  let delivery ← expectOk (← capture (AmqpLeanIn.Client.receiveDeferred client)) "AC6 receiveDeferred"
  require (delivery.deliveryId == inId && delivery.deliveryTag == inTag.data && delivery.epoch == epoch)
    s!"AC6 deferred delivery fields differ"
  let sentId ← expectOk (← capture (AmqpLeanIn.Client.send client (dataMessage msgA))) "AC6 send"
  require (sentId == 0) s!"AC6 send returned id {sentId}, expected 0"
  let outLine ← peerLine peer "OUTBOUND"
  let (outId, outTag, outFmt, outData, outOthers) ← optionSetup (parseOutboundLine "OUTBOUND" outLine) s!"AC6 malformed OUTBOUND line: {outLine}"
  require (outId == sentId && outTag == be32Tag sentId && outFmt == 0 &&
      outData == msgA && outOthers == 0) s!"AC6 outbound Transfer differs"
  let closeAcct ← expectOk (← capture (AmqpLeanIn.Client.close client)) "AC6 close"
  let closeLine ← peerLine peer "CLOSE_HOLD"
  let kvs := kvsAfter "CLOSE_HOLD" closeLine
  require (kv? kvs "events" == some "detach,detach,end,close")
    s!"AC6 close frame trace differs: {closeLine}"
  require (kv? kvs "dispositions" == some "0")
    s!"AC6 client wrote a disposition before close: {closeLine}"
  let octetsHold := match kv? kvs "octets" with
    | some s => s.toNat?
    | none => none
  require (octetsHold.isSome) s!"AC6 missing octet count in CLOSE_HOLD: {closeLine}"
  require (closeAcct.settled.isEmpty) s!"AC6 close ledger invented settlement: {repr closeAcct}"
  match closeAcct.outstanding with
  | [e0] =>
      require (entryMatches e0 epoch 0 (be32Tag 0) none)
        s!"AC6 outstanding sent entry differs: {repr e0}"
  | _ => failAssert s!"AC6 outstanding sent entries differ: {repr closeAcct.outstanding}"
  match closeAcct.receivedUnsettled with
  | [e0] =>
      require (entryMatches e0 epoch inId inTag none)
        s!"AC6 receivedUnsettled entry differs: {repr e0}"
  | _ => failAssert s!"AC6 receivedUnsettled entries differ: {repr closeAcct.receivedUnsettled}"
  let close2 ← expectOk (← capture (AmqpLeanIn.Client.close client)) "AC6 second close"
  require (entriesEq close2.settled closeAcct.settled &&
      entriesEq close2.outstanding closeAcct.outstanding &&
      entriesEq close2.receivedUnsettled closeAcct.receivedUnsettled)
    s!"AC6 second close returned a different ledger: {repr close2}"
  expectClosed (← capture (AmqpLeanIn.Client.accounting client)) "AC6 accounting after close"
  expectClosed (← capture (AmqpLeanIn.Client.send client (dataMessage msgA))) "AC6 send after close"
  pSendLine peer "RELEASE"
  let finalLine ← peerLine peer "CLOSE_FINAL"
  let fkvs := kvsAfter "CLOSE_FINAL" finalLine
  require (kv? fkvs "events" == some "detach,detach,end,close")
    s!"AC6 CLOSE_FINAL events differ: {finalLine}"
  let octetsFinal := match kv? fkvs "octets" with
    | some s => s.toNat?
    | none => none
  require (octetsFinal == octetsHold) s!"AC6 client wrote new octets after close: {finalLine}"
  require (kv? fkvs "dispositions" == some "0")
    s!"AC6 CLOSE_FINAL observed a disposition: {finalLine}"
  let endLine ← peerLine peer "TEARDOWN"
  require (endLine.startsWith "TEARDOWN eof") s!"AC6 peer did not observe connection end: {endLine}"

/-! ## AC6c — affirmative disposition detector control -/

private def scenarioAC6c (e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let clock ← newClock
  let epoch := 9
  let opts := optionsFor clock epoch .deferred
  let client ← connectOk e (Runtime.loopback port.toUInt16) opts "AC6c connect"
  let inLine ← peerLine peer "INBOUND"
  let (inId, inTag, inPayload) ← optionSetup (parseInboundLine inLine) s!"AC6c malformed INBOUND line: {inLine}"
  let delivery ← expectOk (← capture (AmqpLeanIn.Client.receiveDeferred client)) "AC6c receiveDeferred"
  match messageData? (AmqpLeanIn.Client.Delivery.message delivery) with
  | some data => require (data == inPayload) s!"AC6c deferred payload differs"
  | none => failAssert "AC6c deferred message is not one Data section"
  let _ ← expectOk (← capture (AmqpLeanIn.Client.accept client delivery)) "AC6c accept"
  let dispLine ← peerLine peer "DISPOSITION"
  let kvs := kvsAfter "DISPOSITION" dispLine
  require (kv? kvs "role" == some "receiver") s!"AC6c disposition role differs: {dispLine}"
  require (kv? kvs "first" == some (toString inId) && kv? kvs "last" == some (toString inId))
    s!"AC6c disposition range differs: {dispLine}"
  require (kv? kvs "settled" == some "true") s!"AC6c disposition settled differs: {dispLine}"
  require (kv? kvs "state" == some (outcomeMarker "accepted"))
    s!"AC6c disposition state differs: {dispLine}"
  let closeAcct ← expectOk (← capture (AmqpLeanIn.Client.close client)) "AC6c close"
  require (closeAcct.settled.isEmpty && closeAcct.outstanding.isEmpty &&
      closeAcct.receivedUnsettled.isEmpty)
    s!"AC6c close ledger is not empty: {repr closeAcct}"
  let closeLine ← peerLine peer "CLOSE_HOLD"
  let ckvs := kvsAfter "CLOSE_HOLD" closeLine
  require (kv? ckvs "events" == some "detach,detach,end,close")
    s!"AC6c close frame trace differs: {closeLine}"
  require (kv? ckvs "dispositions" == some "1")
    s!"AC6c peer did not parse exactly one disposition: {closeLine}"

/-! ## AC7 — deferred lifecycle, decisions, repeat no-op, drain/close -/

private def scenarioAC7 (e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let clock ← newClock
  let epoch := 7
  let opts := optionsFor clock epoch .deferred
  let client ← connectOk e (Runtime.loopback port.toUInt16) opts "AC7 connect"
  let peerDeliveries : List (Nat × ByteArray × ByteArray) ← do
    let mut acc : List (Nat × ByteArray × ByteArray) := []
    for _ in [0:4] do
      let line ← peerLine peer "INBOUND"
      match parseInboundLine line with
      | some parsed => acc := acc ++ [parsed]
      | none => failSetup s!"AC7 malformed INBOUND line: {line}"
    pure acc
  let deliveries : List CDelivery ← do
    let mut acc : List CDelivery := []
    for _ in [0:4] do
      let d ← expectOk (← capture (AmqpLeanIn.Client.receiveDeferred client)) "AC7 receiveDeferred"
      acc := acc ++ [d]
    pure acc
  let peerById (id : Nat) : Option (Nat × ByteArray × ByteArray) :=
    peerDeliveries.find? (fun t => t.1 == id)
  for d in deliveries do
    let did := AmqpLeanIn.Client.Delivery.deliveryId d
    let dtag := AmqpLeanIn.Client.Delivery.deliveryTag d
    let depoch := AmqpLeanIn.Client.Delivery.epoch d
    match peerById did with
    | some (pid, ptag, ppayload) =>
        require (pid == did) s!"AC7 delivery id mismatch"
        require (dtag == ptag.data) s!"AC7 delivery tag differs for id {did}"
        require (depoch == epoch) s!"AC7 delivery epoch differs for id {did}"
        match messageData? (AmqpLeanIn.Client.Delivery.message d) with
        | some data => require (data == ppayload) s!"AC7 delivery payload differs for id {did}"
        | none => failAssert s!"AC7 delivery {did} is not one Data section"
    | none => failAssert s!"AC7 delivery id {did} not reported by peer"
  let acct0 ← expectOk (← capture (AmqpLeanIn.Client.accounting client)) "AC7 accounting A0"
  require (acct0.settled.isEmpty && acct0.outstanding.isEmpty)
    s!"AC7 A0 has settled/outstanding entries"
  require (acct0.receivedUnsettled.length == 4)
    s!"AC7 A0 receivedUnsettled length differs: {repr acct0.receivedUnsettled}"
  for i in [0:4] do
    let entry := acct0.receivedUnsettled.getD i
      { epoch := 0, deliveryId := 0, deliveryTag := #[], outcome := none }
    let expectedTag := match hexDecode (s!"0000000{i}") with
      | some t => t
      | none => ByteArray.empty
    require (entryMatches entry epoch i expectedTag none)
      s!"AC7 A0 entry {i} differs: {repr entry}"
  let (d0, d1, d2) ← match deliveries with
    | [d0, d1, d2, _] => pure (d0, d1, d2)
    | _ => failAssert "AC7 expected four deferred deliveries"
  let _ ← expectOk (← capture (AmqpLeanIn.Client.accept client d0)) "AC7 accept D0"
  let line0 ← peerLine peer "DISPOSITION"
  let k0 := kvsAfter "DISPOSITION" line0
  require (kv? k0 "role" == some "receiver" && kv? k0 "first" == some "0" &&
      kv? k0 "last" == some "0" && kv? k0 "settled" == some "true")
    s!"AC7 accept disposition differs: {line0}"
  match kv? k0 "state" |>.bind stateValueOfMarker with
  | some v => require (v == outcomeValue "accepted") s!"AC7 accept marker differs"
  | none => failAssert s!"AC7 accept state marker missing: {line0}"
  let _ ← expectOk (← capture (AmqpLeanIn.Client.release client d1)) "AC7 release D1"
  let line1 ← peerLine peer "DISPOSITION"
  let k1 := kvsAfter "DISPOSITION" line1
  require (kv? k1 "role" == some "receiver" && kv? k1 "first" == some "1" &&
      kv? k1 "last" == some "1" && kv? k1 "settled" == some "true")
    s!"AC7 release disposition differs: {line1}"
  match kv? k1 "state" |>.bind stateValueOfMarker with
  | some v => require (v == outcomeValue "released") s!"AC7 release marker differs"
  | none => failAssert s!"AC7 release state marker missing: {line1}"
  let _ ← expectOk (← capture (AmqpLeanIn.Client.reject client d2)) "AC7 reject D2"
  let line2 ← peerLine peer "DISPOSITION"
  let k2 := kvsAfter "DISPOSITION" line2
  require (kv? k2 "role" == some "receiver" && kv? k2 "first" == some "2" &&
      kv? k2 "last" == some "2" && kv? k2 "settled" == some "true")
    s!"AC7 reject disposition differs: {line2}"
  match kv? k2 "state" |>.bind stateValueOfMarker with
  | some v => require (v == outcomeValue "rejected") s!"AC7 reject marker differs"
  | none => failAssert s!"AC7 reject state marker missing: {line2}"
  let octetsBefore := match kv? k2 "octets" with
    | some s => s.toNat?
    | none => none
  let _ ← expectOk (← capture (AmqpLeanIn.Client.accept client d0)) "AC7 repeated accept D0"
  pSendLine peer "CHECK"
  let checkLine ← peerLine peer "CHECK"
  let check := kvsAfter "CHECK" checkLine
  require (kv? check "dispositions" == some "3")
    s!"AC7 repeated accept produced an extra disposition: {checkLine}"
  let octetsAfter := match kv? check "octets" with
    | some s => s.toNat?
    | none => none
  require (octetsAfter == octetsBefore)
    s!"AC7 repeated accept wrote octets: before {octetsBefore}, after {octetsAfter}"
  let acct1 ← expectOk (← capture (AmqpLeanIn.Client.accounting client)) "AC7 accounting A1"
  require (acct1.settled.isEmpty && acct1.outstanding.isEmpty)
    s!"AC7 A1 has settled/outstanding entries"
  match acct1.receivedUnsettled with
  | [entry] =>
      let expectedTag := match hexDecode "00000003" with
        | some t => t
        | none => ByteArray.empty
      require (entryMatches entry epoch 3 expectedTag none)
        s!"AC7 A1 unsettled entry differs: {repr entry}"
  | _ => failAssert s!"AC7 A1 receivedUnsettled differs: {repr acct1.receivedUnsettled}"
  let drainAcct ← expectOk (← capture (AmqpLeanIn.Client.drain client)) "AC7 drain"
  require (drainAcct.settled.isEmpty && drainAcct.outstanding.isEmpty)
    s!"AC7 drain has settled/outstanding entries: {repr drainAcct}"
  match drainAcct.receivedUnsettled with
  | [entry] =>
      let expectedTag := match hexDecode "00000003" with
        | some t => t
        | none => ByteArray.empty
      require (entryMatches entry epoch 3 expectedTag none)
        s!"AC7 drain unsettled entry differs: {repr entry}"
  | _ => failAssert s!"AC7 drain receivedUnsettled differs"
  expectClosed (← capture (AmqpLeanIn.Client.send client (dataMessage msgA))) "AC7 send after drain"
  let closeAcct ← expectOk (← capture (AmqpLeanIn.Client.close client)) "AC7 close"
  require (closeAcct.settled.isEmpty && closeAcct.outstanding.isEmpty)
    s!"AC7 close has settled/outstanding entries"
  match closeAcct.receivedUnsettled with
  | [entry] =>
      let expectedTag := match hexDecode "00000003" with
        | some t => t
        | none => ByteArray.empty
      require (entryMatches entry epoch 3 expectedTag none)
        s!"AC7 close unsettled entry differs: {repr entry}"
  | _ => failAssert s!"AC7 close receivedUnsettled differs"
  let closeLine ← peerLine peer "CLOSE_HOLD"
  let ck := kvsAfter "CLOSE_HOLD" closeLine
  require (kv? ck "events" == some "detach,detach,end,close")
    s!"AC7 close frame trace differs: {closeLine}"
  require (kv? ck "dispositions" == some "3")
    s!"AC7 D3 was answered with a disposition: {closeLine}"
  require (kv? ck "transfers" == some "0")
    s!"AC7 refused send wrote a Transfer: {closeLine}"

/-! ## AC8 — epoch identity and cross-episode refusal -/

private def scenarioAC8 (e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let clock ← newClock
  let e1 := 11
  let e2 := 22
  let addr := Runtime.loopback port.toUInt16
  let client1 ← connectOk e addr (optionsFor clock e1 .deferred) "AC8 connect C1"
  let in1 ← peerLine peer "C1 INBOUND"
  let (d1Id, d1Tag, d1Payload) ← optionSetup (parseInboundLine in1) s!"AC8 malformed C1 INBOUND: {in1}"
  let line1 ← peerLine peer "C1 READY"
  let client2 ← connectOk e addr (optionsFor clock e2 .deferred) "AC8 connect C2"
  let in2 ← peerLine peer "C2 INBOUND"
  let (d2Id, d2Tag, d2Payload) ← optionSetup (parseInboundLine in2) s!"AC8 malformed C2 INBOUND: {in2}"
  let line2 ← peerLine peer "C2 READY"
  let _ := (line1, line2)
  let d1 ← expectOk (← capture (AmqpLeanIn.Client.receiveDeferred client1)) "AC8 receiveDeferred C1"
  let d2 ← expectOk (← capture (AmqpLeanIn.Client.receiveDeferred client2)) "AC8 receiveDeferred C2"
  require (AmqpLeanIn.Client.Delivery.deliveryId d1 == d1Id &&
      AmqpLeanIn.Client.Delivery.deliveryTag d1 == d1Tag.data &&
      AmqpLeanIn.Client.Delivery.epoch d1 == e1)
    s!"AC8 C1 delivery accessors differ"
  require (AmqpLeanIn.Client.Delivery.deliveryId d2 == d2Id &&
      AmqpLeanIn.Client.Delivery.deliveryTag d2 == d2Tag.data &&
      AmqpLeanIn.Client.Delivery.epoch d2 == e2)
    s!"AC8 C2 delivery accessors differ"
  match messageData? (AmqpLeanIn.Client.Delivery.message d1) with
  | some data => require (data == d1Payload) s!"AC8 C1 payload differs"
  | none => failAssert "AC8 C1 message is not one Data section"
  match messageData? (AmqpLeanIn.Client.Delivery.message d2) with
  | some data => require (data == d2Payload) s!"AC8 C2 payload differs"
  | none => failAssert "AC8 C2 message is not one Data section"
  let acct1 ← expectOk (← capture (AmqpLeanIn.Client.accounting client1)) "AC8 accounting C1"
  let acct2 ← expectOk (← capture (AmqpLeanIn.Client.accounting client2)) "AC8 accounting C2"
  require (acct1.settled.isEmpty && acct1.outstanding.isEmpty &&
      acct2.settled.isEmpty && acct2.outstanding.isEmpty)
    s!"AC8 accounting has settled/outstanding entries: {repr acct1} / {repr acct2}"
  match acct1.receivedUnsettled, acct2.receivedUnsettled with
  | [entry1], [entry2] =>
      require (entryMatches entry1 e1 d1Id d1Tag none)
        s!"AC8 C1 receivedUnsettled entry differs: {repr entry1}"
      require (entryMatches entry2 e2 d2Id d2Tag none)
        s!"AC8 C2 receivedUnsettled entry differs: {repr entry2}"
  | _, _ =>
      failAssert s!"AC8 unsettled accounting entries differ: {repr acct1.receivedUnsettled} / {repr acct2.receivedUnsettled}"
  pSendLine peer "CHECK C1"
  let chk1a ← peerLine peer "C1 CHECK"
  pSendLine peer "CHECK C2"
  let chk2a ← peerLine peer "C2 CHECK"
  let k1a := kvsAfter "CHECK" chk1a
  let k2a := kvsAfter "CHECK" chk2a
  let o1a := (kv? k1a "octets").bind String.toNat?
  let o2a := (kv? k2a "octets").bind String.toNat?
  require (kv? k1a "dispositions" == some "0" && kv? k2a "dispositions" == some "0")
    s!"AC8 baseline dispositions nonzero"
  let rCross1 ← capture (AmqpLeanIn.Client.accept client2 d1)
  expectProtocol rCross1 illegalStateCond "illegalState" "AC8 client2.accept(D1)"
  let rCross2 ← capture (AmqpLeanIn.Client.accept client1 d2)
  expectProtocol rCross2 illegalStateCond "illegalState" "AC8 client1.accept(D2)"
  pSendLine peer "CHECK C1"
  let chk1b ← peerLine peer "C1 CHECK"
  pSendLine peer "CHECK C2"
  let chk2b ← peerLine peer "C2 CHECK"
  let k1b := kvsAfter "CHECK" chk1b
  let k2b := kvsAfter "CHECK" chk2b
  require ((kv? k1b "octets").bind String.toNat? == o1a &&
      (kv? k2b "octets").bind String.toNat? == o2a)
    s!"AC8 cross-episode refusal wrote octets: {chk1b} / {chk2b}"
  require (kv? k1b "dispositions" == some "0" && kv? k2b "dispositions" == some "0")
    s!"AC8 cross-episode refusal wrote a disposition"
  let _ ← expectOk (← capture (AmqpLeanIn.Client.accept client1 d1)) "AC8 own accept C1"
  let _ ← expectOk (← capture (AmqpLeanIn.Client.accept client2 d2)) "AC8 own accept C2"
  pSendLine peer "READ C1"
  let disp1 ← peerLine peer "C1 DISPOSITION"
  pSendLine peer "READ C2"
  let disp2 ← peerLine peer "C2 DISPOSITION"
  let kd1 := kvsAfter "DISPOSITION" disp1
  let kd2 := kvsAfter "DISPOSITION" disp2
  require (kv? kd1 "role" == some "receiver" &&
      kv? kd1 "first" == some (toString d1Id) &&
      kv? kd1 "last" == some (toString d1Id) &&
      kv? kd1 "settled" == some "true" &&
      kv? kd1 "state" == some (outcomeMarker "accepted"))
    s!"AC8 C1 disposition differs: {disp1}"
  require (kv? kd2 "role" == some "receiver" &&
      kv? kd2 "first" == some (toString d2Id) &&
      kv? kd2 "last" == some (toString d2Id) &&
      kv? kd2 "settled" == some "true" &&
      kv? kd2 "state" == some (outcomeMarker "accepted"))
    s!"AC8 C2 disposition differs: {disp2}"
  pSendLine peer "CHECK C1"
  let chk1c ← peerLine peer "C1 CHECK"
  pSendLine peer "CHECK C2"
  let chk2c ← peerLine peer "C2 CHECK"
  let k1c := kvsAfter "CHECK" chk1c
  let k2c := kvsAfter "CHECK" chk2c
  require (kv? k1c "dispositions" == some "1" && kv? k2c "dispositions" == some "1")
    s!"AC8 peer disposition count after own accept differs: {chk1c} / {chk2c}"
  let acct1b ← expectOk (← capture (AmqpLeanIn.Client.accounting client1)) "AC8 accounting C1 after accept"
  let acct2b ← expectOk (← capture (AmqpLeanIn.Client.accounting client2)) "AC8 accounting C2 after accept"
  require (acct1b.receivedUnsettled.isEmpty && acct2b.receivedUnsettled.isEmpty)
    s!"AC8 receivedUnsettled entries remain after own accept"
  let close1 ← expectOk (← capture (AmqpLeanIn.Client.close client1)) "AC8 close C1"
  let close2 ← expectOk (← capture (AmqpLeanIn.Client.close client2)) "AC8 close C2"
  require (close1.settled.isEmpty && close1.outstanding.isEmpty &&
      close1.receivedUnsettled.isEmpty && close2.settled.isEmpty &&
      close2.outstanding.isEmpty && close2.receivedUnsettled.isEmpty)
    s!"AC8 close ledgers are not empty"
  pSendLine peer "FINISH"
  let rec drainFinish (fuel : Nat) : EA String := do
    match fuel with
    | 0 => failSetup "AC8 peer did not report FINISH summary"
    | fuel + 1 =>
        let line ← peerLine peer "FINISH"
        if line.startsWith "C1 DISPOSITION" || line.startsWith "C2 DISPOSITION" then
          failAssert s!"AC8 extra disposition frame before connection end: {line}"
        else if line.startsWith "FINISH done" then
          pure line
        else
          drainFinish fuel
  let finishLine ← drainFinish 64
  let fk := kvsAfter "done" finishLine
  require (kv? fk "C1_dispositions" == some "1" && kv? fk "C2_dispositions" == some "1")
    s!"AC8 peer disposition count at connection end differs: {finishLine}"

/-! ## AC9 — SASL inline before AMQP open -/

private def scenarioAC9 (e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let clock ← newClock
  let epoch := 4
  let opts := { optionsFor clock epoch with sasl := some saslHandler }
  let client ← connectOk e (Runtime.loopback port.toUInt16) opts "AC9 connect"
  expectPeer peer "CONNECTION accepted"
  expectPeer peer "HANDSHAKE ok"
  let initLine ← peerLine peer "SASL_INIT"
  match afterWord "SASL_INIT" initLine with
  | some [mech, respHex] => do
      require (mech == "PLAIN") s!"AC9 SASL mechanism differs: {initLine}"
      match hexDecode respHex with
      | some bytes => require (bytes == saslResponseBytes) s!"AC9 initial response differs"
      | none => failSetup s!"AC9 malformed initial response hex: {initLine}"
  | _ => failSetup s!"AC9 malformed SASL_INIT line: {initLine}"
  let traceLine ← peerLine peer "TRACE"
  require (traceLine == "TRACE sasl-header,sasl-mechanisms,sasl-init,sasl-outcome,amqp-header,amqp-open")
    s!"AC9 SASL/AMQP ordering trace differs: {traceLine}"
  let sentId ← expectOk (← capture (AmqpLeanIn.Client.send client (dataMessage msgA))) "AC9 send"
  let outLine ← peerLine peer "OUTBOUND"
  let (outId, outTag, outFmt, outData, outOthers) ← optionSetup (parseOutboundLine "OUTBOUND" outLine) s!"AC9 malformed OUTBOUND line: {outLine}"
  require (outId == sentId && outTag == be32Tag sentId && outFmt == 0 &&
      outData == msgA && outOthers == 0) s!"AC9 outbound Transfer differs"
  let _ ← peerLine peer "DISPOSITION_SENT"
  let inLine ← peerLine peer "INBOUND"
  let (inId, inTag, inPayload) ← optionSetup (parseInboundLine inLine) s!"AC9 malformed INBOUND line: {inLine}"
  let received ← expectOk (← capture (AmqpLeanIn.Client.receive client)) "AC9 receive"
  match messageData? received.message with
  | some data => require (data == inPayload) s!"AC9 received payload differs"
  | none => failAssert "AC9 received message is not one Data section"
  require (received.deliveryId == inId && received.deliveryTag == inTag.data &&
      received.epoch == epoch) s!"AC9 received fields differ"
  let dispLine ← peerLine peer "DISPOSITION"
  let dk := kvsAfter "DISPOSITION" dispLine
  require (kv? dk "role" == some "receiver" && kv? dk "first" == some (toString inId) &&
      kv? dk "last" == some (toString inId) && kv? dk "settled" == some "true" &&
      kv? dk "state" == some (outcomeMarker "accepted"))
    s!"AC9 client disposition differs: {dispLine}"
  let _ ← expectOk (← capture (AmqpLeanIn.Client.close client)) "AC9 close"
  expectCloseFrames peer "AC9"

/-! ## AC10 — failing SASL handler aborts before AMQP -/

private def scenarioAC10 (peer : Peer) : IO Unit := do
  let port ← match parsePort (← peer.expectSomeLine "READY") with
    | some p => pure p
    | none => throw (IO.userError "SETUP: expected READY <port>")
  let clock ← newClockIO
  let opts := { optionsFor clock 1 with sasl := some saslHandler }
  let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
  let prog : EA Unit := do
    let res ← capture (AmqpLeanIn.Client.connect e (Runtime.loopback port.toUInt16) "localhost" opts)
    match res with
    | .error (.authentication mech outcome) =>
        require (mech == "PLAIN" && outcome == "invalid-credentials")
          s!"AC10 authentication error differs: {mech}/{outcome}"
    | .error other => failAssert s!"AC10 expected authentication error, got {repr other}"
    | .ok _ => failAssert "AC10 expected authentication error, got a client"
  match ← runProgramOn e prog with
  | .ok () => pure ()
  | .error err => throw err
  let line1 ← peerLineIO peer "CONNECTION accepted"
  if line1 != "CONNECTION accepted" then
    throw (IO.userError s!"SETUP: AC10 connection report differs: {line1}")
  let line2 ← peerLineIO peer "HANDSHAKE ok"
  if line2 != "HANDSHAKE ok" then
    throw (IO.userError s!"SETUP: AC10 handshake report differs: {line2}")
  let initLine ← peerLineIO peer "SASL_INIT"
  if !initLine.startsWith "SASL_INIT PLAIN " then
    throw (IO.userError s!"ASSERT: AC10 SASL initiation differs: {initLine}")
  let traceLine ← peerLineIO peer "TRACE"
  if traceLine != "TRACE sasl-header,sasl-mechanisms,sasl-init,sasl-outcome" then
    throw (IO.userError s!"ASSERT: AC10 SASL trace differs: {traceLine}")
  let afterLine ← peerLineIO peer "AMQP_AFTER"
  let kvs := kvsAfter "AMQP_AFTER" afterLine
  if kv? kvs "amqp_header" != some "0" || kv? kvs "amqp_open" != some "0" then
    throw (IO.userError s!"ASSERT: AC10 AMQP bytes followed the failed SASL exchange: {afterLine}")
  if kv? kvs "octets" != some "0" then
    throw (IO.userError s!"ASSERT: AC10 extra octets after SASL outcome: {afterLine}")
  let endLine ← peerLineIO peer "TEARDOWN"
  if !(endLine.startsWith "TEARDOWN eof" || endLine.startsWith "TEARDOWN closed") then
    throw (IO.userError s!"ASSERT: AC10 peer did not observe connection end: {endLine}")

/-! ## AC11 — no-handler AMQP-first detector control -/

private def scenarioAC11 (e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let clock ← newClock
  let epoch := 4
  let opts := optionsFor clock epoch
  let client ← connectOk e (Runtime.loopback port.toUInt16) opts "AC11 connect"
  let firstLine ← peerLine peer "FIRST_BYTES"
  require (firstLine == "FIRST_BYTES 414d515000010000")
    s!"AC11 first application bytes differ: {firstLine}"
  let traceLine ← peerLine peer "TRACE"
  require (traceLine == "TRACE amqp-header,amqp-open")
    s!"AC11 AMQP/SASL trace differs: {traceLine}"
  let sentId ← expectOk (← capture (AmqpLeanIn.Client.send client (dataMessage msgA))) "AC11 send"
  let outLine ← peerLine peer "OUTBOUND"
  let (outId, outTag, outFmt, outData, outOthers) ← optionSetup (parseOutboundLine "OUTBOUND" outLine) s!"AC11 malformed OUTBOUND line: {outLine}"
  require (outId == sentId && outTag == be32Tag sentId && outFmt == 0 &&
      outData == msgA && outOthers == 0) s!"AC11 outbound Transfer differs"
  let _ ← peerLine peer "DISPOSITION_SENT"
  let inLine ← peerLine peer "INBOUND"
  let (inId, inTag, inPayload) ← optionSetup (parseInboundLine inLine) s!"AC11 malformed INBOUND line: {inLine}"
  let received ← expectOk (← capture (AmqpLeanIn.Client.receive client)) "AC11 receive"
  match messageData? received.message with
  | some data => require (data == inPayload) s!"AC11 received payload differs"
  | none => failAssert "AC11 received message is not one Data section"
  require (received.deliveryId == inId && received.deliveryTag == inTag.data &&
      received.epoch == epoch) s!"AC11 received fields differ"
  let dispLine ← peerLine peer "DISPOSITION"
  let dk := kvsAfter "DISPOSITION" dispLine
  require (kv? dk "role" == some "receiver" && kv? dk "first" == some (toString inId) &&
      kv? dk "last" == some (toString inId) && kv? dk "settled" == some "true" &&
      kv? dk "state" == some (outcomeMarker "accepted"))
    s!"AC11 client disposition differs: {dispLine}"
  let _ ← expectOk (← capture (AmqpLeanIn.Client.close client)) "AC11 close"
  expectCloseFrames peer "AC11"

/-! ## AC12 — malformed peer Flow matrix and valid control -/

private def flowMatrixExpected (index : Nat) : String :=
  match index with
  | 1 => "CASE 1 missing-next-incoming-id FLOW_SENT null 64 0 64 20 0 8"
  | 2 => "CASE 2 missing-next-outgoing-id FLOW_SENT 0 64 null 64 20 0 8"
  | 3 => "CASE 3 missing-incoming-window FLOW_SENT 0 null 0 64 20 0 8"
  | 4 => "CASE 4 missing-outgoing-window FLOW_SENT 0 64 0 null 20 0 8"
  | 5 => "CASE 5 string-next-outgoing-id FLOW_SENT 0 64 str:64 64 20 0 8"
  | 6 => "CASE 6 string-handle FLOW_SENT 0 64 0 64 str:20 0 8"
  | 7 => "CASE 7 unknown-handle FLOW_SENT 0 64 0 64 99 0 8"
  | 8 => "CASE 8 handle-unset-with-link-fields FLOW_SENT 0 64 0 64 null 0 8"
  | 9 => "CASE 9 missing-delivery-count FLOW_SENT 0 64 0 64 20 null 8"
  | 10 => "CASE 10 string-link-credit FLOW_SENT 0 64 0 64 20 0 str:8"
  | 11 => "CASE 11 valid FLOW_SENT 0 64 0 64 20 0 8"
  | _ => ""

private def scenarioAC12 : IO Unit :=
  withPeer #["amqp-flow-matrix"] fun peer => do
    let port ← match parsePort (← peer.expectSomeLine "READY") with
      | some p => pure p
      | none => throw (IO.userError "SETUP: expected READY <port>")
    let addr := Runtime.loopback port.toUInt16
    let clock ← newClockIO
    let opts := optionsFor clock 1
    let variants : List (Nat × String × String × String × Bool) :=
      [ (1, "missing-next-incoming-id", invalidFieldCond, "malformed", false)
      , (2, "missing-next-outgoing-id", invalidFieldCond, "malformed", false)
      , (3, "missing-incoming-window", invalidFieldCond, "malformed", false)
      , (4, "missing-outgoing-window", invalidFieldCond, "malformed", false)
      , (5, "string-next-outgoing-id", invalidFieldCond, "malformed", false)
      , (6, "string-handle", invalidFieldCond, "malformed", false)
      , (7, "unknown-handle", unattachedHandleCond, "illegalState", false)
      , (8, "handle-unset-with-link-fields", invalidFieldCond, "malformed", false)
      , (9, "missing-delivery-count", invalidFieldCond, "malformed", false)
      , (10, "string-link-credit", invalidFieldCond, "malformed", false)
      , (11, "valid", "", "", true) ]
    let mut failures : List String := []
    for (index, name, cond, reason, isControl) in variants do
      let expected := flowMatrixExpected index
      let prog : Exec → EA Unit := fun e => do
        let res ← capture (AmqpLeanIn.Client.connect e addr "localhost" opts)
        if isControl then do
          let client ← expectOk res s!"AC12 control connect"
          let _ ← expectOk (← capture (AmqpLeanIn.Client.close client)) "AC12 control close"
        else
          expectProtocol res cond reason s!"AC12 CASE {index} {name}"
      let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
      let outcome ← runProgramOn e (prog e)
      match ← peer.expectSomeLine "CASE" with
      | report =>
          if report != expected then
            failures := failures ++ [s!"SETUP CASE {index} {name}: expected '{expected}', got '{report}'"]
          else
            match outcome with
            | .ok () => pure ()
            | .error err =>
                let msg := toString err
                if msg.startsWith "ASSERT:" then
                  failures := failures ++ [s!"ASSERT CASE {index} {name}: {msg}"]
                else if msg.startsWith "SETUP:" then
                  failures := failures ++ [msg]
                else
                  failures := failures ++ [s!"SETUP CASE {index} {name}: {msg}"]
    if !failures.isEmpty then
      if failures.any (fun s => s.startsWith "SETUP") then
        throw (IO.userError ("SETUP: " ++ String.intercalate " | " failures))
      else
        throw (IO.userError ("ASSERT: " ++ String.intercalate " | " failures))

/-! ## AC13 — malformed peer Begin and valid Begin control -/

private def scenarioAC13 : IO Unit :=
  withPeer #["amqp-begin-matrix"] fun peer => do
    let port ← match parsePort (← peer.expectSomeLine "READY") with
      | some p => pure p
      | none => throw (IO.userError "SETUP: expected READY <port>")
    let addr := Runtime.loopback port.toUInt16
    let clock ← newClockIO
    let opts := optionsFor clock 1
    -- Exchange 1: Begin with next-outgoing-id unset.
    let prog1 : Exec → EA Unit := fun e => do
      let res ← capture (AmqpLeanIn.Client.connect e addr "localhost" opts)
      let _ ← expectPeer peer "EXCHANGE 1 BEGIN_SENT next-outgoing-id=null incoming-window=64 outgoing-window=64"
      expectProtocol res invalidFieldCond "malformed" "AC13 exchange 1"
    let e1 ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
    match ← runProgramOn e1 (prog1 e1) with
    | .ok () => pure ()
    | .error err => throw err
    -- Exchange 2: valid Begin next-outgoing-id=7 and receiver Flow binding.
    let prog2 : Exec → EA Unit := fun e => do
      let client ← connectOk e addr opts "AC13 exchange 2 connect"
      let beginLine ← peerLine peer "EXCHANGE 2 BEGIN_SENT"
      let beginKvs := kvsAfter "BEGIN_SENT" beginLine
      let nextOutgoing := (kv? beginKvs "next-outgoing-id").bind String.toNat?
      requireSetup (nextOutgoing.isSome) s!"AC13 missing peer Begin next-outgoing-id: {beginLine}"
      let flowLine ← peerLine peer "EXCHANGE 2 RECEIVER_FLOW"
      let flow ← optionSetup (parseFlowLine "RECEIVER_FLOW" flowLine) s!"AC13 malformed RECEIVER_FLOW: {flowLine}"
      require (flow.nextIncoming == nextOutgoing)
        s!"AC13 receiver Flow next-incoming-id {flow.nextIncoming} differs from peer Begin next-outgoing-id {nextOutgoing}"
      let _ ← expectOk (← capture (AmqpLeanIn.Client.close client)) "AC13 exchange 2 close"
    let e2 ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
    match ← runProgramOn e2 (prog2 e2) with
    | .ok () => pure ()
    | .error err => throw err

/-! ## AC14 — malformed peer disposition matrix and valid control -/

private def scenarioAC14 : IO Unit :=
  withPeer #["amqp-disposition-matrix"] fun peer => do
    let port ← match parsePort (← peer.expectSomeLine "READY") with
      | some p => pure p
      | none => throw (IO.userError "SETUP: expected READY <port>")
    let addr := Runtime.loopback port.toUInt16
    let clock ← newClockIO
    let opts := optionsFor clock 1
    let variants : List (Nat × String × String × String × String) :=
      [ (1, "reverse-range", "receiver", "1", "0")
      , (2, "missing-role", "null", "0", "0")
      , (3, "missing-first", "receiver", "null", "0")
      , (4, "string-last", "receiver", "0", "str:0") ]
    let mut failures : List String := []
    for (index, name, roleTok, firstTok, lastTok) in variants do
      let prog : Exec → EA Unit := fun e => do
        let client ← connectOk e addr opts s!"AC14 CASE {index} connect"
        pSendLine peer "GO"
        let dispLine ← peerLine peer "DISPOSITION_SENT"
        let actualDisp := match stripPrefix (s!"CASE {index} {name} ") dispLine with
          | some rest => rest
          | none => dispLine
        if actualDisp != s!"DISPOSITION_SENT role={roleTok} first={firstTok} last={lastTok} settled=true state=-" then
          failSetup s!"AC14 CASE {index} peer disposition report differs: {dispLine}"
        let barLine ← peerLine peer "INBOUND"
        let (bid, btag, bpayload) ← optionSetup (parseInboundLine barLine) s!"AC14 CASE {index} malformed INBOUND: {barLine}"
        if bid != 0 || btag != be32Tag 0 || bpayload != msgB then
          failSetup s!"AC14 CASE {index} peer barrier report differs: {barLine}"
        let rcv ← capture (AmqpLeanIn.Client.receive client)
        let cond := if index == 1 then invalidFieldCond else framingErrorCond
        expectProtocol rcv cond "malformed" s!"AC14 CASE {index} {name} receive"
        let _ ← capture (AmqpLeanIn.Client.close client)
        pure ()
      let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
      match ← runProgramOn e (prog e) with
      | .ok () => pure ()
      | .error err =>
          let msg := toString err
          if msg.startsWith "SETUP:" then
            failures := failures ++ [msg]
          else
            failures := failures ++ [s!"ASSERT CASE {index} {name}: {msg}"]
    if !failures.isEmpty then
      if failures.any (fun s => s.startsWith "SETUP") then
        throw (IO.userError ("SETUP: " ++ String.intercalate " | " failures))
      else
        throw (IO.userError ("ASSERT: " ++ String.intercalate " | " failures))
    -- Control exchange.
    let progControl : Exec → EA Unit := fun e => do
      let client ← connectOk e addr opts "AC14 control connect"
      let sentId ← expectOk (← capture (AmqpLeanIn.Client.send client (dataMessage msgA))) "AC14 control send"
      pSendLine peer "GO"
      let outLine ← peerLine peer "OUTBOUND"
      let (outId, outTag, outFmt, outData, outOthers) ← optionSetup (parseOutboundLine "OUTBOUND" outLine) s!"AC14 control malformed OUTBOUND: {outLine}"
      require (outId == sentId && outTag == be32Tag sentId && outFmt == 0 &&
          outData == msgA && outOthers == 0) s!"AC14 control outbound Transfer differs"
      let dispLine ← peerLine peer "DISPOSITION_SENT"
      let dk := kvsAfter "DISPOSITION_SENT" dispLine
      require (kv? dk "role" == some "receiver" &&
          kv? dk "first" == some (toString sentId) &&
          kv? dk "last" == some (toString sentId) &&
          kv? dk "settled" == some "true" &&
          kv? dk "state" == some (outcomeMarker "accepted"))
        s!"AC14 control peer disposition report differs: {dispLine}"
      let barLine ← peerLine peer "INBOUND"
      let (bid, btag, bpayload) ← optionSetup (parseInboundLine barLine) s!"AC14 control malformed INBOUND: {barLine}"
      let received ← expectOk (← capture (AmqpLeanIn.Client.receive client)) "AC14 control receive"
      match messageData? received.message with
      | some data => require (data == bpayload) s!"AC14 control received payload differs"
      | none => failAssert "AC14 control message is not one Data section"
      require (received.deliveryId == bid && received.deliveryTag == btag.data)
        s!"AC14 control received delivery fields differ"
      let closeAcct ← expectOk (← capture (AmqpLeanIn.Client.close client)) "AC14 control close"
      let expectedOutcome := match kv? dk "state" |>.bind stateValueOfMarker with
        | some v => some v
        | none => none
      require (expectedOutcome.isSome) s!"AC14 control peer state marker differs"
      checkSettledOne closeAcct 1 sentId (be32Tag sentId) expectedOutcome "AC14 control close ledger"
    let ec ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
    match ← runProgramOn ec (progControl ec) with
    | .ok () => pure ()
    | .error err => throw err

/-! ## AC15 — fatal inbound frame retained through close -/

private def scenarioAC15 (e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let clock ← newClock
  let opts := optionsFor clock 1
  let client ← connectOk e (Runtime.loopback port.toUInt16) opts "AC15 connect"
  pSendLine peer "FATAL"
  let fatalLine ← peerLine peer "FATAL_SENT"
  let (h, fid, ftag, fdata) ← optionSetup (parseFatalLine fatalLine) s!"AC15 malformed FATAL_SENT line: {fatalLine}"
  requireSetup (h == 99 && fid == 0 && ftag == be32Tag 0 && fdata == msgFatal)
    s!"AC15 fatal fixture differs: {fatalLine}"
  let rcvRes ← capture (AmqpLeanIn.Client.receive client)
  let rcvMsg := match protocolError? rcvRes with
    | some (cond, reason, msg) => cond ++ "\x00" ++ reason ++ "\x00" ++ msg
    | none => ""
  match rcvRes with
  | .error (.protocol cond reason _) =>
      require (cond == unattachedHandleCond && reason == "illegalState")
        s!"AC15 receive error differs: ({cond}, {reason})"
  | .error e => failAssert s!"AC15 receive expected protocol error, got {repr e}"
  | .ok _ => failAssert "AC15 receive delivered a message instead of the protocol error"
  pSendLine peer "STILL_OPEN"
  let beforeLine ← peerLine peer "BEFORE_CLOSE"
  require (beforeLine == "BEFORE_CLOSE open")
    s!"AC15 connection ended before close: {beforeLine}"
  let closeRes ← capture (AmqpLeanIn.Client.close client)
  let closeMsg := match protocolError? closeRes with
    | some (cond, reason, msg) => cond ++ "\x00" ++ reason ++ "\x00" ++ msg
    | none => ""
  require (closeMsg == rcvMsg && !rcvMsg.isEmpty)
    s!"AC15 close error differs from receive error: {closeMsg} vs {rcvMsg}"
  pSendLine peer "AFTER_CLOSE"
  expectClosed (← capture (AmqpLeanIn.Client.accounting client)) "AC15 accounting after close"

/-! ## AC16 — disposition outcome retention and accounting ledger -/

private def scenarioAC16 (e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let clock ← newClock
  let epoch := 6
  let opts := optionsFor clock epoch
  let client ← connectOk e (Runtime.loopback port.toUInt16) opts "AC16 connect"
  let sentIdA ← expectOk (← capture (AmqpLeanIn.Client.send client (dataMessage msgA))) "AC16 send A"
  let sentIdB ← expectOk (← capture (AmqpLeanIn.Client.send client (dataMessage msgB))) "AC16 send B"
  let line0 ← peerLine peer "OUTBOUND"
  let line1 ← peerLine peer "OUTBOUND"
  let p0 ← optionSetup (parseOutboundLine "OUTBOUND" line0) s!"AC16 malformed first OUTBOUND: {line0}"
  let p1 ← optionSetup (parseOutboundLine "OUTBOUND" line1) s!"AC16 malformed second OUTBOUND: {line1}"
  let (id0, tag0, fmt0, data0, others0) := p0
  let (id1, tag1, fmt1, data1, others1) := p1
  require (id0 == sentIdA && tag0 == be32Tag sentIdA && fmt0 == 0 &&
      data0 == msgA && others0 == 0) s!"AC16 outbound A differs"
  require (id1 == sentIdB && tag1 == be32Tag sentIdB && fmt1 == 0 &&
      data1 == msgB && others1 == 0) s!"AC16 outbound B differs"
  let drainLedger ← expectOk (← capture (AmqpLeanIn.Client.drain client)) "AC16 drain"
  checkTwoOutstanding drainLedger epoch "AC16 drain ledger"
  pSendLine peer "STATE"
  let dispSent1 ← peerLine peer "DISPOSITION_SENT"
  let k1 := kvsAfter "DISPOSITION_SENT" dispSent1
  require (kv? k1 "role" == some "receiver" && kv? k1 "first" == some "0" &&
      kv? k1 "last" == some "0" && kv? k1 "settled" == some "false" &&
      kv? k1 "state" == some (outcomeMarker "accepted"))
    s!"AC16 first peer disposition differs: {dispSent1}"
  let acceptedFromPeer := (kv? k1 "state").bind stateValueOfMarker
  let in1 ← peerLine peer "INBOUND"
  let (b1Id, b1Tag, b1Payload) ← optionSetup (parseInboundLine in1) s!"AC16 malformed INBOUND 1: {in1}"
  let recv1 ← expectOk (← capture (AmqpLeanIn.Client.receive client)) "AC16 receive barrier 1"
  match messageData? recv1.message with
  | some data => require (data == b1Payload) s!"AC16 barrier 1 payload differs"
  | none => failAssert "AC16 barrier 1 is not one Data section"
  require (recv1.deliveryId == b1Id && recv1.deliveryTag == b1Tag.data)
    s!"AC16 barrier 1 delivery fields differ"
  let acct1 ← expectOk (← capture (AmqpLeanIn.Client.accounting client)) "AC16 accounting A1"
  require (acct1.settled.isEmpty) s!"AC16 A1 settled should be empty"
  match acct1.outstanding with
  | [e0, e1] =>
      require (entryMatches e0 epoch 0 (be32Tag 0) acceptedFromPeer)
        s!"AC16 A1 entry 0 differs: {repr e0}"
      require (entryMatches e1 epoch 1 (be32Tag 1) none)
        s!"AC16 A1 entry 1 differs: {repr e1}"
  | _ => failAssert s!"AC16 A1 outstanding differs: {repr acct1.outstanding}"
  pSendLine peer "SETTLE"
  let dispSent2 ← peerLine peer "DISPOSITION_SENT"
  let k2 := kvsAfter "DISPOSITION_SENT" dispSent2
  require (kv? k2 "role" == some "receiver" && kv? k2 "first" == some "0" &&
      kv? k2 "last" == some "0" && kv? k2 "settled" == some "true" &&
      kv? k2 "state" == some "-")
    s!"AC16 second peer disposition differs: {dispSent2}"
  let in2 ← peerLine peer "INBOUND"
  let (b2Id, b2Tag, b2Payload) ← optionSetup (parseInboundLine in2) s!"AC16 malformed INBOUND 2: {in2}"
  let recv2 ← expectOk (← capture (AmqpLeanIn.Client.receive client)) "AC16 receive barrier 2"
  match messageData? recv2.message with
  | some data => require (data == b2Payload) s!"AC16 barrier 2 payload differs"
  | none => failAssert "AC16 barrier 2 is not one Data section"
  require (recv2.deliveryId == b2Id && recv2.deliveryTag == b2Tag.data)
    s!"AC16 barrier 2 delivery fields differ"
  let closeAcct ← expectOk (← capture (AmqpLeanIn.Client.close client)) "AC16 close"
  require (closeAcct.receivedUnsettled.isEmpty) s!"AC16 close receivedUnsettled should be empty"
  match closeAcct.settled, closeAcct.outstanding with
  | [e0], [e1] =>
      require (entryMatches e0 epoch 0 (be32Tag 0) acceptedFromPeer)
        s!"AC16 close settled entry differs: {repr e0}"
      require (entryMatches e1 epoch 1 (be32Tag 1) none)
        s!"AC16 close outstanding entry differs: {repr e1}"
  | _, _ => failAssert s!"AC16 close ledger differs: {repr closeAcct}"

/-! ## AC17 — session window exhaustion and handle-less Flow reopen -/

private def scenarioAC17 (e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let clock ← newClock
  let epoch := 1
  let opts := optionsFor clock epoch
  let client ← connectOk e (Runtime.loopback port.toUInt16) opts "AC17 connect"
  let in1 ← peerLine peer "INBOUND"
  let (d1Id, d1Tag, d1Payload) ← optionSetup (parseInboundLine in1) s!"AC17 malformed INBOUND D1: {in1}"
  let rcv1 ← expectOk (← capture (AmqpLeanIn.Client.receive client)) "AC17 receive D1"
  match messageData? rcv1.message with
  | some data => require (data == d1Payload) s!"AC17 D1 payload differs"
  | none => failAssert "AC17 D1 is not one Data section"
  require (rcv1.deliveryId == d1Id && rcv1.deliveryTag == d1Tag.data)
    s!"AC17 D1 delivery fields differ"
  let sendA ← capture (AmqpLeanIn.Client.send client (dataMessage msgA))
  expectProtocol sendA illegalStateCond "limit" "AC17 send A under zero window"
  pSendLine peer "REOPEN"
  let in2 ← peerLine peer "INBOUND"
  let (d2Id, d2Tag, d2Payload) ← optionSetup (parseInboundLine in2) s!"AC17 malformed INBOUND D2: {in2}"
  let rcv2 ← expectOk (← capture (AmqpLeanIn.Client.receive client)) "AC17 receive D2"
  match messageData? rcv2.message with
  | some data => require (data == d2Payload) s!"AC17 D2 payload differs"
  | none => failAssert "AC17 D2 is not one Data section"
  require (rcv2.deliveryId == d2Id && rcv2.deliveryTag == d2Tag.data)
    s!"AC17 D2 delivery fields differ"
  let sentB ← expectOk (← capture (AmqpLeanIn.Client.send client (dataMessage msgB))) "AC17 send B"
  let outLine ← peerLine peer "OUTBOUND"
  let (outId, outTag, outFmt, outData, outOthers) ← optionSetup (parseOutboundLine "OUTBOUND" outLine) s!"AC17 malformed OUTBOUND B: {outLine}"
  require (outId == sentB && outTag == be32Tag sentB && outFmt == 0 &&
      outData == msgB && outOthers == 0) s!"AC17 outbound B differs"
  let _ ← expectOk (← capture (AmqpLeanIn.Client.close client)) "AC17 close"
  -- peer reports remaining frames and the final transfer count
  let mut count := 0
  let mut done := false
  for _ in [0:8] do
    if !done then
      let line ← peerLine peer "FRAME"
      if line.startsWith "TRANSFER_COUNT" then
        match afterWord "TRANSFER_COUNT" line with
        | some [nS] => count := nS.toNat?.getD 0; done := true
        | _ => pure ()
      else if line.startsWith "TEARDOWN" then
        done := true
  require (count == 1) s!"AC17 peer parsed {count} transfer(s), expected 1 (B only)"

/-! ## AC18 — drain and drainReceiver behavior -/

private def scenarioAC18 (e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let clock ← newClock
  let epoch := 8
  let opts := optionsFor clock epoch .autoSettle
  let client ← connectOk e (Runtime.loopback port.toUInt16) opts "AC18 connect"
  let initLine ← peerLine peer "INITIAL_FLOW"
  let initFlow ← optionSetup (parseFlowLine "INITIAL_FLOW" initLine) s!"AC18 malformed INITIAL_FLOW: {initLine}"
  requireSetup (initFlow.handle.isSome)
    s!"AC18 peer initial receiver flow has no handle: {initLine}"
  requireSetup (initFlow.deliveryCount == some 0 && initFlow.linkCredit == some 8)
    s!"AC18 initial receiver flow fields differ: {initLine}"
  let sentId ← expectOk (← capture (AmqpLeanIn.Client.send client (dataMessage msgA))) "AC18 send A"
  let outLine ← peerLine peer "OUTBOUND"
  let (outId, outTag, outFmt, outData, outOthers) ← optionSetup (parseOutboundLine "OUTBOUND" outLine) s!"AC18 malformed OUTBOUND: {outLine}"
  require (outId == sentId && outTag == be32Tag sentId && outFmt == 0 &&
      outData == msgA && outOthers == 0) s!"AC18 outbound A differs"
  let _ ← expectOk (← capture (AmqpLeanIn.Client.drainReceiver client)) "AC18 first drainReceiver"
  let drainLine ← peerLine peer "DRAIN_FLOW"
  let drainFlow ← optionSetup (parseFlowLine "DRAIN_FLOW" drainLine) s!"AC18 malformed DRAIN_FLOW: {drainLine}"
  let dKvs := kvsAfter "DRAIN_FLOW" drainLine
  let octetsBase := (kv? dKvs "octets").bind String.toNat?
  require (drainFlow.drain == some true) s!"AC18 drain flag differs: {drainLine}"
  require (drainFlow.handle == initFlow.handle)
    s!"AC18 drain handle differs from peer initial Flow handle: {drainLine}"
  require (drainFlow.deliveryCount == some 0 && drainFlow.linkCredit == some 8)
    s!"AC18 drain flow counts differ: {drainLine}"
  let _ ← expectOk (← capture (AmqpLeanIn.Client.drainReceiver client)) "AC18 second drainReceiver"
  pSendLine peer "CHECK"
  let check1 ← peerLine peer "CHECK"
  let c1 := kvsAfter "CHECK" check1
  require ((kv? c1 "octets").bind String.toNat? == octetsBase)
    s!"AC18 second drainReceiver wrote octets: {check1}"
  require (kv? c1 "drain_flows" == some "1")
    s!"AC18 second drainReceiver emitted a second drain Flow: {check1}"
  let drainAcct ← expectOk (← capture (AmqpLeanIn.Client.drain client)) "AC18 drain"
  require (drainAcct.settled.isEmpty && drainAcct.receivedUnsettled.isEmpty)
    s!"AC18 drain settled/receivedUnsettled should be empty: {repr drainAcct}"
  match drainAcct.outstanding with
  | [e0] =>
      require (entryMatches e0 epoch 0 (be32Tag 0) none)
        s!"AC18 drain outstanding differs: {repr e0}"
  | _ => failAssert s!"AC18 drain outstanding differs: {repr drainAcct.outstanding}"
  expectClosed (← capture (AmqpLeanIn.Client.send client (dataMessage msgB))) "AC18 send after drain"
  pSendLine peer "CHECK"
  let check2 ← peerLine peer "CHECK"
  let c2 := kvsAfter "CHECK" check2
  require ((kv? c2 "octets").bind String.toNat? == octetsBase)
    s!"AC18 send after drain wrote octets: {check2}"
  require (kv? c2 "transfers" == some "1")
    s!"AC18 refused send produced a Transfer: {check2}"
  pSendLine peer "RELEASE"
  let inLine ← peerLine peer "INBOUND"
  let (inId, inTag, inPayload) ← optionSetup (parseInboundLine inLine) s!"AC18 malformed INBOUND: {inLine}"
  let received ← expectOk (← capture (AmqpLeanIn.Client.receive client)) "AC18 receive after drain"
  match messageData? received.message with
  | some data => require (data == inPayload) s!"AC18 received payload differs"
  | none => failAssert "AC18 received message is not one Data section"
  require (received.deliveryId == inId && received.deliveryTag == inTag.data)
    s!"AC18 received delivery fields differ"
  let dispLine ← peerLine peer "DISPOSITION"
  let dk := kvsAfter "DISPOSITION" dispLine
  require (kv? dk "role" == some "receiver" && kv? dk "first" == some (toString inId) &&
      kv? dk "last" == some (toString inId) && kv? dk "settled" == some "true" &&
      kv? dk "state" == some (outcomeMarker "accepted"))
    s!"AC18 client disposition differs: {dispLine}"
  let closeAcct ← expectOk (← capture (AmqpLeanIn.Client.close client)) "AC18 close"
  match closeAcct.outstanding with
  | [e0] =>
      require (entryMatches e0 epoch 0 (be32Tag 0) none)
        s!"AC18 close outstanding differs: {repr e0}"
  | _ => failAssert s!"AC18 close outstanding differs: {repr closeAcct.outstanding}"
  require (closeAcct.settled.isEmpty && closeAcct.receivedUnsettled.isEmpty)
    s!"AC18 close settled/receivedUnsettled should be empty"
  let summaryLine ← peerLine peer "SUMMARY"
  let sk := kvsAfter "SUMMARY" summaryLine
  require (kv? sk "transfers" == some "1" && kv? sk "drain_flows" == some "1")
    s!"AC18 peer summary differs: {summaryLine}"

/-! ## AC19 and AC20 — connect budget deadline and stop -/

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

private partial def cancelWhenParked (task : LeanIn.Task.Task Unit)
    (stopRef : IO.Ref Bool) (e : Exec) : IO Unit := do
  if ← stopRef.get then pure ()
  else
    let waiting ← LeanIn.Task.Join.waiterCount task.cell
    if waiting > 0 then
      LeanIn.Task.Task.cancel task (Runtime.sharedPush e) ()
    else
      cancelWhenParked task stopRef e

private def scenarioAC19 : IO Unit :=
  withPeer #["amqp-withhold-handshake"] fun peer => do
    let port ← match parsePort (← peer.expectSomeLine "READY") with
      | some p => pure p
      | none => throw (IO.userError "SETUP: expected READY <port>")
    let addr := Runtime.loopback port.toUInt16
    let hc ← Runtime.HarnessClock.new
    let clock := Runtime.HarnessClock.clock hc
    let opts := { optionsFor clock 1 with timeout := some (1000 : Std.Time.Millisecond.Offset) }
    let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
    let prog : EA Unit := do
      let res ← capture (AmqpLeanIn.Client.connect e addr "localhost" opts)
      match res with
      | .error (.transport .deadline) => pure ()
      | .error other => failAssert s!"AC19 expected .transport .deadline, got {repr other}"
      | .ok _ => failAssert "AC19 expected .transport .deadline, got a client"
    let stopRef ← IO.mkRef false
    let task ← IO.asTask (runProgramOn e prog) Task.Priority.dedicated
    let headerLine ← peer.expectSomeLine "HEADER_RECEIVED"
    if headerLine != "HEADER_RECEIVED 414d515000010000" then
      stopRef.set true
      throw (IO.userError s!"SETUP: AC19 peer header report differs: {headerLine}")
    let helper ← IO.asTask (advanceDeadline hc stopRef) Task.Priority.dedicated
    match ← IO.wait task with
    | .error ioErr => stopRef.set true; throw ioErr
    | .ok inner => stopRef.set true; (try let _ ← IO.wait helper; pure () catch _ => pure ())
                   match inner with
                   | .ok () => pure ()
                   | .error err => throw err
    let endLine ← peer.expectSomeLine "TEARDOWN"
    if !(endLine.startsWith "TEARDOWN eof" || endLine.startsWith "TEARDOWN closed") then
      throw (IO.userError s!"SETUP: AC19 peer did not observe teardown: {endLine}")

private def scenarioAC20 : IO Unit :=
  withPeer #["amqp-withhold-handshake"] fun peer => do
    let port ← match parsePort (← peer.expectSomeLine "READY") with
      | some p => pure p
      | none => throw (IO.userError "SETUP: expected READY <port>")
    let addr := Runtime.loopback port.toUInt16
    let hc ← Runtime.HarnessClock.new
    let clock := Runtime.HarnessClock.clock hc
    let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
    let cell ← LeanIn.Task.Join.new (α := Unit)
    let token ← LeanIn.Task.Cancel.new
    let stopTask : LeanIn.Task.Task Unit := ⟨cell, token⟩
    let opts := { optionsFor clock 1 with stop := some stopTask }
    let prog : EA Unit := do
      let res ← capture (AmqpLeanIn.Client.connect e addr "localhost" opts)
      match res with
      | .error (.transport .cancelled) => pure ()
      | .error other => failAssert s!"AC20 expected .transport .cancelled, got {repr other}"
      | .ok _ => failAssert "AC20 expected .transport .cancelled, got a client"
    let stopRef ← IO.mkRef false
    let task ← IO.asTask (runProgramOn e prog) Task.Priority.dedicated
    let headerLine ← peer.expectSomeLine "HEADER_RECEIVED"
    if headerLine != "HEADER_RECEIVED 414d515000010000" then
      stopRef.set true
      throw (IO.userError s!"SETUP: AC20 peer header report differs: {headerLine}")
    let helper ← IO.asTask (cancelWhenParked stopTask stopRef e) Task.Priority.dedicated
    match ← IO.wait task with
    | .error ioErr => stopRef.set true; throw ioErr
    | .ok inner => stopRef.set true; (try let _ ← IO.wait helper; pure () catch _ => pure ())
                   match inner with
                   | .ok () => pure ()
                   | .error err => throw err
    let endLine ← peer.expectSomeLine "TEARDOWN"
    if !(endLine.startsWith "TEARDOWN eof" || endLine.startsWith "TEARDOWN closed") then
      throw (IO.userError s!"SETUP: AC20 peer did not observe teardown: {endLine}")
    let kvs := kvsAfter "TEARDOWN" endLine
    if kv? kvs "extra_octets" != some "0" || kv? kvs "amqp_open" != some "0" then
      throw (IO.userError ("ASSERT: AC20 peer observed application bytes after the header: " ++ endLine))

end ClientContract

open ClientContract

public def main (args : List String) : IO UInt32 := do
  let runOne (id : String) : IO Unit :=
    match id with
    | "AC1" => withPeer #["amqp-exchange"] fun peer => do
        let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
        match ← runProgramOn e (scenarioAC1 e peer) with
        | .ok () => pure ()
        | .error err => throw err
    | "AC2" => withPeer #["amqp-hold-command"] fun peer => do
        let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
        match ← runProgramOn e (scenarioAC2 e peer) with
        | .ok () => pure ()
        | .error err => throw err
    | "AC2b" => withPeer #["amqp-hold-drain"] fun peer => do
        let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
        match ← runProgramOn e (scenarioAC2b e peer) with
        | .ok () => pure ()
        | .error err => throw err
    | "AC3" => withPeer #["amqp-concurrent"] fun peer => do
        let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
        match ← runProgramOn e (scenarioAC3 e peer) with
        | .ok () => pure ()
        | .error err => throw err
    | "AC4" => withPeer #["amqp-gated-flush"] fun peer => do
        let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
        match ← runProgramOn e (scenarioAC4 e peer) with
        | .ok () => pure ()
        | .error err => throw err
    | "AC5" => scenarioAC5
    | "AC6" => withPeer #["amqp-close-inflight"] fun peer => do
        let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
        match ← runProgramOn e (scenarioAC6 e peer) with
        | .ok () => pure ()
        | .error err => throw err
    | "AC6c" => withPeer #["amqp-close-disposition-control"] fun peer => do
        let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
        match ← runProgramOn e (scenarioAC6c e peer) with
        | .ok () => pure ()
        | .error err => throw err
    | "AC7" => withPeer #["amqp-deferred"] fun peer => do
        let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
        match ← runProgramOn e (scenarioAC7 e peer) with
        | .ok () => pure ()
        | .error err => throw err
    | "AC8" => withPeer #["amqp-epoch-pair"] fun peer => do
        let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
        match ← runProgramOn e (scenarioAC8 e peer) with
        | .ok () => pure ()
        | .error err => throw err
    | "AC9" => withPeer #["sasl-amqp-ok"] fun peer => do
        let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
        match ← runProgramOn e (scenarioAC9 e peer) with
        | .ok () => pure ()
        | .error err => throw err
    | "AC10" => withPeer #["sasl-amqp-reject"] scenarioAC10
    | "AC11" => withPeer #["amqp-no-sasl"] fun peer => do
        let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
        match ← runProgramOn e (scenarioAC11 e peer) with
        | .ok () => pure ()
        | .error err => throw err
    | "AC12" => scenarioAC12
    | "AC13" => scenarioAC13
    | "AC14" => scenarioAC14
    | "AC15" => withPeer #["amqp-fatal-handle"] fun peer => do
        let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
        match ← runProgramOn e (scenarioAC15 e peer) with
        | .ok () => pure ()
        | .error err => throw err
        let endLine ← peerLineIO peer "TEARDOWN"
        if !(endLine.startsWith "TEARDOWN eof" || endLine.startsWith "TEARDOWN closed") then
          throw (IO.userError s!"ASSERT: AC15 peer did not observe connection end after close: {endLine}")
    | "AC16" => withPeer #["amqp-outcome-settlement"] fun peer => do
        let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
        match ← runProgramOn e (scenarioAC16 e peer) with
        | .ok () => pure ()
        | .error err => throw err
    | "AC17" => withPeer #["amqp-window-reopen"] fun peer => do
        let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
        match ← runProgramOn e (scenarioAC17 e peer) with
        | .ok () => pure ()
        | .error err => throw err
    | "AC18" => withPeer #["amqp-drain"] fun peer => do
        let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
        match ← runProgramOn e (scenarioAC18 e peer) with
        | .ok () => pure ()
        | .error err => throw err
    | "AC19" => scenarioAC19
    | "AC20" => scenarioAC20
    | _ => throw (IO.userError s!"SETUP: unknown scenario '{id}'")
  let id := match args with
    | [id] => id
    | _ => ""
  let status ←
    try
      if id.isEmpty then
        throw (IO.userError "SETUP: usage: amqp-leanin-client-contract AC1..AC20")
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
