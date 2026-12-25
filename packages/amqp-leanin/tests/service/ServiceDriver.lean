import LeanIn
import LeanIn.Runtime.Net
import LeanIn.Runtime.Clock
import Tls
import AmqpLeanIn.Channel
import AmqpLeanIn.Error
import AmqpLeanIn.Client
import AmqpLeanIn.Supervisor

/-!
# Service behavior-contract driver

Compiled caller for the `AmqpLeanIn` service contracts SV1–SV13b. The scenario
identifier is the single command-line argument. Exit status 0 means the
scenario's own assertions hold, 1 means its own assertion failed, and 2 means a
setup failure that never reached the assertion.

Every scenario drives a public `AmqpLeanIn.Client` (or later `AmqpLeanIn.Host`)
boundary and the independent loopback peer `peer.py`. Payloads, fixtures, and
peer report lines are fixed here and in `peer.py`. No assertion reads elapsed
time; `HarnessClock` supplies virtual time where a deadline or stop is armed,
and the peer-line watchdog is a setup-only liveness bound.
-/

open LeanIn
open AmqpLeanIn

namespace ServiceContract

private abbrev Exec := LeanIn.Sched.Executor LeanIn.Task.Item 256

private abbrev ClientHandle := AmqpLeanIn.Client.Client
private abbrev ClientError := AmqpLeanIn.Client.Error
private abbrev CMessage := AmqpLeanIn.Client.Message
private abbrev COptions := AmqpLeanIn.Client.Options
private abbrev CDelivery := AmqpLeanIn.Client.Delivery

private abbrev SSupervisor := AmqpLeanIn.Supervisor.Supervisor
private abbrev SError := AmqpLeanIn.Supervisor.Error
private abbrev SOptions := AmqpLeanIn.Supervisor.Options
private abbrev SDelivery := AmqpLeanIn.Supervisor.Delivery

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

private def expectOk {α : Type} (res : Except ClientError α) (what : String) :
    EA α :=
  match res with
  | .ok v => pure v
  | .error e => failSetup s!"{what} failed: {repr e}"

private def illegalStateCond : String := SpecAMQP.Client.Session.illegalStateCondition

/-! ## Fixed payloads, message helpers, and tags -/

private def fixedPayload (size mul add : Nat) : ByteArray :=
  Id.run do
    let mut arr : Array UInt8 := Array.emptyWithCapacity size
    for i in [0:size] do
      arr := arr.push (UInt8.ofNat ((i * mul + add) % 256))
    return ByteArray.mk arr

private def msgD0 : ByteArray := fixedPayload 19 17 5
private def msgD1 : ByteArray := fixedPayload 31 23 11
private def msgD2 : ByteArray := fixedPayload 43 31 13

private def descriptorCode (typeName : String) : Nat :=
  match SpecAMQP.Generated.Oasis.descriptorOf typeName with
  | some d => d.domain * 2 ^ 32 + d.code
  | none => 0

private def messageData? (m : CMessage) : Option ByteArray :=
  match m.sections with
  | [sec] =>
      match sec with
      | .described (.ulong code) (.binary payload) =>
          if code == descriptorCode "data" then some (ByteArray.mk payload) else none
      | _ => none
  | _ => none

private def be32Tag (n : Nat) : ByteArray :=
  ByteArray.mk #[
    UInt8.ofNat ((n / 2 ^ 24) % 256),
    UInt8.ofNat ((n / 2 ^ 16) % 256),
    UInt8.ofNat ((n / 2 ^ 8) % 256),
    UInt8.ofNat (n % 256)]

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

private def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (n + '0'.toNat)
  else Char.ofNat (n - 10 + 'a'.toNat)

private def toHex (bytes : ByteArray) : String :=
  String.join (bytes.data.toList.map fun b =>
    String.ofList [hexChar (b.toNat / 16), hexChar (b.toNat % 16)])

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

private def containsSub (hay needle : String) : Bool :=
  if needle.isEmpty then true else (hay.splitOn needle).length > 1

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

private def parseBoolToken (s : String) : Option Bool :=
  if s == "true" then some true
  else if s == "false" then some false
  else none

private def parseInboundLine (line : String) :
    Option (Nat × ByteArray × ByteArray) :=
  match afterWord "INBOUND" line with
  | some [idS, tagS, dataS] => do
      let id ← idS.toNat?
      let tag ← hexDecode tagS
      let data ← hexDecode dataS
      pure (id, tag, data)
  | _ => none

private structure AttachInfo where
  name : String
  handle : Nat
  role : Bool

private def parseAttachLine (line : String) : Option AttachInfo :=
  match afterWord "ATTACH" line with
  | some [name, hs, roleS] => do
      let handle ← hs.toNat?
      let role ← parseBoolToken roleS
      pure { name := name, handle := handle, role := role }
  | _ => none

private structure FlowInfo where
  handle : Nat
  deliveryCount : Nat
  linkCredit : Nat
  drain : Option Bool

private def parseFlowSentLine (line : String) : Option FlowInfo :=
  match afterWord "FLOW_SENT" line with
  | some [hS, dcS, lcS, drainS] => do
      let handle ← hS.toNat?
      let deliveryCount ← dcS.toNat?
      let linkCredit ← lcS.toNat?
      let drain ←
        match drainS with
        | "-" => some none
        | "true" => some (some true)
        | "false" => some (some false)
        | _ => none
      pure { handle := handle, deliveryCount := deliveryCount,
             linkCredit := linkCredit, drain := drain }
  | _ => none

private structure DispInfo where
  role : String
  first : Nat
  last : Nat
  settled : Bool
  state : String

private def parseDispositionLine (line : String) : Option DispInfo :=
  let kvs := kvsAfter "P1_DISPOSITION" line
  match kv? kvs "role", kv? kvs "first", kv? kvs "last",
      kv? kvs "settled", kv? kvs "state" with
  | some role, some firstS, some lastS, some settledS, some state => do
      let first ← firstS.toNat?
      let last ← lastS.toNat?
      let settled ← parseBoolToken settledS
      pure { role := role, first := first, last := last,
             settled := settled, state := state }
  | _, _, _, _, _ => none

private structure CloseCounts where
  conn : Nat
  dispositions : Nat
  flows : Nat

private def parseConnCounts (word : String) (line : String) :
    Option CloseCounts :=
  let kvs := kvsAfter word line
  match (kv? kvs "conn").bind String.toNat?,
      (kv? kvs "dispositions").bind String.toNat?,
      (kv? kvs "flows").bind String.toNat? with
  | some conn, some dispositions, some flows =>
      some { conn := conn, dispositions := dispositions, flows := flows }
  | _, _, _ => none

private def parseCloseReceivedLine (line : String) : Option CloseCounts :=
  parseConnCounts "CLOSE_RECEIVED" line

private def parseResetDoneLine (line : String) : Option CloseCounts :=
  parseConnCounts "RESET_DONE" line

private inductive PeerEvent where
  | disposition (d : DispInfo)
  | flow (f : FlowInfo)

/-! ## Peer process and line queue -/

private structure LineQueue where
  lock : Std.Mutex (List String × Bool)

private def LineQueue.new : IO LineQueue := do
  pure { lock := ← Std.Mutex.new ([], false) }

private partial def pumpLines (h : IO.FS.Handle) (q : LineQueue) : IO Unit := do
  let line ← h.getLine
  let endsNl := line.endsWith "\n"
  let cleaned := chomp line
  if !line.isEmpty then
    q.lock.atomically do
      let (lines, eof) ← get
      set (lines ++ [cleaned], eof || !endsNl)
  if endsNl then
    pumpLines h q
  else
    q.lock.atomically do
      let (lines, _) ← get
      set (lines, true)

private def LineQueue.take (q : LineQueue) : IO (Option String × Bool) :=
  q.lock.atomically do
    let (lines, eof) ← get
    match lines with
    | line :: rest =>
        set (rest, eof)
        pure (some line, eof)
    | [] => pure (none, eof)

private partial def LineQueue.nextWithin (q : LineQueue) (ms : Nat)
    (what : String) : IO String := do
  let deadline ← pure ((← IO.monoNanosNow) + ms * 1000000)
  let rec go : IO String := do
    let (line?, eof) ← q.take
    match line? with
    | some line => pure line
    | none =>
        if eof then
          throw (IO.userError s!"SETUP: peer closed before {what}")
        else
          let now ← IO.monoNanosNow
          if now >= deadline then
            throw (IO.userError s!"SETUP: peer did not report {what} within the host watchdog")
          else do
            IO.sleep 2
            go
  go

private structure Peer where
  stdin : IO.FS.Handle
  q : LineQueue
  stop : IO Unit

private def spawnPeer (args : Array String) : IO Peer := do
  let child ← IO.Process.spawn {
    cmd := "python3"
    args := args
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

private def withPeerMode {α : Type} (mode : String) (body : Peer → IO α) : IO α := do
  let peer ← spawnPeer #["peer.py", mode]
  try body peer
  finally peer.stop

private def ioTask {α : Type} (act : IO α) : EA α := do
  let cell ← ioA (LeanIn.Task.Join.new (α := Except IO.Error α))
  let push ← LeanIn.Task.EAsync.ofAsync LeanIn.Task.Async.resumeShared
  let _ ← ioA (IO.asTask (do
    let res : Except IO.Error α ←
      try pure (.ok (← act))
      catch err => pure (.error err)
    let _ ← LeanIn.Task.Join.resolveFirst? cell push res
    pure ()) Task.Priority.dedicated)
  match ← LeanIn.Task.EAsync.ofAsync ⟨fun k ctx =>
      LeanIn.Task.Join.onReady cell ctx k⟩ with
  | .ok v => pure v
  | .error err => throw err

private def peerLineWithin (p : Peer) (ms : Nat) (what : String) : EA String := do
  let line ← ioTask (p.q.nextWithin ms what)
  if line.startsWith "ERROR" || line.startsWith "PEER " then
    failSetup s!"peer reported {line}"
  else pure line

private def peerLine (p : Peer) (what : String) : EA String :=
  peerLineWithin p 30000 what

private def pSendLine (p : Peer) (line : String) : EA Unit :=
  ioA (p.sendLine line)

private def peerPort (p : Peer) : EA Nat := do
  let line ← peerLine p "READY"
  match parsePort line with
  | some port => pure port
  | none => failSetup s!"expected READY <port>, got '{line.take 100}'"

private def expectPeerExact (p : Peer) (expected : String) : EA Unit := do
  let line ← peerLine p expected
  require (line == expected)
    s!"expected peer line '{expected}', got '{line.take 160}'"

private def expectAttaches (p : Peer) : EA Nat := do
  let l1 ← peerLine p "ATTACH"
  let l2 ← peerLine p "ATTACH"
  let a1 ← optionSetup (parseAttachLine l1) s!"malformed ATTACH line: {l1}"
  let a2 ← optionSetup (parseAttachLine l2) s!"malformed ATTACH line: {l2}"
  match ([a1, a2].filter (fun a => a.role)) with
  | [receiver] =>
      require (receiver.name == "receive")
        s!"receiver attach name differs: {receiver.name}"
      pure receiver.handle
  | _ => failAssert s!"expected exactly one receiver ATTACH, got '{l1}' and '{l2}'"

private def expectFlowSent (p : Peer) (what : String) : EA FlowInfo := do
  let line ← peerLine p "FLOW_SENT"
  match parseFlowSentLine line with
  | some f => pure f
  | none => failSetup s!"{what}: malformed FLOW_SENT line: {line}"

private def nextPeerEvent (p : Peer) (what : String) : EA PeerEvent := do
  let line ← peerLine p what
  if line.startsWith "P1_DISPOSITION " then
    match parseDispositionLine line with
    | some d => pure (.disposition d)
    | none => failSetup s!"{what}: malformed P1_DISPOSITION line: {line}"
  else if line.startsWith "FLOW_SENT " then
    match parseFlowSentLine line with
    | some f => pure (.flow f)
    | none => failSetup s!"{what}: malformed FLOW_SENT line: {line}"
  else
    failAssert s!"{what}: expected a disposition or Flow line, got '{line.take 160}'"

private def expectSettlement (p : Peer) (deliveryId deliveryCount linkCredit : Nat)
    (handle : Nat) (what : String) : EA Unit := do
  let mut disp : Option DispInfo := none
  let mut flow : Option FlowInfo := none
  for _ in [0:2] do
    match ← nextPeerEvent p what with
    | .disposition d => disp := some d
    | .flow f => flow := some f
  match disp, flow with
  | some d, some f =>
      require (d.role == "receiver" && d.first == deliveryId &&
          d.last == deliveryId && d.settled && d.state == "accepted")
        s!"{what}: accepted disposition differs for delivery {deliveryId}: role={d.role} first={d.first} last={d.last} settled={d.settled} state={d.state}"
      require (f.handle == handle && f.deliveryCount == deliveryCount &&
          f.linkCredit == linkCredit && f.drain != some true)
        s!"{what}: replenishing Flow differs: handle={f.handle} delivery-count={f.deliveryCount} link-credit={f.linkCredit} drain={repr f.drain}, expected handle={handle} delivery-count={deliveryCount} link-credit={linkCredit} not-draining"
  | _, _ =>
      failAssert s!"{what}: expected one disposition and one Flow"

private def expectInbound (p : Peer) (id : Nat) (tag : ByteArray)
    (payload : ByteArray) (what : String) : EA Unit := do
  let line ← peerLine p "INBOUND"
  let (inId, inTag, inData) ←
    optionSetup (parseInboundLine line) s!"{what}: malformed INBOUND line: {line}"
  requireSetup (inId == id && inTag == tag && inData == payload)
    s!"{what}: peer INBOUND fixture differs: {line}"

private def checkDelivery (d : CDelivery) (expectedId : Nat)
    (expectedTag : ByteArray) (expectedData : ByteArray) (epoch : Nat)
    (what : String) : EA Unit := do
  require (d.deliveryId == expectedId)
    s!"{what}: delivery id {d.deliveryId} differs from {expectedId}"
  require (d.deliveryTag == expectedTag.data)
    s!"{what}: delivery tag differs from the peer-delivered tag"
  require (d.epoch == epoch)
    s!"{what}: epoch {d.epoch} differs from {epoch}"
  match messageData? (AmqpLeanIn.Client.Delivery.message d) with
  | some data =>
      require (data == expectedData)
        s!"{what}: payload differs from the peer INBOUND payload"
  | none => failAssert s!"{what}: delivery message is not one Data section"

/-! ## Program driver and options -/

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

private def awaitJoin {α : Type} (cell : LeanIn.Task.Join α) : LeanIn.Task.Async α :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady cell ctx k⟩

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

private def newClock : EA Runtime.Clock :=
  ioA (do
    let hc ← Runtime.HarnessClock.new
    pure (Runtime.HarnessClock.clock hc))

private def optionsFor (clock : Runtime.Clock) (epoch : Nat)
    (mode : AmqpLeanIn.Client.ReceiveMode)
    (window : Option Nat) : COptions :=
  { clock := clock
    caFile := some "../channel/fixtures/trusted-ca.pem"
    receiveMode := mode
    epoch := epoch
    writeBatchBytes := 16384
    receiverCreditWindow := window }

private def connectOk (e : Exec) (addr : Std.Net.SocketAddress)
    (opts : COptions) (what : String) : EA ClientHandle := do
  let res ← capture (AmqpLeanIn.Client.connect e addr "localhost" opts)
  expectOk res what

/-! ## Supervisor helpers for SV11 -/

private def captureSup {α : Type} (a : LeanIn.Task.EAsync SError α) :
    EA (Except SError α) :=
  LeanIn.Task.EAsync.ofAsync a

private def expectSupOk {α : Type} (res : Except SError α)
    (what : String) : EA α :=
  match res with
  | .ok v => pure v
  | .error err => failAssert s!"{what}: expected .ok, got {repr err}"

private def supOptionsFor (hc : Runtime.HarnessClock) : SOptions :=
  { clock := hc
    caFile := some "../channel/fixtures/trusted-ca.pem"
    receiveMode := .deferred
    writeBatchBytes := 16384
    receiverCreditWindow := some 2
    closeNotify := false }

private def connectSupervisor (e : Exec) (addr : Std.Net.SocketAddress)
    (opts : SOptions) (what : String) : EA SSupervisor := do
  let res ← captureSup (AmqpLeanIn.Supervisor.connect e addr "localhost" opts)
  match res with
  | .ok s => pure s
  | .error err => failSetup s!"{what} failed: {repr err}"

private partial def waitPendingIO (hc : Runtime.HarnessClock)
    (pred : Nat → Bool) (ms : Nat) (what : String) : IO Nat := do
  let deadline ← pure ((← IO.monoNanosNow) + ms * 1000000)
  let rec go : IO Nat := do
    let p ← Runtime.HarnessClock.pending hc
    if pred p then pure p
    else
      let now ← IO.monoNanosNow
      if now >= deadline then
        throw (IO.userError s!"SETUP: timed out waiting for {what} (pending={p})")
      else do
        IO.sleep 2
        go
  go

private def waitPending (hc : Runtime.HarnessClock) (pred : Nat → Bool)
    (what : String) : EA Nat :=
  ioTask (waitPendingIO hc pred 10000 what)

private def advanceClock (hc : Runtime.HarnessClock) : EA Unit := do
  let moved ← ioTask (Runtime.HarnessClock.advance hc)
  requireSetup moved "SV11 HarnessClock.advance found no pending deadline"

private def checkSupervisorDelivery (d : SDelivery) (expectedId : Nat)
    (expectedTag : ByteArray) (expectedData : ByteArray) (epoch : Nat)
    (what : String) : EA Unit := do
  let gotId := AmqpLeanIn.Supervisor.Delivery.deliveryId d
  let gotTag := AmqpLeanIn.Supervisor.Delivery.deliveryTag d
  let gotEpoch := AmqpLeanIn.Supervisor.Delivery.epoch d
  require (gotId == expectedId)
    s!"{what}: delivery id {gotId} differs from {expectedId}"
  require (gotTag == expectedTag.data)
    s!"{what}: delivery tag differs from the peer-delivered tag"
  require (gotEpoch == epoch)
    s!"{what}: epoch {gotEpoch} differs from {epoch}"
  match messageData? (AmqpLeanIn.Supervisor.Delivery.message d) with
  | some data =>
      require (data == expectedData)
        s!"{what}: payload differs from the peer INBOUND payload"
  | none => failAssert s!"{what}: delivery message is not one Data section"

private def requireFlow (f : FlowInfo) (handle deliveryCount linkCredit : Nat)
    (drain : Option Bool) (what : String) : EA Unit := do
  require (f.handle == handle)
    s!"{what}: Flow handle {f.handle} differs from receiver ATTACH handle {handle}"
  require (f.deliveryCount == deliveryCount)
    s!"{what}: Flow delivery-count {f.deliveryCount} differs from {deliveryCount}"
  require (f.linkCredit == linkCredit)
    s!"{what}: Flow link-credit {f.linkCredit} differs from {linkCredit}"
  require (f.drain == drain)
    s!"{what}: Flow drain flag {repr f.drain} differs from {repr drain}"

/-! ## SV13 — client receiver credit window replenishes at settlement -/

private def scenarioSV13 (e : Exec) (p : Peer) : EA Unit := do
  let port ← peerPort p
  let clock ← newClock
  let epoch := 13
  let opts := optionsFor clock epoch .deferred (some 2)
  let client ← connectOk e (Runtime.loopback port.toUInt16) opts "SV13 connect"
  let receiverHandle ← expectAttaches p
  expectPeerExact p "CONNECT 1"
  let initial ← expectFlowSent p "SV13 initial Flow"
  require (initial.handle == receiverHandle)
    s!"SV13 initial Flow handle differs from the receiver ATTACH handle: {initial.handle} vs {receiverHandle}"
  require (initial.deliveryCount == 0)
    s!"SV13 initial Flow delivery-count {initial.deliveryCount} differs from 0"
  require (initial.linkCredit == 2)
    s!"SV13 initial Flow link-credit {initial.linkCredit} differs from configured window 2"
  require (initial.drain != some true)
    s!"SV13 initial Flow carries the drain flag: {repr initial.drain}"

  pSendLine p s!"SEND 0 {toHex msgD0}"
  pSendLine p s!"SEND 1 {toHex msgD1}"
  expectInbound p 0 (be32Tag 0) msgD0 "SV13 inbound 0"
  expectInbound p 1 (be32Tag 1) msgD1 "SV13 inbound 1"

  let d0 ← expectOk (← capture (AmqpLeanIn.Client.receiveDeferred client))
    "SV13 receiveDeferred 0"
  let d1 ← expectOk (← capture (AmqpLeanIn.Client.receiveDeferred client))
    "SV13 receiveDeferred 1"
  checkDelivery d0 0 (be32Tag 0) msgD0 epoch "SV13 delivery 0"
  checkDelivery d1 1 (be32Tag 1) msgD1 epoch "SV13 delivery 1"

  let _ ← expectOk (← capture (AmqpLeanIn.Client.accept client d0))
    "SV13 accept 0"
  expectSettlement p 0 2 1 receiverHandle "SV13 after accepting delivery 0"

  let _ ← expectOk (← capture (AmqpLeanIn.Client.accept client d1))
    "SV13 accept 1"
  expectSettlement p 1 2 2 receiverHandle "SV13 after accepting delivery 1"

  pSendLine p s!"SEND 2 {toHex msgD2}"
  expectInbound p 2 (be32Tag 2) msgD2 "SV13 inbound 2"
  let d2 ← expectOk (← capture (AmqpLeanIn.Client.receiveDeferred client))
    "SV13 receiveDeferred 2"
  checkDelivery d2 2 (be32Tag 2) msgD2 epoch "SV13 delivery 2"
  let _ ← expectOk (← capture (AmqpLeanIn.Client.accept client d2))
    "SV13 accept 2"
  expectSettlement p 2 3 2 receiverHandle "SV13 after accepting delivery 2"

  let _ ← expectOk (← capture (AmqpLeanIn.Client.close client)) "SV13 close"
  pure ()

/-! ## SV13b — client receiver window refuses a transfer beyond its credit -/

private def scenarioSV13b (e : Exec) (p : Peer) : EA Unit := do
  let port ← peerPort p
  let epoch := 14

  -- Positive control on the peer's disposition detector: a separate control
  -- Client connection receives and accepts one deferred delivery, so the peer
  -- reports a per-connection disposition count of 1 before the subject
  -- connection's count of 0 is trusted.
  let controlClock ← newClock
  let controlOpts := optionsFor controlClock epoch .deferred none
  let control ← connectOk e (Runtime.loopback port.toUInt16) controlOpts
    "SV13b control connect"
  let controlHandle ← expectAttaches p
  expectPeerExact p "CONNECT 1"
  let controlInitial ← expectFlowSent p "SV13b control initial Flow"
  require (controlInitial.handle == controlHandle)
    s!"SV13b control initial Flow handle differs from the receiver ATTACH handle: {controlInitial.handle} vs {controlHandle}"
  require (controlInitial.deliveryCount == 0)
    s!"SV13b control initial Flow delivery-count {controlInitial.deliveryCount} differs from 0"
  require (controlInitial.drain != some true)
    s!"SV13b control initial Flow carries the drain flag: {repr controlInitial.drain}"

  pSendLine p s!"SEND 0 {toHex msgD0}"
  expectInbound p 0 (be32Tag 0) msgD0 "SV13b control inbound 0"
  let controlDelivery ← expectOk
    (← capture (AmqpLeanIn.Client.receiveDeferred control))
    "SV13b control receiveDeferred 0"
  checkDelivery controlDelivery 0 (be32Tag 0) msgD0 epoch
    "SV13b control delivery 0"
  let _ ← expectOk (← capture (AmqpLeanIn.Client.accept control controlDelivery))
    "SV13b control accept 0"
  let controlDispLine ← peerLine p "SV13b control P1_DISPOSITION"
  let controlDisp ← optionSetup (parseDispositionLine controlDispLine)
    s!"SV13b control: malformed P1_DISPOSITION line: {controlDispLine}"
  require (controlDisp.role == "receiver" && controlDisp.first == 0 &&
      controlDisp.last == 0 && controlDisp.settled &&
      controlDisp.state == "accepted")
    s!"SV13b control: accepted disposition differs for delivery 0: role={controlDisp.role} first={controlDisp.first} last={controlDisp.last} settled={controlDisp.settled} state={controlDisp.state}"
  let _ ← capture (AmqpLeanIn.Client.close control)
  let controlCloseLine ← peerLine p "SV13b control CLOSE_RECEIVED"
  require (controlCloseLine.startsWith "CLOSE_RECEIVED ")
    s!"SV13b control expected CLOSE_RECEIVED, got '{controlCloseLine.take 160}'"
  let controlCounts ← optionSetup (parseCloseReceivedLine controlCloseLine)
    s!"SV13b control malformed CLOSE_RECEIVED line: {controlCloseLine}"
  require (controlCounts.conn == 1)
    s!"SV13b control expected connection 1, got {controlCounts.conn}"
  require (controlCounts.dispositions == 1)
    s!"SV13b control: peer parsed {controlCounts.dispositions} disposition(s) on the control connection, expected 1"
  require (controlCounts.flows == 1)
    s!"SV13b control: peer parsed {controlCounts.flows} Flow(s) on the control connection, expected 1"

  let clock ← newClock
  let opts := optionsFor clock epoch .deferred (some 2)
  let client ← connectOk e (Runtime.loopback port.toUInt16) opts "SV13b connect"
  let receiverHandle ← expectAttaches p
  expectPeerExact p "CONNECT 2"
  let initial ← expectFlowSent p "SV13b initial Flow"
  require (initial.handle == receiverHandle)
    s!"SV13b initial Flow handle differs from the receiver ATTACH handle: {initial.handle} vs {receiverHandle}"
  require (initial.deliveryCount == 0)
    s!"SV13b initial Flow delivery-count {initial.deliveryCount} differs from 0"
  require (initial.linkCredit == 2)
    s!"SV13b initial Flow link-credit {initial.linkCredit} differs from configured window 2"
  require (initial.drain != some true)
    s!"SV13b initial Flow carries the drain flag: {repr initial.drain}"

  pSendLine p s!"SEND 0 {toHex msgD0}"
  pSendLine p s!"SEND 1 {toHex msgD1}"
  expectInbound p 0 (be32Tag 0) msgD0 "SV13b inbound 0"
  expectInbound p 1 (be32Tag 1) msgD1 "SV13b inbound 1"

  let d0 ← expectOk (← capture (AmqpLeanIn.Client.receiveDeferred client))
    "SV13b receiveDeferred 0"
  let d1 ← expectOk (← capture (AmqpLeanIn.Client.receiveDeferred client))
    "SV13b receiveDeferred 1"
  checkDelivery d0 0 (be32Tag 0) msgD0 epoch "SV13b delivery 0"
  checkDelivery d1 1 (be32Tag 1) msgD1 epoch "SV13b delivery 1"
  require (d0.deliveryId != d1.deliveryId)
    s!"SV13b deferred handles are not distinct: both bind delivery {d0.deliveryId}"
  require (d0.deliveryTag != d1.deliveryTag)
    "SV13b first two deferred handles carry the same delivery tag"

  pSendLine p s!"SEND 2 {toHex msgD2}"
  expectInbound p 2 (be32Tag 2) msgD2 "SV13b inbound 2"
  let res ← capture (AmqpLeanIn.Client.receiveDeferred client)
  match res with
  | .error (.protocol cond reasonClass message) =>
      require (cond == illegalStateCond)
        s!"SV13b expected protocol condition {illegalStateCond}, got {cond}"
      require (reasonClass == "limit")
        s!"SV13b expected protocol reasonClass limit, got {reasonClass}"
      require (containsSub message "window" && containsSub message "2")
        s!"SV13b protocol limit error does not name the configured credit window 2: {message}"
  | .error other =>
      failAssert s!"SV13b expected a typed protocol limit error, got {repr other}"
  | .ok _ =>
      failAssert "SV13b expected a typed protocol limit error, got a third deferred delivery"

  let _ ← capture (AmqpLeanIn.Client.close client)
  let closeLine ← peerLine p "CLOSE_RECEIVED"
  require (closeLine.startsWith "CLOSE_RECEIVED ")
    s!"SV13b expected CLOSE_RECEIVED, got '{closeLine.take 160}'"
  let closeCounts ← optionSetup (parseCloseReceivedLine closeLine)
    s!"SV13b malformed CLOSE_RECEIVED line: {closeLine}"
  require (closeCounts.conn == 2)
    s!"SV13b expected connection 2, got {closeCounts.conn}"
  require (closeCounts.dispositions == 0)
    s!"SV13b: peer parsed {closeCounts.dispositions} disposition(s) on the subject connection, expected none for the refused third delivery"
  require (closeCounts.flows == 1)
    s!"SV13b: peer parsed {closeCounts.flows} Flow(s) on the subject connection, expected only the initial Flow granting credit 2"

/-! ## SV11 — supervisor drainReceiver is idempotent and retained across reattachment -/

private def scenarioSV11 (e : Exec) (p : Peer) : EA Unit := do
  let port ← peerPort p
  let hc ← ioA Runtime.HarnessClock.new
  let opts := supOptionsFor hc
  let supervisor ← connectSupervisor e (Runtime.loopback port.toUInt16)
    opts "SV11 connect"
  let originalHandle ← expectAttaches p
  expectPeerExact p "CONNECT 1"
  let originalInitial ← expectFlowSent p "SV11 original initial Flow"
  requireFlow originalInitial originalHandle 0 2 none
    "SV11 original initial Flow"

  let _ ← expectSupOk
    (← captureSup (AmqpLeanIn.Supervisor.drainReceiver supervisor))
    "SV11 first drainReceiver"
  let _ ← expectSupOk
    (← captureSup (AmqpLeanIn.Supervisor.drainReceiver supervisor))
    "SV11 second drainReceiver"

  let originalDrain ← expectFlowSent p "SV11 original drain Flow"
  requireFlow originalDrain originalHandle 0 2 (some true)
    "SV11 original drain Flow"

  -- RESET drops the first session. The next line must be RESET_DONE: an extra drain
  -- Flow from the repeated call would be reported before it and fail the prefix check,
  -- and the reported Flow count binds the original session to exactly initial + one drain.
  pSendLine p "RESET"
  let resetLine ← peerLine p "SV11 RESET_DONE"
  require (resetLine.startsWith "RESET_DONE ")
    s!"SV11 expected RESET_DONE after exactly one drain Flow, got '{resetLine.take 160}'"
  let resetCounts ← optionSetup (parseResetDoneLine resetLine)
    s!"SV11 malformed RESET_DONE line: {resetLine}"
  require (resetCounts.conn == 1)
    s!"SV11 RESET_DONE expected connection 1, got {resetCounts.conn}"
  require (resetCounts.dispositions == 0)
    s!"SV11 RESET_DONE parsed {resetCounts.dispositions} disposition(s) on the original session, expected 0"
  require (resetCounts.flows == 2)
    s!"SV11 RESET_DONE parsed {resetCounts.flows} Flow(s) on the original session, expected exactly initial + one drain Flow (2)"

  let p0 ← waitPending hc (fun n => n >= 1) "SV11 supervisor retry timer"
  require (p0 >= 1) s!"SV11 expected an armed retry timer after RESET, pending={p0}"
  advanceClock hc

  let replacementHandle ← expectAttaches p
  expectPeerExact p "CONNECT 2"
  let replacementInitial ← expectFlowSent p "SV11 replacement initial Flow"
  requireFlow replacementInitial replacementHandle 0 2 none
    "SV11 replacement initial Flow"
  let replacementDrain ← expectFlowSent p "SV11 replacement drain Flow"
  requireFlow replacementDrain replacementHandle 0 2 (some true)
    "SV11 replacement drain Flow"

  pSendLine p s!"SEND 0 {toHex msgD0}"
  expectInbound p 0 (be32Tag 0) msgD0 "SV11 replacement inbound 0"
  let delivery ← expectSupOk
    (← captureSup (AmqpLeanIn.Supervisor.receiveDeferred supervisor))
    "SV11 receiveDeferred"
  checkSupervisorDelivery delivery 0 (be32Tag 0) msgD0 2
    "SV11 replacement delivery 0"
  let _ ← expectSupOk
    (← captureSup (AmqpLeanIn.Supervisor.accept supervisor delivery))
    "SV11 accept"

  let dispLine ← peerLine p "SV11 disposition"
  require (dispLine.startsWith "P1_DISPOSITION ")
    s!"SV11 expected the accepted disposition before any new Flow, got '{dispLine.take 160}'"
  let disp ← optionSetup (parseDispositionLine dispLine)
    s!"SV11 malformed P1_DISPOSITION line: {dispLine}"
  require (disp.role == "receiver" && disp.first == 0 && disp.last == 0 &&
      disp.settled && disp.state == "accepted")
    s!"SV11 disposition differs for delivery 0: role={disp.role} first={disp.first} last={disp.last} settled={disp.settled} state={disp.state}"

  let _ ← expectSupOk
    (← captureSup (AmqpLeanIn.Supervisor.close supervisor))
    "SV11 close"
  let closeLine ← peerLine p "SV11 CLOSE_RECEIVED"
  require (closeLine.startsWith "CLOSE_RECEIVED ")
    s!"SV11 expected CLOSE_RECEIVED with no new Flow after settlement, got '{closeLine.take 160}'"
  let closeCounts ← optionSetup (parseCloseReceivedLine closeLine)
    s!"SV11 malformed CLOSE_RECEIVED line: {closeLine}"
  require (closeCounts.conn == 2)
    s!"SV11 CLOSE_RECEIVED expected connection 2, got {closeCounts.conn}"
  require (closeCounts.dispositions == 1)
    s!"SV11 CLOSE_RECEIVED parsed {closeCounts.dispositions} disposition(s) on the replacement session, expected the accepted delivery disposition (1)"
  require (closeCounts.flows == 2)
    s!"SV11 CLOSE_RECEIVED parsed {closeCounts.flows} Flow(s) on the replacement session, expected initial + retained drain only (2), with no replenishing Flow after settlement"

private def runScenario (mode : String) (scenario : Exec → Peer → EA Unit) : IO Unit :=
  withPeerMode mode fun peer => do
    let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
    match ← runProgramOn e (scenario e peer) with
    | .ok () => pure ()
    | .error err => throw err

end ServiceContract

open ServiceContract

public def main (args : List String) : IO UInt32 := do
  let id := match args with
    | [id] => id
    | _ => ""
  let runOne (id : String) : IO Unit :=
    match id with
    | "SV11" => runScenario "sv11" scenarioSV11
    | "SV13" => runScenario "sv13" scenarioSV13
    | "SV13b" => runScenario "sv13b" scenarioSV13b
    | _ => throw (IO.userError s!"SETUP: unknown scenario '{id}'")
  let status ←
    try
      if id.isEmpty then
        throw (IO.userError "SETUP: usage: amqp-leanin-service-contract SV11|SV13|SV13b")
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
