import LeanIn
import LeanIn.Runtime.Net
import LeanIn.Runtime.Clock
import Tls
import AmqpLeanIn.Channel
import AmqpLeanIn.Error
import AmqpLeanIn.Client
import AmqpLeanIn.Supervisor
import AmqpLeanIn.Service
import AmqpLeanIn.Host
import Client.BrokerProfile
import Client.Profile.ServiceBus
import Client.Profile.RabbitMQ
import Generated.Oasis.Types

/-!
# Addressing behavior-contract driver

Compiled caller for the `AmqpLeanIn` addressing contracts AD1–AD5. The
scenario identifier is the single command-line argument. Exit status 0 means the
scenario's own assertion holds, 1 means its own assertion failed, and 2 means a
setup failure that never reached the assertion.

Every scenario drives a public `AmqpLeanIn.Client`, `AmqpLeanIn.Supervisor`, or
`AmqpLeanIn.Host` boundary and the independent loopback peer `peer.py`. The
peer parses and reports the wire fields; the driver binds those reported fields
to the configured values. No assertion reads elapsed time; `HarnessClock`
supplies virtual time for retry deadlines, and peer-line and socket bounds are
setup-only liveness bounds.
-/

open LeanIn
open AmqpLeanIn

namespace AddressingContract

private abbrev Exec := LeanIn.Sched.Executor LeanIn.Task.Item 256

private abbrev ClientHandle := AmqpLeanIn.Client.Client
private abbrev ClientError := AmqpLeanIn.Client.Error
private abbrev COptions := AmqpLeanIn.Client.Options

private abbrev SSupervisor := AmqpLeanIn.Supervisor.Supervisor
private abbrev SError := AmqpLeanIn.Supervisor.Error
private abbrev SOptions := AmqpLeanIn.Supervisor.Options

private abbrev HHost := AmqpLeanIn.Host.Host
private abbrev HError := AmqpLeanIn.Host.Error
private abbrev HAccountingRow := AmqpLeanIn.Host.SourceAccounting
private abbrev SvcSource := AmqpLeanIn.Service.Source
private abbrev SvcOptions := AmqpLeanIn.Service.Options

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

private def captureSup {α : Type} (a : LeanIn.Task.EAsync SError α) :
    EA (Except SError α) :=
  LeanIn.Task.EAsync.ofAsync a

private def captureHost {α : Type} (a : LeanIn.Task.EAsync HError α) :
    EA (Except HError α) :=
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
  | .error err => failSetup s!"{what} failed: {repr err}"

private def expectSupOk {α : Type} (res : Except SError α) (what : String) :
    EA α :=
  match res with
  | .ok v => pure v
  | .error err => failAssert s!"{what} returned {repr err}"

private def expectHostOk {α : Type} (res : Except HError α) (what : String) :
    EA α :=
  match res with
  | .ok v => pure v
  | .error err => failAssert s!"{what} returned {repr err}"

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

/-! ## Byte, token, and line helpers -/

private def chomp (s : String) : String :=
  String.ofList ((s.toList.reverse.dropWhile
    (fun c => c == '\n' || c == '\r' || c == ' ' || c == '\t')).reverse)

private def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (n + '0'.toNat)
  else Char.ofNat (n - 10 + 'a'.toNat)

private def toHex (bytes : ByteArray) : String :=
  String.join (bytes.data.toList.map fun b =>
    String.ofList [hexChar (b.toNat / 16), hexChar (b.toNat % 16)])

private def strToken (s : String) : String :=
  "str." ++ toHex s.toUTF8

private def descriptorCode (typeName : String) : Nat :=
  match SpecAMQP.Generated.Oasis.types.find? (fun entry => entry.name == typeName) with
  | some entry =>
      match entry.descriptor with
      | some descriptor => descriptor.domain * 2 ^ 32 + descriptor.code
      | none => 0
  | none => 0

private def compositeToken (typeName : String) (address : String) : String :=
  s!"described.int.{descriptorCode typeName}(list.1[{strToken address}])"

private def parsePort (line : String) : Option Nat :=
  match (line.splitOn " ") with
  | ["READY", portS] => portS.toNat?
  | _ => none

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

private def parseConnectLine (line : String) : Option Nat :=
  match afterWord "CONNECT" line with
  | some [nS] => nS.toNat?
  | _ => none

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

private def pSendLine (p : Peer) (line : String) : EA Unit :=
  ioA (p.sendLine line)

private def peerLineWithin (p : Peer) (ms : Nat) (what : String) : EA String := do
  let line ← ioTask (p.q.nextWithin ms what)
  if line.startsWith "ERROR" || line.startsWith "PEER " then
    failSetup s!"peer reported {line}"
  else pure line

private def peerLine (p : Peer) (what : String) : EA String :=
  peerLineWithin p 30000 what

private def peerPort (p : Peer) : EA Nat := do
  let line ← peerLine p "READY"
  match parsePort line with
  | some port => pure port
  | none => failSetup s!"expected READY <port>, got '{line.take 100}'"

private def expectPeerExact (p : Peer) (expected : String) : EA Unit := do
  let line ← peerLine p expected
  require (line == expected)
    s!"expected peer line '{expected}', got '{line.take 160}'"

/-! ## Parsed peer reports -/

private structure OpenReport where
  conn : Nat
  container : String
  hostname : String

private structure AttachReport where
  conn : Nat
  name : String
  handle : String
  role : String
  f4 : String
  f5 : String
  f6 : String
  f7 : String
  f8 : String
  f9 : String
  f10 : String

private structure ConnReport where
  conn : Nat
  opened : OpenReport
  attaches : List AttachReport

private def parseOpenLine (line : String) : Option OpenReport := do
  let kvs := kvsAfter "OPEN" line
  let connS ← kv? kvs "conn"
  let conn ← connS.toNat?
  let container ← kv? kvs "container-id"
  let hostname ← kv? kvs "hostname"
  pure { conn, container, hostname }

private def parseAttachLine (line : String) : Option AttachReport := do
  let kvs := kvsAfter "ATTACH" line
  let connS ← kv? kvs "conn"
  let conn ← connS.toNat?
  let name ← kv? kvs "name"
  let handle ← kv? kvs "handle"
  let role ← kv? kvs "role"
  let f4 ← kv? kvs "f4"
  let f5 ← kv? kvs "f5"
  let f6 ← kv? kvs "f6"
  let f7 ← kv? kvs "f7"
  let f8 ← kv? kvs "f8"
  let f9 ← kv? kvs "f9"
  let f10 ← kv? kvs "f10"
  pure { conn, name, handle, role, f4, f5, f6, f7, f8, f9, f10 }

private structure CollectState where
  opens : List OpenReport := []
  attaches : List AttachReport := []
  done : List Nat := []

private def updateCollect (st : CollectState) (line : String) :
    Except String CollectState :=
  if line.startsWith "OPEN " then
    match parseOpenLine line with
    | some report => .ok { st with opens := st.opens ++ [report] }
    | none => .error s!"malformed OPEN line: {line}"
  else if line.startsWith "ATTACH " then
    match parseAttachLine line with
    | some report => .ok { st with attaches := st.attaches ++ [report] }
    | none => .error s!"malformed ATTACH line: {line}"
  else if line.startsWith "CONNECT " then
    match parseConnectLine line with
    | some conn => .ok { st with done := st.done ++ [conn] }
    | none => .error s!"malformed CONNECT line: {line}"
  else .error s!"unexpected peer line: {line.take 160}"

private partial def collectHandshakesGo (p : Peer) (target : Nat)
    (st : CollectState) : EA CollectState := do
  if st.done.length >= target then pure st
  else do
    let line ← peerLine p "handshake report"
    match updateCollect st line with
    | .ok st' => collectHandshakesGo p target st'
    | .error message => failSetup message

private def reportFor (st : CollectState) (conn : Nat) :
    Except String ConnReport := do
  let opened ←
    match st.opens.find? (fun report => report.conn == conn) with
    | some report => .ok report
    | none => .error s!"peer reported CONNECT {conn} with no OPEN line"
  let attaches := st.attaches.filter (fun report => report.conn == conn)
  .ok { conn, opened, attaches }

private def collectHandshakes (p : Peer) (target : Nat) : EA (List ConnReport) := do
  let st ← collectHandshakesGo p target {}
  match st.done.mapM (fun conn => reportFor st conn) with
  | .ok reports => pure reports
  | .error message => failSetup message

/-! ## Relational bindings from configured strings to parsed wire fields -/

private structure ExpectedAddressing where
  openHostname : String
  senderSource : Option String
  senderTarget : Option String
  receiverSource : Option String
  receiverTarget : Option String

private def ensureE (cond : Bool) (message : String) : Except String Unit :=
  if cond then .ok () else .error message

private def requireTokenE (what actual expected : String) : Except String Unit :=
  ensureE (actual == expected) s!"{what}: peer reported {actual}, expected {expected}"

private def requireUnsetE (what actual : String) : Except String Unit :=
  ensureE (actual == "null" || actual == "absent")
    s!"{what}: peer reported {actual}, expected null or absent"

private def optionSideToken (typeName : String) : Option String → String
  | none => "null"
  | some address => compositeToken typeName address

private def validateConnPure (what : String) (expected : ExpectedAddressing)
    (report : ConnReport) : Except String Unit := do
  let o := report.opened
  requireTokenE s!"{what} open container-id" o.container (strToken "amqp-leanin-client")
  requireTokenE s!"{what} open hostname" o.hostname (strToken expected.openHostname)
  let attaches := report.attaches
  ensureE (attaches.length == 2)
    s!"{what} conn {report.conn}: peer reported {attaches.length} client attach frame(s), \
      expected 2"
  match attaches with
  | [sender, receiver] => do
      requireTokenE s!"{what} attach 1 name" sender.name (strToken "send")
      requireTokenE s!"{what} attach 1 role" sender.role "sender"
      ensureE (sender.handle.startsWith "int.")
        s!"{what} sender handle token is {sender.handle}, expected an integer token"
      requireTokenE s!"{what} sender snd-settle-mode" sender.f4 "null"
      requireTokenE s!"{what} sender rcv-settle-mode" sender.f5 "null"
      requireTokenE s!"{what} sender source" sender.f6
        (optionSideToken "source" expected.senderSource)
      requireTokenE s!"{what} sender target" sender.f7
        (optionSideToken "target" expected.senderTarget)
      requireTokenE s!"{what} sender unsettled" sender.f8 "null"
      requireTokenE s!"{what} sender incomplete-unsettled" sender.f9 "null"
      requireTokenE s!"{what} sender initial-delivery-count" sender.f10 "int.0"
      requireTokenE s!"{what} attach 2 name" receiver.name (strToken "receive")
      requireTokenE s!"{what} attach 2 role" receiver.role "receiver"
      ensureE (receiver.handle.startsWith "int.")
        s!"{what} receiver handle token is {receiver.handle}, expected an integer token"
      requireTokenE s!"{what} receiver snd-settle-mode" receiver.f4 "null"
      requireTokenE s!"{what} receiver rcv-settle-mode" receiver.f5 "null"
      match expected.receiverSource with
      | some address =>
          requireTokenE s!"{what} receiver source" receiver.f6
            (compositeToken "source" address)
      | none =>
          if expected.receiverTarget.isSome then
            requireTokenE s!"{what} receiver source" receiver.f6 "null"
          else
            requireUnsetE s!"{what} receiver source" receiver.f6
      match expected.receiverTarget with
      | some address =>
          requireTokenE s!"{what} receiver target" receiver.f7
            (compositeToken "target" address)
      | none =>
          requireUnsetE s!"{what} receiver target" receiver.f7
      requireTokenE s!"{what} receiver unsettled" receiver.f8 "absent"
      requireTokenE s!"{what} receiver incomplete-unsettled" receiver.f9 "absent"
      requireTokenE s!"{what} receiver initial-delivery-count" receiver.f10 "absent"
  | _ => .error s!"{what}: unexpected attach report count"

private def validateConn (what : String) (expected : ExpectedAddressing)
    (report : ConnReport) : EA Unit :=
  match validateConnPure what expected report with
  | .ok () => pure ()
  | .error message => failAssert message

private def connMatches (expected : ExpectedAddressing) (report : ConnReport) : Bool :=
  match validateConnPure "match" expected report with
  | .ok () => true
  | .error _ => false

/-! ## Harness-clock helpers -/

private def newClock : EA Runtime.Clock :=
  ioA (do
    let hc ← Runtime.HarnessClock.new
    pure (Runtime.HarnessClock.clock hc))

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
  let moved ← ioA (Runtime.HarnessClock.advance hc)
  requireSetup moved "HarnessClock.advance found no pending deadline"

/-! ## Client helpers -/

private def clientOptions (clock : Runtime.Clock) (openHostname : String)
    (senderSource senderTarget receiverSource receiverTarget : Option String) : COptions :=
  { clock := clock
    caFile := some "../channel/fixtures/trusted-ca.pem"
    openHostname := some openHostname
    senderSource := senderSource
    senderTarget := senderTarget
    receiverSource := receiverSource
    receiverTarget := receiverTarget }

private def connectClient (e : Exec) (port : Nat) (opts : COptions)
    (what : String) : EA ClientHandle := do
  let res ← capture
    (AmqpLeanIn.Client.connect e (Runtime.loopback port.toUInt16) "localhost" opts)
  expectOk res what

private def closeClient (client : ClientHandle) (what : String) : EA Unit := do
  match ← capture (AmqpLeanIn.Client.close client) with
  | .ok _ => pure ()
  | .error err => failAssert s!"{what} close returned {repr err}"

/-! ## AD1 — configured client carries open hostname and all four terminus addresses -/

private def scenarioAD1 (e : Exec) (p : Peer) : EA Unit := do
  let port ← peerPort p
  let clock ← newClock
  let configured := ExpectedAddressing.mk
    "broker.b1.example"
    (some "sender-src.b1.example")
    (some "sender-tgt.b1.example")
    (some "receiver-src.b1.example")
    (some "receiver-tgt.b1.example")
  require (configured.senderTarget != configured.receiverSource)
    "AD1 sender target and receiver source are not distinct"
  let opts := clientOptions clock configured.openHostname
    configured.senderSource configured.senderTarget
    configured.receiverSource configured.receiverTarget
  let client ← connectClient e port opts "AD1 connect"
  let reports ← collectHandshakes p 1
  match reports with
  | [report] => validateConn "AD1" configured report
  | _ => failAssert s!"AD1 expected one peer connection report, got {reports.length}"
  closeClient client "AD1"

/-! ## AD2 — Service Bus rendered node names reach the wire -/

private def scenarioAD2 (e : Exec) (p : Peer) : EA Unit := do
  let port ← peerPort p
  let clock ← newClock
  let profile := SpecAMQP.Client.Profile.ServiceBus.serviceBus
  let address : SpecAMQP.Client.BrokerProfile.Address :=
    { segments := ["b1-topic", "b1-sub"] }
  let target ←
    match SpecAMQP.Client.BrokerProfile.BrokerProfile.renderAddress
        profile address .target with
    | .ok rendered => pure rendered
    | .error err => failSetup s!"AD2 Service Bus target render failed: {err.message}"
  let source ←
    match SpecAMQP.Client.BrokerProfile.BrokerProfile.renderAddress
        profile address .source with
    | .ok rendered => pure rendered
    | .error err => failSetup s!"AD2 Service Bus source render failed: {err.message}"
  require (target == "b1-topic")
    s!"AD2 Service Bus target render is {target}, expected b1-topic"
  require (source == "b1-topic/subscriptions/b1-sub")
    s!"AD2 Service Bus source render is {source}, expected \
      b1-topic/subscriptions/b1-sub"
  require (target != source) "AD2 rendered sender target and receiver source are not distinct"
  let configured := ExpectedAddressing.mk
    "sb-b1.servicebus.example"
    none (some target) (some source) none
  let opts := clientOptions clock configured.openHostname
    configured.senderSource configured.senderTarget
    configured.receiverSource configured.receiverTarget
  let client ← connectClient e port opts "AD2 connect"
  let reports ← collectHandshakes p 1
  match reports with
  | [report] => validateConn "AD2" configured report
  | _ => failAssert s!"AD2 expected one peer connection report, got {reports.length}"
  closeClient client "AD2"

/-! ## AD3 — RabbitMQ raw vhost hostname and rendered queue paths reach the wire -/

private def scenarioAD3 (e : Exec) (p : Peer) : EA Unit := do
  let port ← peerPort p
  let clock ← newClock
  let profile : SpecAMQP.Client.Profile.RabbitMQ.Profile := {}
  let targetAddress : SpecAMQP.Client.BrokerProfile.Address :=
    { segments := ["queues", "b1 queue"] }
  let sourceAddress : SpecAMQP.Client.BrokerProfile.Address :=
    { segments := ["queues", "b1 queue/in"] }
  let target ←
    match SpecAMQP.Client.BrokerProfile.BrokerProfile.renderAddress
        profile targetAddress .target with
    | .ok rendered => pure rendered
    | .error err => failSetup s!"AD3 RabbitMQ target render failed: {err.message}"
  let source ←
    match SpecAMQP.Client.BrokerProfile.BrokerProfile.renderAddress
        profile sourceAddress .source with
    | .ok rendered => pure rendered
    | .error err => failSetup s!"AD3 RabbitMQ source render failed: {err.message}"
  require (target == "/queues/b1%20queue")
    s!"AD3 RabbitMQ target render is {target}, expected /queues/b1%20queue"
  require (source == "/queues/b1%20queue%2Fin")
    s!"AD3 RabbitMQ source render is {source}, expected /queues/b1%20queue%2Fin"
  require (target != source) "AD3 rendered sender target and receiver source are not distinct"
  let configured := ExpectedAddressing.mk
    "vhost:b1-vhost"
    none (some target) (some source) none
  let opts := clientOptions clock configured.openHostname
    configured.senderSource configured.senderTarget
    configured.receiverSource configured.receiverTarget
  let client ← connectClient e port opts "AD3 connect"
  let reports ← collectHandshakes p 1
  match reports with
  | [report] => validateConn "AD3" configured report
  | _ => failAssert s!"AD3 expected one peer connection report, got {reports.length}"
  closeClient client "AD3"

/-! ## AD4 — supervisor passes addressing through initial and replacement epochs -/

private def scenarioAD4 (e : Exec) (p : Peer) : EA Unit := do
  let port ← peerPort p
  let hc ← ioA Runtime.HarnessClock.new
  let configured := ExpectedAddressing.mk
    "sup-b1.example"
    (some "sup-sender-src.b1.example")
    (some "sup-sender-tgt.b1.example")
    (some "sup-receiver-src.b1.example")
    (some "sup-receiver-tgt.b1.example")
  let opts : SOptions :=
    { clock := hc
      caFile := some "../channel/fixtures/trusted-ca.pem"
      openHostname := some configured.openHostname
      senderSource := configured.senderSource
      senderTarget := configured.senderTarget
      receiverSource := configured.receiverSource
      receiverTarget := configured.receiverTarget }
  let supervisor ←
    match ← captureSup
        (AmqpLeanIn.Supervisor.connect e (Runtime.loopback port.toUInt16)
          "localhost" opts) with
    | .ok s => pure s
    | .error err => failSetup s!"AD4 Supervisor.connect failed: {repr err}"
  let epoch1 ← collectHandshakes p 1
  match epoch1 with
  | [report] => validateConn "AD4 epoch 1" configured report
  | _ => failAssert s!"AD4 expected one epoch-1 peer report, got {epoch1.length}"
  pSendLine p "RESET"
  expectPeerExact p "RESET_DONE"
  let pending ← waitPending hc (fun n => n >= 1) "AD4 supervisor retry timer"
  require (pending >= 1)
    s!"AD4 expected an armed supervisor retry timer, pending={pending}"
  advanceClock hc
  let epoch2 ← collectHandshakes p 1
  match epoch2 with
  | [report] =>
      validateConn "AD4 epoch 2" configured report
      match epoch1 with
      | [first] =>
          require (first.conn != report.conn)
            s!"AD4 replacement epoch reused peer connection {report.conn}"
      | _ => pure ()
  | _ => failAssert s!"AD4 expected one epoch-2 peer report, got {epoch2.length}"
  match ← captureSup (AmqpLeanIn.Supervisor.close supervisor) with
  | .ok _ => pure ()
  | .error err => failAssert s!"AD4 Supervisor.close returned {repr err}"

/-! ## AD5 — host carries per-source addressing for two distinct sources -/

private def sourceLedgersEmpty (row : HAccountingRow) : Bool :=
  row.accounting.settled.isEmpty &&
    row.accounting.outstanding.isEmpty &&
    row.accounting.receivedUnsettled.isEmpty &&
    row.accounting.linkDetached.isEmpty

private def scenarioAD5 (e : Exec) (p : Peer) : EA Unit := do
  let port ← peerPort p
  let clockA ← ioA Runtime.HarnessClock.new
  let clockB ← ioA Runtime.HarnessClock.new
  let expectedA := ExpectedAddressing.mk
    "host-a.b1.example"
    (some "a-sender-src.b1.example")
    (some "a-sender-tgt.b1.example")
    (some "a-receiver-src.b1.example")
    (some "a-receiver-tgt.b1.example")
  let expectedB := ExpectedAddressing.mk
    "host-b.b1.example"
    (some "b-sender-src.b1.example")
    (some "b-sender-tgt.b1.example")
    (some "b-receiver-src.b1.example")
    (some "b-receiver-tgt.b1.example")
  require (expectedA.openHostname != expectedB.openHostname &&
      expectedA.senderSource != expectedB.senderSource &&
      expectedA.senderTarget != expectedB.senderTarget &&
      expectedA.receiverSource != expectedB.receiverSource &&
      expectedA.receiverTarget != expectedB.receiverTarget)
    "AD5 source A and source B configured tuples are not distinct"
  let sourceA : SvcSource :=
    { name := "A", host := "localhost", port := port.toUInt16,
      clock := clockA, handler := fun _ => pure (),
      openHostname := some expectedA.openHostname,
      senderSource := expectedA.senderSource,
      senderTarget := expectedA.senderTarget,
      receiverSource := expectedA.receiverSource,
      receiverTarget := expectedA.receiverTarget }
  let sourceB : SvcSource :=
    { name := "B", host := "localhost", port := port.toUInt16,
      clock := clockB, handler := fun _ => pure (),
      openHostname := some expectedB.openHostname,
      senderSource := expectedB.senderSource,
      senderTarget := expectedB.senderTarget,
      receiverSource := expectedB.receiverSource,
      receiverTarget := expectedB.receiverTarget }
  let opts : SvcOptions :=
    { caFile := some "../channel/fixtures/trusted-ca.pem" }
  let host ← expectHostOk
    (← captureHost (AmqpLeanIn.Host.start [sourceA, sourceB] opts))
    "AD5 Host.start"
  let reports ← collectHandshakes p 2
  require (reports.length == 2)
    s!"AD5 expected two peer connection reports, got {reports.length}"
  let rows ← expectHostOk
    (← captureHost (AmqpLeanIn.Host.accounting host))
    "AD5 Host.accounting"
  match rows with
  | [rowA, rowB] =>
      require (rowA.source == "A" && rowB.source == "B")
        s!"AD5 accounting row names differ: {repr ([rowA.source, rowB.source])}"
      require (sourceLedgersEmpty rowA && sourceLedgersEmpty rowB)
        s!"AD5 accounting ledgers are not empty: {repr ([rowA.accounting, rowB.accounting])}"
  | _ => failAssert s!"AD5 expected rows A then B, got {repr (rows.map (fun r => r.source))}"
  match reports with
  | [first, second] =>
      let firstA := connMatches expectedA first
      let firstB := connMatches expectedB first
      let secondA := connMatches expectedA second
      let secondB := connMatches expectedB second
      if firstA && secondB then
        validateConn "AD5 source A" expectedA first
        validateConn "AD5 source B" expectedB second
      else if firstB && secondA then
        validateConn "AD5 source B" expectedB first
        validateConn "AD5 source A" expectedA second
      else
        failAssert s!"AD5 peer connections do not pair with source A and source B \
          configured tuples: conn {first.conn} hostname {first.opened.hostname}, conn \
          {second.conn} hostname {second.opened.hostname}"
  | _ => failAssert s!"AD5 expected two peer connection reports"
  match ← captureHost (AmqpLeanIn.Host.close host) with
  | .ok closeRows =>
      require (closeRows.map (fun r => r.source) == ["A", "B"])
        s!"AD5 Host.close rows are {repr (closeRows.map (fun r => r.source))}, expected \
          [\"A\", \"B\"]"
  | .error err => failAssert s!"AD5 Host.close returned {repr err}"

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

private def runScenario (mode : String) (scenario : Exec → Peer → EA Unit) : IO Unit :=
  withPeerMode mode fun peer => do
    let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
    match ← runProgramOn e (scenario e peer) with
    | .ok () => pure ()
    | .error err => throw err

end AddressingContract

open AddressingContract

public def main (args : List String) : IO UInt32 := do
  let id := match args with
    | [id] => id
    | _ => ""
  let runOne (id : String) : IO Unit :=
    match id with
    | "AD1" => runScenario "addressing" scenarioAD1
    | "AD2" => runScenario "addressing" scenarioAD2
    | "AD3" => runScenario "addressing" scenarioAD3
    | "AD4" => runScenario "reconnect" scenarioAD4
    | "AD5" => runScenario "host" scenarioAD5
    | _ => throw (IO.userError s!"SETUP: unknown scenario '{id}'")
  let status ←
    try
      if id.isEmpty then
        throw (IO.userError "SETUP: usage: amqp-leanin-addressing-contract AD1|AD2|AD3|AD4|AD5")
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
