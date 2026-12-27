import LeanIn
import LeanIn.Runtime.Net
import LeanIn.Runtime.Clock
import Tls
import AmqpLeanIn.Channel
import AmqpLeanIn.Error
import AmqpLeanIn.Client
import AmqpLeanIn.Auth
import AmqpLeanIn.Supervisor
import AmqpLeanIn.Service
import AmqpLeanIn.Host
import Client.Message
import Client.BrokerProfile
import Client.Profile.ServiceBus
import Generated.Oasis.Types
import Spec.Codec

/-!
# Sender-only behavior-contract driver

Compiled caller for the sender-only contracts SE1–SE3. The scenario identifier
is the single command-line argument. Exit status 0 means the scenario's own
assertions hold, 1 means its own assertion failed, and 2 means a setup failure
that never reached the assertion.

Every scenario drives a public `AmqpLeanIn.Client`, `AmqpLeanIn.Supervisor`,
`AmqpLeanIn.Service`, or `AmqpLeanIn.Host` boundary and the independent
loopback peer `peer.py`. Payloads, fixtures, and peer report lines are fixed
here and in `peer.py`. No assertion reads elapsed host time; `HarnessClock`
supplies virtual time for the supervisor retry deadline, and peer-line and
socket watchdogs bound setup and liveness only.
-/

open LeanIn
open AmqpLeanIn

namespace SenderContract

private abbrev Exec := LeanIn.Sched.Executor LeanIn.Task.Item 256

private abbrev ClientHandle := AmqpLeanIn.Client.Client
private abbrev ClientError := AmqpLeanIn.Client.Error
private abbrev COptions := AmqpLeanIn.Client.Options
private abbrev CMessage := AmqpLeanIn.Client.Message

private abbrev SSupervisor := AmqpLeanIn.Supervisor.Supervisor
private abbrev SError := AmqpLeanIn.Supervisor.Error
private abbrev SOptions := AmqpLeanIn.Supervisor.Options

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

/-! ## Fixed synthetic fixtures and message helpers -/

private def se1MessageId : String := "b6-message-0001"
private def se1ContentType : String := "application/json"
private def se1BodyText : String := "{\"b6\":\"synthetic\"}"
private def se1OpenHostname : String := "b6-synthetic-host.example"
private def se1SenderTarget : String := "b6-synthetic-entity"
private def se1ControlHostname : String := "b6-control-host.example"

private def se2BodyText : String := "b6-synthetic-se2"
private def se2Payload : ByteArray :=
  ByteArray.mk (se2BodyText.toUTF8.data.toList.toArray)

private def se3HostA : String := "b6-source-a.example"
private def se3TargetA : String := "b6-entity-a"
private def se3HostB : String := "b6-source-b.example"
private def se3TargetB : String := "b6-entity-b"

private def descriptorCode (typeName : String) : Nat :=
  match SpecAMQP.Generated.Oasis.descriptorOf typeName with
  | some d => d.domain * 2 ^ 32 + d.code
  | none => 0

private def sectionOf (typeName : String)
    (body : SpecAMQP.Spec.Codec.Value) : SpecAMQP.Spec.Codec.Value :=
  match SpecAMQP.Generated.Oasis.descriptorOf typeName with
  | some descriptor =>
      .described (.ulong (descriptor.domain * 2 ^ 32 + descriptor.code)) body
  | none => .described (.ulong 0) body

private def payloadOf (text : String) : ByteArray :=
  ByteArray.mk (text.toUTF8.data.toList.toArray)

private def se1Payload : ByteArray := payloadOf se1BodyText

private def dataMessage (payload : ByteArray) : CMessage :=
  { sections :=
      [ sectionOf "data" (.binary payload.data) ] }

private def se1Message : CMessage :=
  { sections :=
      [ sectionOf "properties" (.list [
          .string se1MessageId, .null, .null, .null, .null, .null,
          .symbol se1ContentType ]),
        sectionOf "application-properties" (.map [
          (.string "str-key", .string "synthetic-string"),
          (.string "u32-key", .uint 7),
          (.string "bool-key", .boolean true) ]),
        sectionOf "data" (.binary se1Payload.data) ] }

private def se2Message : CMessage := dataMessage se2Payload

private def outcomeMarker (typeName : String) : String :=
  s!"described:{descriptorCode typeName}:list:0"

private def be32Tag (n : Nat) : ByteArray :=
  ByteArray.mk #[
    UInt8.ofNat ((n / 2 ^ 24) % 256),
    UInt8.ofNat ((n / 2 ^ 16) % 256),
    UInt8.ofNat ((n / 2 ^ 8) % 256),
    UInt8.ofNat (n % 256)]

/-! ## Byte, token, and line helpers -/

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

private def strValueToken (s : String) : String :=
  "str." ++ toHex s.toUTF8

private def symValueToken (s : String) : String :=
  "sym." ++ toHex s.toUTF8

private def uintValueToken (n : Nat) : String :=
  "int." ++ toString n

private def boolValueToken (b : Bool) : String :=
  if b then "bool.true" else "bool.false"

private def compositeToken (typeName : String) (address : String) : String :=
  s!"described.int.{descriptorCode typeName}(list.1[{strValueToken address}])"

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

/-! ## Parsed peer reports -/

private structure OpenReport where
  conn : Nat
  container : String
  hostname : String
deriving Repr

private structure AttachReport where
  conn : Nat
  name : String
  handle : Nat
  role : String
  source : String
  target : String
deriving Repr

private structure FlowReport where
  conn : Nat
  handle : Nat
  deliveryCount : Nat
  linkCredit : Nat
  drain : String
deriving Repr

private structure OutboundReport where
  conn : Nat
  id : Nat
  tag : ByteArray
  format : Nat
  sections : Nat
  sectionTypes : String
  messageId : String
  contentType : String
  app : List (String × String)
  dataCount : Nat
  data : ByteArray

private def parseOpenLine (line : String) : Option OpenReport := do
  let kvs := kvsAfter "OPEN" line
  let connS ← kv? kvs "conn"
  let conn ← connS.toNat?
  let container ← kv? kvs "container-id"
  let hostname ← kv? kvs "hostname"
  pure { conn := conn, container := container, hostname := hostname }

private def parseAttachLine (line : String) : Option AttachReport := do
  let kvs := kvsAfter "ATTACH" line
  let connS ← kv? kvs "conn"
  let conn ← connS.toNat?
  let name ← kv? kvs "name"
  let handleS ← kv? kvs "handle"
  let handle ← handleS.toNat?
  let role ← kv? kvs "role"
  let source ← kv? kvs "source"
  let target ← kv? kvs "target"
  pure { conn := conn, name := name, handle := handle, role := role,
         source := source, target := target }

private def parseFlowLine (line : String) : Option FlowReport := do
  let kvs := kvsAfter "CLIENT_FLOW" line
  let connS ← kv? kvs "conn"
  let conn ← connS.toNat?
  let handleS ← kv? kvs "handle"
  let handle ← handleS.toNat?
  let dcS ← kv? kvs "delivery-count"
  let deliveryCount ← dcS.toNat?
  let lcS ← kv? kvs "link-credit"
  let linkCredit ← lcS.toNat?
  let drain ← kv? kvs "drain"
  pure { conn := conn, handle := handle, deliveryCount := deliveryCount,
         linkCredit := linkCredit, drain := drain }

private def parseAppToken : String → Option (List (String × String))
  | "none" => some []
  | token =>
      let rec go : List String → Option (List (String × String))
        | [] => some []
        | part :: rest => do
            let pair ← match part.splitOn ":" with
              | [k, v] => some (k, v)
              | _ => none
            let tail ← go rest
            pure (pair :: tail)
      go (token.splitOn "|")

private def parseOutboundLine (line : String) : Option OutboundReport := do
  let kvs := kvsAfter "OUTBOUND" line
  let connS ← kv? kvs "conn"
  let conn ← connS.toNat?
  let idS ← kv? kvs "id"
  let id ← idS.toNat?
  let tagS ← kv? kvs "tag"
  let tag ← hexDecode tagS
  let fmtS ← kv? kvs "format"
  let format ← fmtS.toNat?
  let secS ← kv? kvs "sections"
  let sections ← secS.toNat?
  let sectionTypes ← kv? kvs "section-types"
  let messageId ← kv? kvs "message-id"
  let contentType ← kv? kvs "content-type"
  let appS ← kv? kvs "app"
  let app ← parseAppToken appS
  let dcS ← kv? kvs "data-count"
  let dataCount ← dcS.toNat?
  let dataS ← kv? kvs "data"
  let data ← hexDecode dataS
  pure { conn := conn, id := id, tag := tag, format := format,
         sections := sections, sectionTypes := sectionTypes,
         messageId := messageId, contentType := contentType, app := app,
         dataCount := dataCount, data := data }

private def malformedOutbound (line : String) : EA OutboundReport := do
  match parseOutboundLine line with
  | some report => pure report
  | none =>
      if containsSub line "parse-fail" || containsSub line "data=invalid" then
        failAssert s!"outbound message sections are not parseable: {line.take 260}"
      else
        failSetup s!"malformed OUTBOUND peer line: {line.take 260}"

private def saslLength? (kvs : List (String × String)) : Option Nat :=
  match kv? kvs "len" with
  | some lenS => lenS.toNat?
  | none => none

private def parseDispSentLine (line : String) : Option (Nat × String × String × String × String × String) := do
  let kvs := kvsAfter "DISPOSITION_SENT" line
  let connS ← kv? kvs "conn"
  let conn ← connS.toNat?
  let role ← kv? kvs "role"
  let first ← kv? kvs "first"
  let last ← kv? kvs "last"
  let settled ← kv? kvs "settled"
  let state ← kv? kvs "state"
  pure (conn, role, first, last, settled, state)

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
    s!"expected peer line '{expected}', got '{line.take 240}'"

private def expectPeerPrefix (p : Peer) (pre : String) (what : String) : EA String := do
  let line ← peerLine p what
  if line.startsWith pre then pure line
  else failAssert s!"{what}: expected peer line starting '{pre}', got '{line.take 240}'"

private partial def collectPeerLinesGo (p : Peer) (acc : List String)
    (pred : List String → Bool) (what : String) : EA (List String) := do
  if pred acc then pure acc
  else do
    let line ← peerLine p what
    collectPeerLinesGo p (acc ++ [line]) pred what

private def countPrefix (pre : String) (lines : List String) : Nat :=
  (lines.filter (fun line => line.startsWith pre)).length

/-! ## Harness-clock helpers -/

private def clockNow (hc : Runtime.HarnessClock) : EA Nat :=
  ioA (Runtime.HarnessClock.now hc)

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

private partial def awaitWithinIO {α : Type} (cell : LeanIn.Task.Join α)
    (ms : Nat) (what : String) : IO α := do
  let deadline ← pure ((← IO.monoNanosNow) + ms * 1000000)
  let rec go : IO α := do
    match ← LeanIn.Task.Join.value? cell with
    | some v => pure v
    | none =>
        let now ← IO.monoNanosNow
        if now >= deadline then
          throw (IO.userError s!"SETUP: timed out waiting for {what} within the host watchdog")
        else do
          IO.sleep 2
          go
  go

private def advanceClock (hc : Runtime.HarnessClock) : EA Unit := do
  let moved ← ioA (Runtime.HarnessClock.advance hc)
  requireSetup moved "HarnessClock.advance found no pending deadline"

private def requireNow (hc : Runtime.HarnessClock) (expected : Nat)
    (what : String) : EA Unit := do
  let now ← clockNow hc
  require (now == expected)
    s!"{what}: expected HarnessClock.now == {expected}, got {now}"

/-! ## Client, supervisor, and host helpers -/

private def newClientClock : EA Runtime.Clock :=
  ioA (do
    let hc ← Runtime.HarnessClock.new
    pure (Runtime.HarnessClock.clock hc))

private def clientOptions (clock : Runtime.Clock)
    (sasl : Option AmqpLeanIn.Client.SaslHandler) (senderOnly : Bool)
    (hostname : String) (senderTarget : Option String) : COptions :=
  { clock := clock
    caFile := some "../channel/fixtures/trusted-ca.pem"
    sasl := sasl
    senderOnly := senderOnly
    openHostname := some hostname
    senderTarget := senderTarget }

private def connectClient (e : Exec) (port : Nat) (opts : COptions)
    (what : String) : EA ClientHandle := do
  let res ← capture
    (AmqpLeanIn.Client.connect e (Runtime.loopback port.toUInt16) "localhost" opts)
  match res with
  | .ok client => pure client
  | .error err => failAssert s!"{what} returned {repr err}"

private def closeClient (client : ClientHandle) (what : String) : EA Unit := do
  match ← capture (AmqpLeanIn.Client.close client) with
  | .ok _ => pure ()
  | .error err => failAssert s!"{what} returned {repr err}"

private def connectSupervisor (e : Exec) (port : Nat) (opts : SOptions)
    (what : String) : EA SSupervisor := do
  match ← captureSup
      (AmqpLeanIn.Supervisor.connect e (Runtime.loopback port.toUInt16)
        "localhost" opts) with
  | .ok supervisor => pure supervisor
  | .error err => failAssert s!"{what} returned {repr err}"

private def closeSupervisor (supervisor : SSupervisor) (what : String) : EA Unit := do
  match ← captureSup (AmqpLeanIn.Supervisor.close supervisor) with
  | .ok _ => pure ()
  | .error err => failAssert s!"{what} returned {repr err}"

private def expectDispositionSent (p : Peer) (conn id : Nat) (what : String) : EA Unit := do
  let line ← expectPeerPrefix p s!"DISPOSITION_SENT conn={conn} " what
  match parseDispSentLine line with
  | some (lineConn, role, first, last, settled, state) =>
      require (lineConn == conn && role == "receiver" &&
          first == toString id && last == toString id &&
          settled == "true" && state == outcomeMarker "accepted")
        s!"{what}: peer disposition differs for delivery {id}: {line}"
  | none => failSetup s!"{what}: malformed DISPOSITION_SENT line: {line}"

private def sourceLedgersEmpty (row : HAccountingRow) : Bool :=
  row.accounting.settled.isEmpty &&
    row.accounting.outstanding.isEmpty &&
    row.accounting.receivedUnsettled.isEmpty &&
    row.accounting.linkDetached.isEmpty

private def expectHostResult {α : Type} (res : Except HError α)
    (what : String) : EA α :=
  match res with
  | .ok value => pure value
  | .error err => failAssert s!"{what} returned {repr err}"

/-! ## SE1 — Sender-only Client Service Bus-profile loopback -/

private def se1ExpectedApp : List (String × String) :=
  [ (strValueToken "str-key", strValueToken "synthetic-string"),
    (strValueToken "u32-key", uintValueToken 7),
    (strValueToken "bool-key", boolValueToken true) ]

private def appEntriesMatch (expected actual : List (String × String)) : Bool :=
  expected.length == actual.length &&
    expected.all (fun pair =>
      actual.find? (fun entry => entry.1 == pair.1) == some pair) &&
    actual.all (fun pair =>
      expected.find? (fun entry => entry.1 == pair.1) == some pair)

private def expectSe1SenderAttach (p : Peer) : EA Unit := do
  let line ← expectPeerPrefix p "ATTACH conn=1 " "SE1 sender-only attach"
  let attach ← optionSetup (parseAttachLine line) s!"SE1 malformed ATTACH line: {line}"
  require (attach.conn == 1 && attach.name == strValueToken "send" &&
      attach.role == "false")
    s!"SE1 sender-only connection attach is not the sender link \"send\" with sender role: {line}"
  require (attach.target == compositeToken "target" se1SenderTarget)
    s!"SE1 sender-only attach target differs from configured entity {se1SenderTarget}: {line}"

private def checkSe1Outbound (line : String) : EA OutboundReport := do
  let out ← malformedOutbound line
  require (out.conn == 1) s!"SE1 outbound conn {out.conn} differs from 1"
  require (out.tag == be32Tag out.id)
    s!"SE1 outbound tag differs from the big-endian encoding of delivery id {out.id}"
  require (out.format == 0)
    s!"SE1 outbound message format is {out.format}, expected 0"
  require (out.sections == 3)
    s!"SE1 outbound carries {out.sections} section(s), expected 3"
  require (out.sectionTypes == "properties,application-properties,data")
    s!"SE1 outbound section types are '{out.sectionTypes}', expected properties,application-properties,data"
  require (out.messageId == strValueToken se1MessageId)
    s!"SE1 outbound message-id token is '{out.messageId}', expected the string token for {se1MessageId}"
  require (out.contentType == symValueToken se1ContentType)
    s!"SE1 outbound content-type token is '{out.contentType}', expected the symbol token for {se1ContentType}"
  require (appEntriesMatch se1ExpectedApp out.app)
    s!"SE1 outbound application-properties differ: got {repr out.app}, expected {repr se1ExpectedApp}"
  require (out.dataCount == 1)
    s!"SE1 outbound carries {out.dataCount} data section(s), expected 1"
  require (out.data == se1Payload)
    s!"SE1 outbound data body differs from the configured UTF-8 payload"
  pure out

private def scenarioSE1 (e : Exec) (p : Peer) : EA Unit := do
  let port ← peerPort p
  let clock ← newClientClock
  let sasl := some (AmqpLeanIn.Auth.handlerWith
    SpecAMQP.Client.Profile.ServiceBus.serviceBus)
  let opts := clientOptions clock sasl true se1OpenHostname (some se1SenderTarget)
  let client ← connectClient e port opts "SE1 sender-only connect"

  let mechLine ← expectPeerPrefix p "MECHANISMS conn=1 " "SE1 mechanisms"
  let mechKvs := kvsAfter "MECHANISMS" mechLine
  require (kv? mechKvs "list" == some "MSSBCBS,PLAIN,ANONYMOUS,EXTERNAL")
    s!"SE1 peer mechanism offer differs from the Service Bus list: {mechLine}"

  let saslLine ← expectPeerPrefix p "SASL_INIT conn=1 " "SE1 SASL_INIT"
  let saslKvs := kvsAfter "SASL_INIT" saslLine
  require (kv? saslKvs "mechanism" == some "PLAIN")
    s!"SE1 SASL mechanism is not PLAIN: {saslLine}"
  let saslLen ← optionSetup (saslLength? saslKvs)
    s!"SE1 malformed SASL_INIT length: {saslLine}"
  require (saslLen > 0)
    s!"SE1 SASL_INIT reports no response octets: {saslLine}"
  require (!containsSub saslLine "B6-SYNTHETIC")
    s!"SE1 peer SASL_INIT report renders a synthetic credential value: {saslLine}"
  expectPeerExact p "AUTH_ACCEPTED conn=1"

  let openLine ← expectPeerPrefix p "OPEN conn=1 " "SE1 open"
  let openReport ← optionSetup (parseOpenLine openLine)
    s!"SE1 malformed OPEN line: {openLine}"
  require (openReport.conn == 1 &&
      openReport.container == strValueToken "amqp-leanin-client")
    s!"SE1 open container-id differs from amqp-leanin-client: {openLine}"
  require (openReport.hostname == strValueToken se1OpenHostname &&
      openReport.hostname != "null" && openReport.hostname != "absent")
    s!"SE1 open hostname differs from configured {se1OpenHostname}: {openLine}"

  expectSe1SenderAttach p
  let _ ← expectPeerPrefix p "CREDIT_SENT conn=1 " "SE1 peer sender credit"
  expectPeerExact p "CONNECT conn=1"

  match ← capture (AmqpLeanIn.Client.sendOutcome client se1Message) with
  | .ok outcome =>
      match outcome with
      | .sent => pure ()
      | other => failAssert s!"SE1 sendOutcome returned {repr other}, expected .sent"
  | .error err => failAssert s!"SE1 sendOutcome returned error {repr err}"

  let outLine ← expectPeerPrefix p "OUTBOUND conn=1 " "SE1 sender-only outbound"
  let out ← checkSe1Outbound outLine
  expectDispositionSent p 1 out.id "SE1 accepted disposition"

  closeClient client "SE1 sender-only close"
  let closedLine ← peerLine p "SE1 sender-only close"
  require (closedLine == "CLOSED conn=1")
    s!"SE1 sender-only connection emitted an unexpected frame before close (no receiver ATTACH and no client FLOW are allowed): '{closedLine.take 240}'"

  let controlClock ← newClientClock
  let controlOpts := clientOptions controlClock none false
    se1ControlHostname none
  let control ← connectClient e port controlOpts "SE1 default control connect"
  let controlOpenLine ← expectPeerPrefix p "OPEN conn=2 " "SE1 control open"
  let controlOpen ← optionSetup (parseOpenLine controlOpenLine)
    s!"SE1 malformed control OPEN line: {controlOpenLine}"
  require (controlOpen.conn == 2 &&
      controlOpen.container == strValueToken "amqp-leanin-client" &&
      controlOpen.hostname == strValueToken se1ControlHostname)
    s!"SE1 control open differs from the configured default connection: {controlOpenLine}"

  let sendAttachLine ← expectPeerPrefix p "ATTACH conn=2 " "SE1 control sender attach"
  let sendAttach ← optionSetup (parseAttachLine sendAttachLine)
    s!"SE1 malformed control sender ATTACH line: {sendAttachLine}"
  require (sendAttach.conn == 2 && sendAttach.name == strValueToken "send" &&
      sendAttach.role == "false")
    s!"SE1 default control connection lacks the sender ATTACH \"send\"/false: {sendAttachLine}"

  let recvAttachLine ← expectPeerPrefix p "ATTACH conn=2 " "SE1 control receiver attach"
  let recvAttach ← optionSetup (parseAttachLine recvAttachLine)
    s!"SE1 malformed control receiver ATTACH line: {recvAttachLine}"
  require (recvAttach.conn == 2 && recvAttach.name == strValueToken "receive" &&
      recvAttach.role == "true")
    s!"SE1 default control connection lacks the receiver ATTACH \"receive\"/true: {recvAttachLine}"

  let _ ← expectPeerPrefix p "CREDIT_SENT conn=2 " "SE1 control peer sender credit"
  expectPeerExact p "CONNECT conn=2"

  let flowLine ← expectPeerPrefix p "CLIENT_FLOW conn=2 " "SE1 control receiver credit Flow"
  let flow ← optionSetup (parseFlowLine flowLine)
    s!"SE1 malformed control CLIENT_FLOW line: {flowLine}"
  require (flow.conn == 2 && flow.handle == recvAttach.handle &&
      flow.linkCredit == 8 && flow.drain != "true")
    s!"SE1 default control receiver credit Flow differs from handle {recvAttach.handle} with default credit 8: {flowLine}"

  closeClient control "SE1 default control close"
  let controlClosed ← peerLine p "SE1 control close"
  require (controlClosed == "CLOSED conn=2")
    s!"SE1 default control connection emitted an unexpected frame before close: '{controlClosed.take 240}'"

/-! ## SE2 — Sender-only Supervisor reconnect and default control -/

private def expectSe2SenderEpoch (p : Peer) (conn : Nat) (what : String) : EA Unit := do
  let openLine ← expectPeerPrefix p s!"OPEN conn={conn} " s!"{what} open"
  let openReport ← optionSetup (parseOpenLine openLine)
    s!"SE2 malformed epoch OPEN line: {openLine}"
  require (openReport.conn == conn)
    s!"SE2 epoch open conn differs: {openLine}"
  let attachLine ← expectPeerPrefix p s!"ATTACH conn={conn} " s!"{what} sender attach"
  let attach ← optionSetup (parseAttachLine attachLine)
    s!"SE2 malformed epoch ATTACH line: {attachLine}"
  require (attach.conn == conn && attach.name == strValueToken "send" &&
      attach.role == "false")
    s!"{what}: sender-only epoch attach is not the sender link \"send\" with sender role: {attachLine}"
  let _ ← expectPeerPrefix p s!"CREDIT_SENT conn={conn} " s!"{what} peer credit"
  expectPeerExact p s!"CONNECT conn={conn}"

private def scenarioSE2 (e : Exec) (p : Peer) : EA Unit := do
  let port ← peerPort p
  let hc ← ioA Runtime.HarnessClock.new
  let opts : SOptions :=
    { clock := hc
      caFile := some "../channel/fixtures/trusted-ca.pem"
      senderOnly := true }
  let supervisor ← connectSupervisor e port opts "SE2 sender-only supervisor connect"
  expectSe2SenderEpoch p 1 "SE2 epoch 1"

  pSendLine p "RESET"
  let resetLine ← peerLine p "SE2 RESET_DONE"
  require (resetLine == "RESET_DONE conn=1")
    s!"SE2 expected RESET_DONE conn=1 after dropping epoch 1, got '{resetLine.take 200}'"

  let pending ← waitPending hc (fun n => n >= 1) "SE2 supervisor retry timer"
  require (pending >= 1)
    s!"SE2 expected an armed retry timer after the drop, pending={pending}"
  requireNow hc 0 "SE2 before retry advance"
  let hSend ← LeanIn.Task.MonadAsync.spawn
    (captureSup (AmqpLeanIn.Supervisor.sendOutcome supervisor se2Message))
  advanceClock hc
  requireNow hc 100000000 "SE2 at retry deadline"
  let sendCell ← ioTask (awaitWithinIO hSend.cell 10000 "SE2 sendOutcome resolution")
  match sendCell with
  | .error ioErr =>
      failSetup s!"SE2 sendOutcome task failed: {toString ioErr}"
  | .ok sendRes =>
      match sendRes with
      | .error err => failAssert s!"SE2 sendOutcome returned error {repr err}"
      | .ok outcome =>
          match outcome with
          | .sent => pure ()
          | other => failAssert s!"SE2 sendOutcome returned {repr other}, expected .sent"

  expectSe2SenderEpoch p 2 "SE2 replacement epoch"
  let outLine ← expectPeerPrefix p "OUTBOUND conn=2 " "SE2 replacement outbound"
  let out ← malformedOutbound outLine
  require (out.conn == 2)
    s!"SE2 outbound conn differs: {outLine}"
  require (out.tag == be32Tag out.id)
    s!"SE2 outbound tag differs from the big-endian encoding of delivery id {out.id}"
  require (out.format == 0)
    s!"SE2 outbound message format is {out.format}, expected 0"
  require (out.sections == 1 && out.sectionTypes == "data")
    s!"SE2 outbound carries sections '{out.sectionTypes}' ({out.sections}), expected one data section"
  require (out.dataCount == 1 && out.data == se2Payload)
    s!"SE2 outbound data body differs from the configured payload: {outLine}"
  expectDispositionSent p 2 out.id "SE2 replacement accepted disposition"

  closeSupervisor supervisor "SE2 sender-only close"
  let closedLine ← peerLine p "SE2 sender-only close"
  require (closedLine == "CLOSED conn=2")
    s!"SE2 sender-only epoch emitted an unexpected frame before close (no receiver ATTACH and no client FLOW are allowed): '{closedLine.take 240}'"

  let controlClock ← ioA Runtime.HarnessClock.new
  let controlOpts : SOptions :=
    { clock := controlClock
      caFile := some "../channel/fixtures/trusted-ca.pem" }
  let control ← connectSupervisor e port controlOpts "SE2 default control supervisor connect"
  let controlOpenLine ← expectPeerPrefix p "OPEN conn=3 " "SE2 control open"
  let controlOpen ← optionSetup (parseOpenLine controlOpenLine)
    s!"SE2 malformed control OPEN line: {controlOpenLine}"
  require (controlOpen.conn == 3)
    s!"SE2 control open conn differs: {controlOpenLine}"

  let sendAttachLine ← expectPeerPrefix p "ATTACH conn=3 " "SE2 control sender attach"
  let sendAttach ← optionSetup (parseAttachLine sendAttachLine)
    s!"SE2 malformed control sender ATTACH line: {sendAttachLine}"
  require (sendAttach.conn == 3 && sendAttach.name == strValueToken "send" &&
      sendAttach.role == "false")
    s!"SE2 default control supervisor lacks the sender ATTACH \"send\"/false: {sendAttachLine}"
  let recvAttachLine ← expectPeerPrefix p "ATTACH conn=3 " "SE2 control receiver attach"
  let recvAttach ← optionSetup (parseAttachLine recvAttachLine)
    s!"SE2 malformed control receiver ATTACH line: {recvAttachLine}"
  require (recvAttach.conn == 3 && recvAttach.name == strValueToken "receive" &&
      recvAttach.role == "true")
    s!"SE2 default control supervisor lacks the receiver ATTACH \"receive\"/true: {recvAttachLine}"
  let _ ← expectPeerPrefix p "CREDIT_SENT conn=3 " "SE2 control peer sender credit"
  expectPeerExact p "CONNECT conn=3"

  let flowLine ← expectPeerPrefix p "CLIENT_FLOW conn=3 " "SE2 control receiver credit Flow"
  let flow ← optionSetup (parseFlowLine flowLine)
    s!"SE2 malformed control CLIENT_FLOW line: {flowLine}"
  require (flow.conn == 3 && flow.handle == recvAttach.handle &&
      flow.linkCredit == 8 && flow.drain != "true")
    s!"SE2 default control receiver credit Flow differs from handle {recvAttach.handle} with default credit 8: {flowLine}"

  closeSupervisor control "SE2 default control close"
  let controlClosed ← peerLine p "SE2 control close"
  require (controlClosed == "CLOSED conn=3")
    s!"SE2 default control connection emitted an unexpected frame before close: '{controlClosed.take 240}'"

/-! ## SE3 — Sender-only Host/Service source with accounting, drain, close -/

private def openConnFor (lines : List String) (hostname : String) : Option Nat :=
  let token := strValueToken hostname
  ((lines.filterMap parseOpenLine).find?
    (fun report => report.hostname == token)).map (fun report => report.conn)

private def attachReportsFor (lines : List String) (conn : Nat) : List AttachReport :=
  ((lines.filter (fun line => line.startsWith "ATTACH ")).filterMap parseAttachLine).filter
    (fun report => report.conn == conn)

private def flowReportsFor (lines : List String) (conn : Nat) : List FlowReport :=
  ((lines.filter (fun line => line.startsWith "CLIENT_FLOW ")).filterMap parseFlowLine).filter
    (fun report => report.conn == conn)

private def scenarioSE3 (e : Exec) (p : Peer) : EA Unit := do
  let port ← peerPort p
  let clockA ← ioA Runtime.HarnessClock.new
  let clockB ← ioA Runtime.HarnessClock.new
  let sourceA : SvcSource :=
    { name := "A", host := "localhost", port := port.toUInt16,
      clock := clockA, handler := fun _ => pure .accept,
      openHostname := some se3HostA,
      senderTarget := some se3TargetA }
  let sourceB : SvcSource :=
    { name := "B", host := "localhost", port := port.toUInt16,
      clock := clockB, handler := fun _ => pure .accept,
      openHostname := some se3HostB,
      senderTarget := some se3TargetB,
      senderOnly := true }
  let opts : SvcOptions :=
    { caFile := some "../channel/fixtures/trusted-ca.pem"
      concurrency := 1 }
  let host ← expectHostResult
    (← captureHost (AmqpLeanIn.Host.start [sourceA, sourceB] opts))
    "SE3 Host.start"

  let lines1 ← collectPeerLinesGo p []
    (fun lines => countPrefix "OPEN " lines >= 2 &&
      countPrefix "CONNECT " lines >= 2)
    "SE3 host handshakes"

  let connA ← match openConnFor lines1 se3HostA with
    | some conn => pure conn
    | none => failAssert s!"SE3 peer reported no OPEN hostname for source A {se3HostA}: {repr lines1}"
  let connB ← match openConnFor lines1 se3HostB with
    | some conn => pure conn
    | none => failAssert s!"SE3 peer reported no OPEN hostname for source B {se3HostB}: {repr lines1}"
  require (connA != connB)
    s!"SE3 paired connections for sources A and B are not distinct: {connA}"

  let rows ← expectHostResult
    (← captureHost (AmqpLeanIn.Host.accounting host))
    "SE3 Host.accounting"
  require (rows.map (fun row => row.source) == ["A", "B"])
    s!"SE3 Host.accounting rows are {repr (rows.map (fun row => row.source))}, expected [\"A\", \"B\"]"
  match rows with
  | [rowA, rowB] =>
      require (sourceLedgersEmpty rowA)
        s!"SE3 default source A has non-empty ledgers: {repr rowA.accounting}"
      require (sourceLedgersEmpty rowB)
        s!"SE3 sender-only source B has non-empty ledgers: {repr rowB.accounting}"
  | _ => failAssert s!"SE3 Host.accounting returned {rows.length} rows, expected A then B"

  match ← captureHost (AmqpLeanIn.Host.drain host) with
  | .ok drainOutcome =>
      match drainOutcome with
      | .settled => pure ()
      | .deadlineExpired names =>
          failAssert s!"SE3 Host.drain returned .deadlineExpired {repr names}, expected .settled"
  | .error err => failAssert s!"SE3 Host.drain returned {repr err}"

  let closeRows ← expectHostResult
    (← captureHost (AmqpLeanIn.Host.close host))
    "SE3 Host.close"
  require (closeRows.map (fun row => row.source) == ["A", "B"])
    s!"SE3 Host.close rows are {repr (closeRows.map (fun row => row.source))}, expected [\"A\", \"B\"]"

  let allLines ← collectPeerLinesGo p lines1
    (fun lines => lines.contains s!"CLOSED conn={connA}" &&
      lines.contains s!"CLOSED conn={connB}")
    "SE3 connection close"

  match attachReportsFor allLines connA with
  | [sendAttach, recvAttach] =>
      require (sendAttach.name == strValueToken "send" &&
          sendAttach.role == "false" &&
          sendAttach.target == compositeToken "target" se3TargetA)
        s!"SE3 default source A sender ATTACH differs: {repr sendAttach}"
      require (recvAttach.name == strValueToken "receive" &&
          recvAttach.role == "true")
        s!"SE3 default source A receiver ATTACH differs: {repr recvAttach}"
      let flowsA := flowReportsFor allLines connA
      require (!flowsA.isEmpty)
        s!"SE3 default source A peer reported no client receiver credit Flow"
      require (flowsA.any (fun flow => flow.handle == recvAttach.handle &&
          flow.linkCredit == 1 && flow.drain != "true"))
        s!"SE3 default source A lacks receiver credit Flow on handle {recvAttach.handle} with link-credit 1: {repr flowsA}"
      require (flowsA.all (fun flow => flow.handle == recvAttach.handle))
        s!"SE3 default source A client Flow names an unexpected handle: {repr flowsA}"
  | attaches =>
      failAssert s!"SE3 default source A expected both client ATTACH frames, got {attaches.length}: {repr attaches}"

  match attachReportsFor allLines connB with
  | [sendAttach] =>
      require (sendAttach.name == strValueToken "send" &&
          sendAttach.role == "false" &&
          sendAttach.target == compositeToken "target" se3TargetB)
        s!"SE3 sender-only source B ATTACH differs: {repr sendAttach}"
      let flowsB := flowReportsFor allLines connB
      require (flowsB.isEmpty)
        s!"SE3 sender-only source B emitted client FLOW frame(s): {repr flowsB}"
  | attaches =>
      failAssert s!"SE3 sender-only source B expected only the sender ATTACH, got {attaches.length}: {repr attaches}"

/-! ## Program driver and main dispatch -/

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

end SenderContract

open SenderContract

public def main (args : List String) : IO UInt32 := do
  let id := match args with
    | [id] => id
    | _ => ""
  let runOne (id : String) : IO Unit :=
    match id with
    | "SE1" => runScenario "se1" scenarioSE1
    | "SE2" => runScenario "se2" scenarioSE2
    | "SE3" => runScenario "se3" scenarioSE3
    | _ => throw (IO.userError s!"SETUP: unknown scenario '{id}'")
  let status ←
    try
      if id.isEmpty then
        throw (IO.userError "SETUP: usage: amqp-leanin-sender-contract SE1|SE2|SE3")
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
