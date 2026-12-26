import LeanIn
import LeanIn.Runtime.Net
import LeanIn.Runtime.Clock
import Tls
import AmqpLeanIn.Channel
import AmqpLeanIn.Error
import AmqpLeanIn.Client
import AmqpLeanIn.Supervisor
import Client.Message
import Generated.Oasis.Types
import Spec.Codec

/-!
# Message behavior-contract driver

Compiled caller for the `AmqpLeanIn` message contracts MS1–MS4. The scenario
identifier is the single command-line argument. Exit status 0 means the
scenario's own assertion holds, 1 means its own assertion failed, and 2 means a
setup failure that never reached the assertion.

Every scenario drives the public `AmqpLeanIn.Client` or
`AmqpLeanIn.Supervisor` boundary, the `SpecAMQP.Client.Message` raw accessors,
and the independent loopback peer `peer.py`. Sections and values are fixed in
this file and in `peer.py`; no assertion reads elapsed time or random input.
`HarnessClock` supplies virtual time, and peer-line and socket bounds are
setup-only liveness bounds.
-/

open LeanIn
open AmqpLeanIn
open SpecAMQP.Spec.Codec (Value)
open SpecAMQP.Client (sectionByDescriptor? sectionField? headerDeliveryCount?
  headerFirstAcquirer? propertiesField? applicationProperty? annotation?)

namespace MessageContract

private abbrev Exec := LeanIn.Sched.Executor LeanIn.Task.Item 256

private abbrev ClientHandle := AmqpLeanIn.Client.Client
private abbrev ClientError := AmqpLeanIn.Client.Error
private abbrev COptions := AmqpLeanIn.Client.Options
private abbrev CMessage := AmqpLeanIn.Client.Message
private abbrev CReceived := AmqpLeanIn.Client.Received
private abbrev CDelivery := AmqpLeanIn.Client.Delivery

private abbrev SSupervisor := AmqpLeanIn.Supervisor.Supervisor
private abbrev SError := AmqpLeanIn.Supervisor.Error
private abbrev SOptions := AmqpLeanIn.Supervisor.Options
private abbrev SAccounting := AmqpLeanIn.Supervisor.Accounting
private abbrev SReceived := AmqpLeanIn.Supervisor.Received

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

private def require (cond : Bool) (msg : String) : EA Unit :=
  if cond then pure () else failAssert msg

private def optionSetup {α : Type} (o : Option α) (msg : String) : EA α :=
  match o with
  | some v => pure v
  | none => failSetup msg

private def expectOk {α : Type} (res : Except ClientError α)
    (what : String) : EA α :=
  match res with
  | .ok v => pure v
  | .error err => failSetup s!"{what} failed: {repr err}"

private def expectSupOk {α : Type} (res : Except SError α)
    (what : String) : EA α :=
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

private def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def hexDecode (s : String) : Option (Array UInt8) :=
  let rec go (cs : List Char) (acc : Array UInt8) : Option (Array UInt8) :=
    match cs with
    | [] => some acc
    | a :: b :: rest => do
        let hi ← hexDigit a
        let lo ← hexDigit b
        go rest (acc.push (UInt8.ofNat (hi * 16 + lo)))
    | [_] => none
  go s.toList #[]

private def tokensOf (s : String) : List String :=
  (s.splitOn " ").filter (fun t => !t.isEmpty)

private def parseKV (tok : String) : Option (String × String) :=
  match tok.splitOn "=" with
  | [k, v] => some (k, v)
  | _ => none

private def kvsAfter (word : String) (line : String) : List (String × String) :=
  match tokensOf line with
  | w :: rest => if w == word then rest.filterMap parseKV else []
  | [] => []

private def kv? (kvs : List (String × String)) (key : String) : Option String :=
  (kvs.find? (fun pair => pair.1 == key)).map (fun pair => pair.2)

private def be32Tag (n : Nat) : Array UInt8 := #[
  UInt8.ofNat ((n / 2 ^ 24) % 256),
  UInt8.ofNat ((n / 2 ^ 16) % 256),
  UInt8.ofNat ((n / 2 ^ 8) % 256),
  UInt8.ofNat (n % 256)]

private def parsePort (line : String) : Option Nat :=
  match tokensOf line with
  | ["READY", portS] => portS.toNat?
  | _ => none

private def parseSectionsLine (line : String) :
    Option (Nat × Array UInt8 × Nat × List String) :=
  match tokensOf line with
  | "SECTIONS" :: idS :: tagS :: fmtS :: countS :: rest => do
      let id ← idS.toNat?
      let tag ← hexDecode tagS
      let fmt ← fmtS.toNat?
      let count ← countS.toNat?
      if rest.length == count then pure (id, tag, fmt, rest) else none
  | _ => none

private def parseInboundLine (line : String) :
    Option (Nat × Array UInt8 × String) :=
  match tokensOf line with
  | ["INBOUND", idS, tagS, payloadS] => do
      let id ← idS.toNat?
      let tag ← hexDecode tagS
      pure (id, tag, payloadS)
  | _ => none

private def descriptorCode (typeName : String) : Nat :=
  match SpecAMQP.Generated.Oasis.descriptorOf typeName with
  | some descriptor => descriptor.domain * 2 ^ 32 + descriptor.code
  | none => 0

private def outcomeMarker (typeName : String) : String :=
  s!"described:{descriptorCode typeName}:list:0"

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

/-! ## Executor episode and clock helpers -/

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

private def newClock : EA Runtime.Clock := do
  let hc ← ioA Runtime.HarnessClock.new
  pure (Runtime.HarnessClock.clock hc)

private def newHarnessClock : EA Runtime.HarnessClock :=
  ioA Runtime.HarnessClock.new

private def clientOptionsFor (clock : Runtime.Clock)
    (mode : AmqpLeanIn.Client.ReceiveMode := .autoSettle) : COptions :=
  { clock := clock
    caFile := some "../channel/fixtures/trusted-ca.pem"
    receiveMode := mode
    epoch := 1
    writeBatchBytes := 16384 }

private def supervisorOptionsFor (hc : Runtime.HarnessClock) : SOptions :=
  { clock := hc
    caFile := some "../channel/fixtures/trusted-ca.pem"
    receiveMode := .autoSettle
    writeBatchBytes := 16384 }

private def connectOk (e : Exec) (addr : Std.Net.SocketAddress)
    (opts : COptions) (what : String) : EA ClientHandle := do
  let res ← capture (AmqpLeanIn.Client.connect e addr "localhost" opts)
  expectOk res what

private def connectSupervisor (e : Exec) (addr : Std.Net.SocketAddress)
    (opts : SOptions) : EA SSupervisor := do
  match ← captureSup (AmqpLeanIn.Supervisor.connect e addr "localhost" opts) with
  | .ok s => pure s
  | .error err => failAssert s!"connect returned {repr err}"

private def supReceive (s : SSupervisor) : EA SReceived := do
  match ← captureSup (AmqpLeanIn.Supervisor.receive s) with
  | .ok r => pure r
  | .error err => failAssert s!"receive returned {repr err}"

private def supAccounting (s : SSupervisor) : EA SAccounting := do
  match ← captureSup (AmqpLeanIn.Supervisor.accounting s) with
  | .ok a => pure a
  | .error err => failAssert s!"accounting returned {repr err}"

private def supClose (s : SSupervisor) : EA SAccounting := do
  match ← captureSup (AmqpLeanIn.Supervisor.close s) with
  | .ok a => pure a
  | .error err => failAssert s!"close returned {repr err}"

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

private def scheduleMarker (hc : Runtime.HarnessClock) (instant : Nat) : EA Unit :=
  ioA (Runtime.HarnessClock.schedule hc instant (pure ()))

private def advanceClock (hc : Runtime.HarnessClock) : EA Unit := do
  let moved ← ioTask (Runtime.HarnessClock.advance hc)
  require (moved) "HarnessClock.advance found no pending deadline"

private def requireNow (hc : Runtime.HarnessClock) (expected : Nat)
    (what : String) : EA Unit := do
  let now ← clockNow hc
  require (now == expected) s!"{what}: expected HarnessClock.now == {expected}, got {now}"

/-! ## Fixed fixtures -/

private def fixedPayload (size mul add : Nat) : Array UInt8 :=
  Id.run do
    let mut arr : Array UInt8 := Array.emptyWithCapacity size
    for i in [0:size] do
      arr := arr.push (UInt8.ofNat ((i * mul + add) % 256))
    return arr

private def payloadMS1 : Array UInt8 := fixedPayload 29 17 5
private def payloadMS3A : Array UInt8 := fixedPayload 17 11 3
private def payloadMS3B : Array UInt8 := fixedPayload 23 19 7
private def payloadMS3C : Array UInt8 := fixedPayload 13 7 1

private def messageSection (typeName : String) (body : Value) : Value :=
  match SpecAMQP.Generated.Oasis.descriptorOf typeName with
  | some descriptor =>
      .described (.ulong (descriptor.domain * 2 ^ 32 + descriptor.code)) body
  | none => .described (.ulong 0) body

private def headerBodyMS1 : Value :=
  .list [.boolean true, .ubyte 7, .uint 30000, .boolean false, .uint 3]

private def headerBodyEpoch1 : Value :=
  .list [.boolean true, .ubyte 7, .uint 30000, .boolean true, .uint 0]

private def headerBodyEpoch2 : Value :=
  .list [.boolean true, .ubyte 7, .uint 30000, .boolean false, .uint 1]

private def deliveryAnnotationsBody : Value :=
  .map [
    (.symbol "x-opt-sequence-number", .ulong 42),
    (.ulong 12345, .string "reserved key"),
    (.symbol "x-custom-key", .boolean true)
  ]

private def messageAnnotationsBody : Value :=
  .map [
    (.ulong 99, .symbol "annotation value"),
    (.symbol "x-message-key", .int (-7))
  ]

private def basePropertiesBody : Value :=
  .list [
    .string "ms1-message",
    .binary #[1, 2, 3],
    .string "orders",
    .string "order created",
    .string "replies",
    .string "ms1-correlation",
    .symbol "application/json",
    .symbol "identity",
    .timestamp 1700000000000,
    .timestamp 1700000001000,
    .string "group-1",
    .uint 5,
    .string "group-1"
  ]

private def baseApplicationPropertiesBody : Value :=
  .map [
    (.string "text", .string "value"),
    (.string "uint", .uint 7),
    (.string "ulong", .ulong 9),
    (.string "long", .long (-3)),
    (.string "flag", .boolean true),
    (.string "bytes", .binary #[1, 2, 3])
  ]

private def unknownSection : Value :=
  .described (.ulong 250) (.list [.string "opaque", .binary #[9, 9]])

private def baseSections : List Value := [
  messageSection "delivery-annotations" deliveryAnnotationsBody,
  messageSection "message-annotations" messageAnnotationsBody,
  messageSection "properties" basePropertiesBody,
  messageSection "application-properties" baseApplicationPropertiesBody,
  unknownSection,
  messageSection "data" (.binary payloadMS1)
]

private def headerSectionMS1 : Value := messageSection "header" headerBodyMS1

private def messageMS1 : CMessage :=
  ⟨headerSectionMS1 :: baseSections⟩

private def messageEpoch1 : CMessage :=
  ⟨messageSection "header" headerBodyEpoch1 :: baseSections⟩

private def messageEpoch2 : CMessage :=
  ⟨messageSection "header" headerBodyEpoch2 :: baseSections⟩

private def ms3PropertiesBody : Value :=
  .list [
    .string "ms3-b",
    .binary #[7, 8],
    .string "orders",
    .string "ms3 subject",
    .string "replies",
    .string "ms3-corr",
    .symbol "application/json",
    .symbol "identity",
    .timestamp 1700000000000,
    .timestamp 1700000001000,
    .string "ms3-group",
    .uint 0,
    .string "ms3-group-reply"
  ]

private def ms3ApplicationPropertiesBody : Value :=
  .map [
    (.string "zero", .uint 0),
    (.string "false", .boolean false),
    (.string "null-value", .null),
    (.symbol "wrong", .string "symbol-key-value"),
    (.string "wrong", .string "string-key-value"),
    (.symbol "symbol-only", .string "no"),
    (.string "neighbor", .string "present")
  ]

private def ms3DeliveryAnnotationsBody : Value :=
  .map [
    (.symbol "present", .string "sym-val"),
    (.string "present", .string "str-val"),
    (.ulong 9, .ulong 77),
    (.uint 9, .uint 88),
    (.symbol "null-key", .null)
  ]

private def ms3MessageAnnotationsBody : Value :=
  .map [
    (.ulong 7, .null),
    (.symbol "m-present", .int (-7)),
    (.long 7, .long 99),
    (.uint 0, .string "uint-zero-key"),
    (.ulong 0, .string "ulong-zero-key"),
    (.string "m-symbol-like", .string "string-key-value"),
    (.symbol "m-symbol-like", .boolean false)
  ]

private def ms3MessageA : CMessage :=
  ⟨[messageSection "data" (.binary payloadMS3A)]⟩

private def ms3MessageB : CMessage := ⟨[
  messageSection "header" (.list [.boolean true, .ubyte 7, .uint 500, .boolean false, .uint 0]),
  messageSection "properties" ms3PropertiesBody,
  messageSection "application-properties" ms3ApplicationPropertiesBody,
  messageSection "delivery-annotations" ms3DeliveryAnnotationsBody,
  messageSection "message-annotations" ms3MessageAnnotationsBody,
  messageSection "data" (.binary payloadMS3B)
]⟩

private def ms3MessageC : CMessage := ⟨[
  messageSection "header" (.list [.boolean true, .ubyte 7, .null]),
  messageSection "properties" (.list [.null, .null, .null, .null, .null, .null, .null]),
  messageSection "data" (.binary payloadMS3C)
]⟩

/-! ## Decoding and assertion helpers -/

private def decodeMessageHex (hex : String) (what : String) : EA CMessage := do
  match hexDecode hex with
  | none => failSetup s!"{what}: malformed hex"
  | some bytes =>
    match SpecAMQP.Client.decodeMessage bytes with
    | .ok message => pure message
    | .error reason => failAssert s!"{what}: decode refused: {reason.message}"

private def decodeSectionHexList (hexes : List String) (what : String) : EA CMessage := do
  let mut bytes : Array UInt8 := #[]
  for hex in hexes do
    match hexDecode hex with
    | none => failSetup s!"{what}: malformed section hex"
    | some part => bytes := bytes ++ part
  match SpecAMQP.Client.decodeMessage bytes with
  | .ok message => pure message
  | .error reason => failAssert s!"{what}: decode refused: {reason.message}"

private def requireValue (label : String) (expected actual : Value) : EA Unit :=
  require (expected == actual) s!"{label}: expected {repr expected}, got {repr actual}"

private def requireOption (label : String) (expected actual : Option Value) : EA Unit :=
  require (expected == actual) s!"{label}: expected {repr expected}, got {repr actual}"

private def requireMessage (label : String) (expected actual : CMessage) : EA Unit :=
  require (expected == actual) s!"{label}: message sections differ"

private def requireInbound (peer : Peer) (expected : CMessage) (what : String) :
    EA (Nat × Array UInt8) := do
  let line ← peerLine peer "INBOUND"
  let (id, tag, payloadHex) ←
    optionSetup (parseInboundLine line) s!"{what}: malformed INBOUND line: {line}"
  let decoded ← decodeMessageHex payloadHex s!"{what} peer inbound payload"
  requireMessage s!"{what} peer inbound payload" expected decoded
  pure (id, tag)

private def checkBaseMessageSections (label : String) (m : CMessage) : EA Unit := do
  requireOption s!"{label} sectionByDescriptor? delivery-annotations"
    (some (messageSection "delivery-annotations" deliveryAnnotationsBody))
    (sectionByDescriptor? m "delivery-annotations")
  requireOption s!"{label} sectionByDescriptor? message-annotations"
    (some (messageSection "message-annotations" messageAnnotationsBody))
    (sectionByDescriptor? m "message-annotations")
  requireOption s!"{label} sectionByDescriptor? properties"
    (some (messageSection "properties" basePropertiesBody))
    (sectionByDescriptor? m "properties")
  requireOption s!"{label} sectionByDescriptor? application-properties"
    (some (messageSection "application-properties" baseApplicationPropertiesBody))
    (sectionByDescriptor? m "application-properties")
  requireOption s!"{label} sectionByDescriptor? unknown type name"
    none (sectionByDescriptor? m "no-such-type")
  requireOption s!"{label} sectionByDescriptor? footer absent"
    none (sectionByDescriptor? m "footer")
  requireOption s!"{label} sectionByDescriptor? amqp-sequence absent"
    none (sectionByDescriptor? m "amqp-sequence")
  requireOption s!"{label} sectionByDescriptor? amqp-value absent"
    none (sectionByDescriptor? m "amqp-value")
  requireOption s!"{label} properties content-type"
    (some (.symbol "application/json"))
    (propertiesField? m "content-type")
  requireOption s!"{label} properties content-encoding"
    (some (.symbol "identity"))
    (propertiesField? m "content-encoding")
  requireOption s!"{label} applicationProperty string"
    (some (.string "value")) (applicationProperty? m "text")
  requireOption s!"{label} applicationProperty uint"
    (some (.uint 7)) (applicationProperty? m "uint")
  requireOption s!"{label} applicationProperty ulong"
    (some (.ulong 9)) (applicationProperty? m "ulong")
  requireOption s!"{label} applicationProperty long"
    (some (.long (-3))) (applicationProperty? m "long")
  requireOption s!"{label} applicationProperty boolean"
    (some (.boolean true)) (applicationProperty? m "flag")
  requireOption s!"{label} applicationProperty binary"
    (some (.binary #[1, 2, 3])) (applicationProperty? m "bytes")
  requireOption s!"{label} applicationProperty absent"
    none (applicationProperty? m "missing")
  requireOption s!"{label} delivery annotation symbol key"
    (some (.ulong 42))
    (annotation? m .delivery (.symbol "x-opt-sequence-number"))
  requireOption s!"{label} delivery annotation ulong key"
    (some (.string "reserved key"))
    (annotation? m .delivery (.ulong 12345))
  requireOption s!"{label} delivery annotation boolean value"
    (some (.boolean true))
    (annotation? m .delivery (.symbol "x-custom-key"))
  requireOption s!"{label} delivery annotation absent key"
    none (annotation? m .delivery (.symbol "absent"))
  requireOption s!"{label} message annotation ulong key"
    (some (.symbol "annotation value"))
    (annotation? m .message (.ulong 99))
  requireOption s!"{label} message annotation symbol key"
    (some (.int (-7)))
    (annotation? m .message (.symbol "x-message-key"))
  requireOption s!"{label} message annotation absent key"
    none (annotation? m .message (.ulong 12345))

/-! ## MS1 — fidelity and accessor bindings through send and receive -/

private def scenarioMS1 (e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let clock ← newClock
  let opts := clientOptionsFor clock .autoSettle
  let client ← connectOk e (Runtime.loopback port.toUInt16) opts "MS1 connect"
  let sentId ← expectOk (← capture (AmqpLeanIn.Client.send client messageMS1)) "MS1 send"
  let sectionsLine ← peerLine peer "SECTIONS"
  let (outId, outTag, outFmt, outSections) ←
    optionSetup (parseSectionsLine sectionsLine)
      s!"MS1 malformed SECTIONS line: {sectionsLine}"
  require (outId == sentId)
    s!"MS1 outbound id {outId} differs from returned id {sentId}"
  require (outTag == be32Tag sentId)
    s!"MS1 outbound tag differs from the big-endian id {sentId}"
  require (outFmt == 0) s!"MS1 outbound format {outFmt} is not 0"
  require (outSections.length == messageMS1.sections.length)
    s!"MS1 peer parsed {outSections.length} section(s), expected {messageMS1.sections.length}"
  let peerOutbound ← decodeSectionHexList outSections "MS1 peer outbound sections"
  requireMessage "MS1 peer-parsed outbound sections" messageMS1 peerOutbound
  let (inId, inTag) ← requireInbound peer messageMS1 "MS1"
  let received ← expectOk (← capture (AmqpLeanIn.Client.receive client)) "MS1 receive"
  require (received.deliveryId == inId) "MS1 received delivery id differs"
  require (received.deliveryTag == inTag) "MS1 received delivery tag differs"
  require (received.epoch == 1) s!"MS1 received epoch {received.epoch} differs from 1"
  requireMessage "MS1 received message" messageMS1 received.message
  let m := received.message
  requireOption "MS1 sectionByDescriptor? header"
    (some headerSectionMS1) (sectionByDescriptor? m "header")
  requireOption "MS1 sectionByDescriptor? data"
    (some (messageSection "data" (.binary payloadMS1))) (sectionByDescriptor? m "data")
  requireOption "MS1 sectionByDescriptor? absent headerless standard type"
    none (sectionByDescriptor? m "footer")
  checkBaseMessageSections "MS1" m
  requireOption "MS1 header delivery-count"
    (some (.uint 3)) (headerDeliveryCount? m)
  requireOption "MS1 header first-acquirer"
    (some (.boolean false)) (headerFirstAcquirer? m)
  requireOption "MS1 header durable"
    (some (.boolean true)) (sectionField? m "header" "durable")
  requireOption "MS1 header priority"
    (some (.ubyte 7)) (sectionField? m "header" "priority")
  requireOption "MS1 header ttl"
    (some (.uint 30000)) (sectionField? m "header" "ttl")
  requireOption "MS1 header redelivered field is absent"
    none (sectionField? m "header" "redelivered")
  requireOption "MS1 properties message-id"
    (some (.string "ms1-message")) (propertiesField? m "message-id")
  requireOption "MS1 properties correlation-id"
    (some (.string "ms1-correlation")) (propertiesField? m "correlation-id")
  requireOption "MS1 properties unknown field"
    none (propertiesField? m "bogus")
  requireOption "MS1 unknown described section retained at index 5"
    (some unknownSection) m.sections[5]?
  let _ ← expectOk (← capture (AmqpLeanIn.Client.close client)) "MS1 close"

/-! ## MS2 — header raw values across release and redelivery -/

private def scenarioMS2 (e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let clock ← newClock
  let opts := clientOptionsFor clock .deferred
  let client ← connectOk e (Runtime.loopback port.toUInt16) opts "MS2 connect"
  let (firstId, firstTag) ← requireInbound peer messageEpoch1 "MS2 first delivery"
  let d1 ← expectOk (← capture (AmqpLeanIn.Client.receiveDeferred client))
    "MS2 receiveDeferred first"
  let m1 := AmqpLeanIn.Client.Delivery.message d1
  require (AmqpLeanIn.Client.Delivery.deliveryId d1 == firstId)
    "MS2 first delivery id differs"
  require (AmqpLeanIn.Client.Delivery.deliveryTag d1 == firstTag)
    "MS2 first delivery tag differs"
  require (AmqpLeanIn.Client.Delivery.epoch d1 == 1)
    s!"MS2 first delivery epoch differs: {AmqpLeanIn.Client.Delivery.epoch d1}"
  requireMessage "MS2 first delivery message" messageEpoch1 m1
  requireOption "MS2 first delivery-count"
    (some (.uint 0)) (headerDeliveryCount? m1)
  requireOption "MS2 first first-acquirer"
    (some (.boolean true)) (headerFirstAcquirer? m1)
  requireOption "MS2 first redelivered field is absent"
    none (sectionField? m1 "header" "redelivered")
  requireOption "MS2 first properties content-type"
    (some (.symbol "application/json")) (propertiesField? m1 "content-type")
  requireOption "MS2 first delivery annotation"
    (some (.ulong 42))
    (annotation? m1 .delivery (.symbol "x-opt-sequence-number"))
  let _ ← expectOk (← capture (AmqpLeanIn.Client.release client d1)) "MS2 release"
  let dispLine ← peerLine peer "DISPOSITION"
  let disp := kvsAfter "DISPOSITION" dispLine
  require (kv? disp "role" == some "receiver")
    s!"MS2 release disposition role differs: {dispLine}"
  require (kv? disp "first" == some (toString firstId))
    s!"MS2 release disposition first differs: {dispLine}"
  require (kv? disp "last" == some (toString firstId))
    s!"MS2 release disposition last differs: {dispLine}"
  require (kv? disp "settled" == some "true")
    s!"MS2 release disposition settled differs: {dispLine}"
  require (kv? disp "state" == some (outcomeMarker "released"))
    s!"MS2 release disposition state differs: {dispLine}"
  let (secondId, secondTag) ← requireInbound peer messageEpoch2 "MS2 second delivery"
  let d2 ← expectOk (← capture (AmqpLeanIn.Client.receiveDeferred client))
    "MS2 receiveDeferred second"
  let m2 := AmqpLeanIn.Client.Delivery.message d2
  require (AmqpLeanIn.Client.Delivery.deliveryId d2 == secondId)
    "MS2 second delivery id differs"
  require (AmqpLeanIn.Client.Delivery.deliveryTag d2 == secondTag)
    "MS2 second delivery tag differs"
  require (secondId != firstId) "MS2 redelivery reused the first delivery id"
  require (secondTag != firstTag) "MS2 redelivery reused the first delivery tag"
  require (AmqpLeanIn.Client.Delivery.epoch d2 == 1)
    s!"MS2 second delivery epoch differs: {AmqpLeanIn.Client.Delivery.epoch d2}"
  requireMessage "MS2 second delivery message" messageEpoch2 m2
  requireOption "MS2 second delivery-count"
    (some (.uint 1)) (headerDeliveryCount? m2)
  requireOption "MS2 second first-acquirer"
    (some (.boolean false)) (headerFirstAcquirer? m2)
  requireOption "MS2 second redelivered field is absent"
    none (sectionField? m2 "header" "redelivered")
  requireOption "MS2 second properties content-type"
    (some (.symbol "application/json")) (propertiesField? m2 "content-type")
  requireOption "MS2 second message annotation"
    (some (.int (-7))) (annotation? m2 .message (.symbol "x-message-key"))
  let _ ← expectOk (← capture (AmqpLeanIn.Client.close client)) "MS2 close"

/-! ## MS3 — present and absent are distinct at the client boundary -/

private def scenarioMS3 (e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let clock ← newClock
  let opts := clientOptionsFor clock .autoSettle
  let client ← connectOk e (Runtime.loopback port.toUInt16) opts "MS3 connect"
  let (idA, tagA) ← requireInbound peer ms3MessageA "MS3 first delivery"
  let (idB, tagB) ← requireInbound peer ms3MessageB "MS3 second delivery"
  let (idC, tagC) ← requireInbound peer ms3MessageC "MS3 third delivery"
  let rA ← expectOk (← capture (AmqpLeanIn.Client.receive client)) "MS3 receive A"
  let rB ← expectOk (← capture (AmqpLeanIn.Client.receive client)) "MS3 receive B"
  let rC ← expectOk (← capture (AmqpLeanIn.Client.receive client)) "MS3 receive C"
  require (rA.deliveryId == idA && rA.deliveryTag == tagA)
    "MS3 first delivery id/tag differs"
  require (rB.deliveryId == idB && rB.deliveryTag == tagB)
    "MS3 second delivery id/tag differs"
  require (rC.deliveryId == idC && rC.deliveryTag == tagC)
    "MS3 third delivery id/tag differs"
  requireMessage "MS3 first delivery message" ms3MessageA rA.message
  requireMessage "MS3 second delivery message" ms3MessageB rB.message
  requireMessage "MS3 third delivery message" ms3MessageC rC.message
  let mA := rA.message
  requireOption "MS3 A headerDeliveryCount? is none"
    none (headerDeliveryCount? mA)
  requireOption "MS3 A headerFirstAcquirer? is none"
    none (headerFirstAcquirer? mA)
  requireOption "MS3 A header durable is none"
    none (sectionField? mA "header" "durable")
  requireOption "MS3 A properties content-type is none"
    none (propertiesField? mA "content-type")
  requireOption "MS3 A applicationProperty is none"
    none (applicationProperty? mA "zero")
  requireOption "MS3 A delivery annotation is none"
    none (annotation? mA .delivery (.symbol "present"))
  requireOption "MS3 A message annotation is none"
    none (annotation? mA .message (.ulong 7))
  requireOption "MS3 A header section absent"
    none (sectionByDescriptor? mA "header")
  requireOption "MS3 A properties section absent"
    none (sectionByDescriptor? mA "properties")
  requireOption "MS3 A application-properties section absent"
    none (sectionByDescriptor? mA "application-properties")
  requireOption "MS3 A delivery-annotations section absent"
    none (sectionByDescriptor? mA "delivery-annotations")
  requireOption "MS3 A message-annotations section absent"
    none (sectionByDescriptor? mA "message-annotations")
  requireOption "MS3 A data section present"
    (some (messageSection "data" (.binary payloadMS3A)))
    (sectionByDescriptor? mA "data")
  let mB := rB.message
  requireOption "MS3 B header delivery-count present zero"
    (some (.uint 0)) (headerDeliveryCount? mB)
  requireOption "MS3 B header first-acquirer present false"
    (some (.boolean false)) (headerFirstAcquirer? mB)
  requireOption "MS3 B header durable"
    (some (.boolean true)) (sectionField? mB "header" "durable")
  requireOption "MS3 B header priority"
    (some (.ubyte 7)) (sectionField? mB "header" "priority")
  requireOption "MS3 B header ttl"
    (some (.uint 500)) (sectionField? mB "header" "ttl")
  requireOption "MS3 B properties message-id"
    (some (.string "ms3-b")) (propertiesField? mB "message-id")
  requireOption "MS3 B properties user-id"
    (some (.binary #[7, 8])) (propertiesField? mB "user-id")
  requireOption "MS3 B properties content-type"
    (some (.symbol "application/json")) (propertiesField? mB "content-type")
  requireOption "MS3 B properties content-encoding"
    (some (.symbol "identity")) (propertiesField? mB "content-encoding")
  requireOption "MS3 B properties group-sequence present zero"
    (some (.uint 0)) (propertiesField? mB "group-sequence")
  requireOption "MS3 B properties creation-time"
    (some (.timestamp 1700000001000)) (propertiesField? mB "creation-time")
  requireOption "MS3 B properties unknown field"
    none (propertiesField? mB "bogus")
  requireOption "MS3 B applicationProperty zero"
    (some (.uint 0)) (applicationProperty? mB "zero")
  requireOption "MS3 B applicationProperty false"
    (some (.boolean false)) (applicationProperty? mB "false")
  requireOption "MS3 B applicationProperty null value"
    (some .null) (applicationProperty? mB "null-value")
  requireOption "MS3 B applicationProperty string key beats symbol key"
    (some (.string "string-key-value")) (applicationProperty? mB "wrong")
  requireOption "MS3 B applicationProperty symbol key does not match"
    none (applicationProperty? mB "symbol-only")
  requireOption "MS3 B applicationProperty absent key"
    none (applicationProperty? mB "absent")
  requireOption "MS3 B delivery annotation symbol key"
    (some (.string "sym-val"))
    (annotation? mB .delivery (.symbol "present"))
  requireOption "MS3 B delivery annotation absent key"
    none (annotation? mB .delivery (.symbol "absent"))
  requireOption "MS3 B delivery annotation ulong key"
    (some (.ulong 77)) (annotation? mB .delivery (.ulong 9))
  requireOption "MS3 B delivery annotation absent ulong key"
    none (annotation? mB .delivery (.ulong 8))
  requireOption "MS3 B delivery annotation null value"
    (some .null) (annotation? mB .delivery (.symbol "null-key"))
  requireOption "MS3 B message annotation ulong key with null value"
    (some .null) (annotation? mB .message (.ulong 7))
  requireOption "MS3 B message annotation symbol key"
    (some (.int (-7))) (annotation? mB .message (.symbol "m-present"))
  requireOption "MS3 B message annotation symbol key beats string key"
    (some (.boolean false)) (annotation? mB .message (.symbol "m-symbol-like"))
  requireOption "MS3 B message annotation ulong zero beats uint zero"
    (some (.string "ulong-zero-key")) (annotation? mB .message (.ulong 0))
  requireOption "MS3 B message annotation absent ulong key"
    none (annotation? mB .message (.ulong 11))
  requireOption "MS3 B message annotation absent symbol key"
    none (annotation? mB .message (.symbol "absent"))
  let mC := rC.message
  requireOption "MS3 C header delivery-count omitted is none"
    none (headerDeliveryCount? mC)
  requireOption "MS3 C header first-acquirer omitted is none"
    none (headerFirstAcquirer? mC)
  requireOption "MS3 C header ttl explicit null is none"
    none (sectionField? mC "header" "ttl")
  requireOption "MS3 C header durable present"
    (some (.boolean true)) (sectionField? mC "header" "durable")
  requireOption "MS3 C header priority present"
    (some (.ubyte 7)) (sectionField? mC "header" "priority")
  requireOption "MS3 C properties content-type explicit null is none"
    none (propertiesField? mC "content-type")
  requireOption "MS3 C properties subject explicit null is none"
    none (propertiesField? mC "subject")
  requireOption "MS3 C properties message-id explicit null is none"
    none (propertiesField? mC "message-id")
  requireOption "MS3 C properties section present"
    (some (messageSection "properties"
      (.list [.null, .null, .null, .null, .null, .null, .null])))
    (sectionByDescriptor? mC "properties")
  let _ ← expectOk (← capture (AmqpLeanIn.Client.close client)) "MS3 close"

/-! ## MS4 — sections and raw header values across supervisor reattach -/

private def scenarioMS4 (e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let hc ← newHarnessClock
  let opts := supervisorOptionsFor hc
  let sup ← connectSupervisor e (Runtime.loopback port.toUInt16) opts
  expectPeerExact peer "CONNECT 1"
  let (firstId, firstTag) ← requireInbound peer messageEpoch1 "MS4 epoch 1"
  let r1 ← supReceive sup
  require (r1.deliveryId == firstId) "MS4 epoch 1 delivery id differs"
  require (r1.deliveryTag == firstTag) "MS4 epoch 1 delivery tag differs"
  require (r1.epoch == 1) s!"MS4 epoch 1 received epoch {r1.epoch} differs from 1"
  requireMessage "MS4 epoch 1 message" messageEpoch1 r1.message
  let m1 := r1.message
  requireOption "MS4 epoch 1 delivery-count"
    (some (.uint 0)) (headerDeliveryCount? m1)
  requireOption "MS4 epoch 1 first-acquirer"
    (some (.boolean true)) (headerFirstAcquirer? m1)
  checkBaseMessageSections "MS4 epoch 1" m1
  requireOption "MS4 epoch 1 redelivered field is absent"
    none (sectionField? m1 "header" "redelivered")
  let acct1 ← supAccounting sup
  require (acct1.epoch == 1) s!"MS4 supervisor epoch before reattach is {acct1.epoch}"
  pSendLine peer "PROBE"
  expectPeerExact peer "STATS attempts=1 conns=1"
  pSendLine peer "RESET"
  expectPeerExact peer "RESET_DONE"
  let p0 ← waitPending hc (fun n => n >= 1) "MS4 supervisor retry timer"
  require (p0 >= 1) s!"MS4 expected an armed retry timer, pending={p0}"
  requireNow hc 0 "MS4 after drop before advance"
  scheduleMarker hc 99000000
  advanceClock hc
  requireNow hc 99000000 "MS4 at 99 ms marker"
  pSendLine peer "PROBE"
  expectPeerExact peer "STATS attempts=1 conns=1"
  advanceClock hc
  requireNow hc 100000000 "MS4 at 100 ms deadline"
  expectPeerExact peer "CONNECT 2"
  let (secondId, secondTag) ← requireInbound peer messageEpoch2 "MS4 epoch 2"
  let r2 ← supReceive sup
  require (r2.deliveryId == secondId) "MS4 epoch 2 delivery id differs"
  require (r2.deliveryTag == secondTag) "MS4 epoch 2 delivery tag differs"
  require (r2.epoch == 2) s!"MS4 epoch 2 received epoch {r2.epoch} differs from 2"
  requireMessage "MS4 epoch 2 message" messageEpoch2 r2.message
  let m2 := r2.message
  requireOption "MS4 epoch 2 delivery-count"
    (some (.uint 1)) (headerDeliveryCount? m2)
  requireOption "MS4 epoch 2 first-acquirer"
    (some (.boolean false)) (headerFirstAcquirer? m2)
  checkBaseMessageSections "MS4 epoch 2" m2
  requireOption "MS4 epoch 2 redelivered field is absent"
    none (sectionField? m2 "header" "redelivered")
  let acct2 ← supAccounting sup
  require (acct2.epoch == 2) s!"MS4 supervisor epoch after reattach is {acct2.epoch}"
  let _ ← supClose sup

/-! ## Entry point -/

private def runScenario (mode : String) (scenario : Exec → Peer → EA Unit) : IO Unit :=
  withPeerMode mode fun peer => do
    let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
    match ← runProgramOn e (scenario e peer) with
    | .ok () => pure ()
    | .error err => throw err

end MessageContract

open MessageContract

public def main (args : List String) : IO UInt32 := do
  let id := match args with
    | [id] => id
    | _ => ""
  let runOne (id : String) : IO Unit :=
    match id with
    | "MS1" => runScenario "ms1" scenarioMS1
    | "MS2" => runScenario "ms2" scenarioMS2
    | "MS3" => runScenario "ms3" scenarioMS3
    | "MS4" => runScenario "ms4" scenarioMS4
    | _ => throw (IO.userError s!"SETUP: unknown scenario '{id}'")
  let status ←
    try
      if id.isEmpty then
        throw (IO.userError "SETUP: usage: amqp-leanin-message-contract MS1..MS4")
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
