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
import Generated.Oasis.Types

/-!
# Disposition behavior-contract driver

Compiled caller for the `AmqpLeanIn.Client` loopback disposition contracts
DS2, DS3, DS4a, and DS4b and the `AmqpLeanIn.Host` handler-disposition
contracts DS5, DS6a, and DS6b. The scenario identifier is the single
command-line argument. Exit status 0 means the scenario's own assertion holds,
1 means its own assertion failed, and 2 means a setup failure that never
reached the assertion.

Every scenario drives a public `AmqpLeanIn` boundary and the independent
loopback peer `peer.py`. Payloads, fixtures, and peer report lines are fixed
here and in `peer.py`. No assertion reads elapsed time; `HarnessClock`
supplies virtual time, and peer-line watchdog bounds only limit setup,
teardown, and deadlock liveness.
-/

open LeanIn
open AmqpLeanIn

namespace DispositionContract

private abbrev Exec := LeanIn.Sched.Executor LeanIn.Task.Item 256

private abbrev ClientHandle := AmqpLeanIn.Client.Client
private abbrev ClientError := AmqpLeanIn.Client.Error
private abbrev COptions := AmqpLeanIn.Client.Options
private abbrev CMessage := AmqpLeanIn.Client.Message
private abbrev CDelivery := AmqpLeanIn.Client.Delivery
private abbrev CSendOutcome := AmqpLeanIn.Client.SendOutcome

private abbrev HHost := AmqpLeanIn.Host.Host
private abbrev HError := AmqpLeanIn.Host.Error
private abbrev HAccountingRow := AmqpLeanIn.Host.SourceAccounting
private abbrev SvcSource := AmqpLeanIn.Service.Source
private abbrev SvcOptions := AmqpLeanIn.Service.Options
private abbrev SvcHandler := AmqpLeanIn.Service.Handler
private abbrev SvcDisposition := AmqpLeanIn.Service.Disposition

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

private def captureHost {α : Type} (a : LeanIn.Task.EAsync HError α) :
    EA (Except HError α) :=
  LeanIn.Task.EAsync.ofAsync a

private def ioClient {α : Type} (act : IO α) :
    LeanIn.Task.EAsync ClientError α :=
  ⟨fun k ctx => do
    let r : Except ClientError α ←
      try pure (.ok (← act))
      catch err =>
        pure (.error (.protocol "amqp:internal-error" "unsupported"
          (toString err)))
    k r ctx⟩

private def require (cond : Bool) (msg : String) : EA Unit :=
  if cond then pure () else failAssert msg

private def optionSetup {α : Type} (o : Option α) (msg : String) : EA α :=
  match o with
  | some v => pure v
  | none => failSetup msg

private def expectOk {α : Type} (res : Except ClientError α) (what : String) : EA α :=
  match res with
  | .ok v => pure v
  | .error e => failSetup s!"{what} failed: {repr e}"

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

private def kv? (kvs : List (String × String)) (key : String) : Option String :=
  (kvs.find? (fun pair => pair.1 == key)).map (fun pair => pair.2)

private def kvsAfterSimple (word : String) (line : String) :
    List (String × String) :=
  match afterWord word line with
  | none => []
  | some toks =>
      toks.filterMap fun tok =>
        match tok.splitOn "=" with
        | [k, v] => some (k, v)
        | _ => none

/-! ## Space-aware key/value parsing for reported wire strings -/

private def listContains (keys : List String) (key : String) : Bool :=
  keys.any (fun candidate => candidate == key)

private def parseKeyTokensGo (keys : List String) :
    List String → Option String → String → List (String × String) →
      List (String × String)
  | [], curKey, curVal, acc =>
      match curKey with
      | some k => acc ++ [(k, curVal)]
      | none => acc
  | tok :: rest, curKey, curVal, acc =>
      match tok.splitOn "=" with
      | [k, v] =>
          if listContains keys k then
            let acc' := match curKey with
              | some ck => acc ++ [(ck, curVal)]
              | none => acc
            parseKeyTokensGo keys rest (some k) v acc'
          else
            let val' := if curVal.isEmpty then tok else curVal ++ " " ++ tok
            parseKeyTokensGo keys rest curKey val' acc
      | _ =>
          let val' := if curVal.isEmpty then tok else curVal ++ " " ++ tok
          parseKeyTokensGo keys rest curKey val' acc

private def parseKeyTokens (word : String) (line : String)
    (keys : List String) : List (String × String) :=
  match afterWord word line with
  | some toks => parseKeyTokensGo keys toks none "" []
  | none => []

/-! ## Fixed payloads and message helpers -/

private def fixedPayload (size mul add : Nat) : ByteArray :=
  Id.run do
    let mut arr : Array UInt8 := Array.emptyWithCapacity size
    for i in [0:size] do
      arr := arr.push (UInt8.ofNat ((i * mul + add) % 256))
    return ByteArray.mk arr

private def dspD0 : ByteArray := fixedPayload 19 17 5
private def dspD1 : ByteArray := fixedPayload 31 23 11
private def dspA : ByteArray := fixedPayload 41 29 7
private def dspB : ByteArray := fixedPayload 67 37 19
private def dspC : ByteArray := fixedPayload 23 13 3
private def dspD : ByteArray := fixedPayload 11 3 9
private def dspH0 : ByteArray := fixedPayload 19 17 5
private def dspH1 : ByteArray := fixedPayload 31 23 11
private def dspH2 : ByteArray := fixedPayload 23 13 3

private def ds2Condition : String := "synthetic:loopback-condition"
private def ds2Description : String := "synthetic loopback rejection"
private def ds3Condition : String := "synthetic:send-rejected"
private def ds3Description : String := "synthetic send rejection"
private def ds4aCondition : String := "synthetic:detach-condition"
private def ds4aDescription : String := "synthetic detach description"
private def ds5Condition : String := "synthetic:handler-condition"
private def ds5Description : String := "synthetic handler rejection"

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

private def be32Tag (n : Nat) : ByteArray :=
  ByteArray.mk #[
    UInt8.ofNat ((n / 2 ^ 24) % 256),
    UInt8.ofNat ((n / 2 ^ 16) % 256),
    UInt8.ofNat ((n / 2 ^ 8) % 256),
    UInt8.ofNat (n % 256)]

/-! ## Parsed peer reports -/

private structure OutboundReport where
  deliveryId : Nat
  tag : ByteArray
  messageFormat : Nat
  data : ByteArray
  others : Nat

private structure InboundReport where
  deliveryId : Nat
  tag : ByteArray
  payload : ByteArray

private structure CloseReport where
  conn : Nat
  dispositions : Nat

private structure DispositionReport where
  role : String
  first : String
  last : String
  settled : String
  state : String
  rejectedFields : String
  errorFields : String
  errorCondition : String
  errorDescription : String
  info : String

private structure DetachReport where
  handle : String
  closed : String
  errorCondition : String
  errorDescription : String

private def parseOutboundLine (line : String) : Option OutboundReport :=
  match afterWord "OUTBOUND" line with
  | some [idS, tagS, fmtS, dataS, othersS] => do
      let id ← idS.toNat?
      let tag ← hexDecode tagS
      let fmt ← fmtS.toNat?
      let data ← hexDecode dataS
      let others ← othersS.toNat?
      pure { deliveryId := id, tag := tag, messageFormat := fmt,
             data := data, others := others }
  | _ => none

private def parseInboundLine (line : String) : Option InboundReport :=
  match afterWord "INBOUND" line with
  | some [idS, tagS, payloadS] => do
      let id ← idS.toNat?
      let tag ← hexDecode tagS
      let payload ← hexDecode payloadS
      pure { deliveryId := id, tag := tag, payload := payload }
  | _ => none

private def parseCloseReceivedLine (line : String) : Option CloseReport := do
  let kvs := kvsAfterSimple "CLOSE_RECEIVED" line
  let connS ← kv? kvs "conn"
  let conn ← connS.toNat?
  let dispS ← kv? kvs "dispositions"
  let disp ← dispS.toNat?
  pure { conn := conn, dispositions := disp }

private def parseTeardownWord (line : String) : Option String :=
  match afterWord "TEARDOWN" line with
  | some [word] => some word
  | _ => none

private def dispositionKeys : List String :=
  ["role", "first", "last", "settled", "state", "rejected_fields",
   "error_fields", "error_condition", "error_description", "info"]

private def parseDispositionReport (word line : String) :
    Option DispositionReport := do
  let kvs := parseKeyTokens word line dispositionKeys
  let role ← kv? kvs "role"
  let first ← kv? kvs "first"
  let last ← kv? kvs "last"
  let settled ← kv? kvs "settled"
  let state ← kv? kvs "state"
  let rejectedFields ← kv? kvs "rejected_fields"
  let errorFields ← kv? kvs "error_fields"
  let errorCondition ← kv? kvs "error_condition"
  let errorDescription ← kv? kvs "error_description"
  let info ← kv? kvs "info"
  pure { role := role, first := first, last := last, settled := settled,
         state := state, rejectedFields := rejectedFields,
         errorFields := errorFields, errorCondition := errorCondition,
         errorDescription := errorDescription, info := info }

private def detachKeys : List String :=
  ["handle", "closed", "error_condition", "error_description"]

private def parseDetachSentLine (line : String) : Option DetachReport := do
  let kvs := parseKeyTokens "DETACH_SENT" line detachKeys
  let handle ← kv? kvs "handle"
  let closed ← kv? kvs "closed"
  let errorCondition ← kv? kvs "error_condition"
  let errorDescription ← kv? kvs "error_description"
  pure { handle := handle, closed := closed,
         errorCondition := errorCondition, errorDescription := errorDescription }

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

private def withPeerMode {α : Type} (mode : String) (body : Peer → IO α) : IO α := do
  let peer ← spawnPeer #["peer.py", mode]
  try body peer
  finally peer.stop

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

private partial def waitOptionIO {α : Type} (ms : Nat) (what : String)
    (read : IO (Option α)) : IO α := do
  let deadline := (← IO.monoNanosNow) + ms * 1000000
  let rec go : IO α := do
    match ← read with
    | some v => pure v
    | none =>
        if (← IO.monoNanosNow) >= deadline then
          throw (IO.userError s!"SETUP: timed out waiting for {what}")
        else do
          IO.sleep 2
          go
  go

private def waitOption {α : Type} (ms : Nat) (what : String)
    (read : IO (Option α)) : EA α :=
  ioTask (waitOptionIO ms what read)

/-! ## Handler helpers and assertions -/

private def handlerPayload (m : CMessage) :
    LeanIn.Task.EAsync ClientError ByteArray := do
  match messageData? m with
  | some data => pure data
  | none =>
      throw (.protocol "amqp:internal-error" "unsupported"
        "handler message is not one Data section")

private def rawHandlerFault :
    LeanIn.Task.EAsync ClientError SvcDisposition :=
  ⟨fun _ _ => throw (IO.userError "synthetic raw handler fault")⟩

private structure HostHandlerState where
  messages : List CMessage := []
  payloads : List ByteArray := []
  typedThrows : Nat := 0
  rawFaults : Nat := 0

private def expectHostOk {α : Type} (res : Except HError α)
    (what : String) : EA α :=
  match res with
  | .ok v => pure v
  | .error err => failAssert s!"{what} returned {repr err}"

private def expectCloseRows (res : Except HError (List HAccountingRow))
    (names : List String) (what : String) : EA Unit := do
  let rows ← expectHostOk res what
  require (rows.map (fun r => r.source) == names)
    s!"{what}: rows are {repr (rows.map (fun r => r.source))}, expected {repr names}"

private partial def waitAccounting (host : HHost) (ms : Nat) (what : String)
    (pred : List HAccountingRow → Bool) : EA (List HAccountingRow) := do
  let deadline ← ioA IO.monoNanosNow
  let rec go (deadline : Nat) : EA (List HAccountingRow) := do
    let rowsRes ← captureHost (AmqpLeanIn.Host.accounting host)
    match rowsRes with
    | .error err => failAssert s!"{what}: Host.accounting returned {repr err}"
    | .ok rows =>
        if pred rows then pure rows
        else
          let now ← ioA IO.monoNanosNow
          if now >= deadline + ms * 1000000 then
            failSetup s!"{what}: watchdog expired before accounting matched (rows={repr rows})"
          else do
            ioA (IO.sleep 2)
            go deadline
  go deadline

private def expectInboundLine (peer : Peer) (id : Nat) (payload : ByteArray)
    (what : String) : EA Unit := do
  let line ← peerLine peer s!"{what} INBOUND"
  let r ← optionSetup (parseInboundLine line)
    s!"{what}: malformed INBOUND line: {line}"
  require (r.deliveryId == id)
    s!"{what}: INBOUND delivery id is {r.deliveryId}, expected {id}"
  require (r.tag == be32Tag id)
    s!"{what}: INBOUND tag differs for delivery id {id}"
  require (r.payload == payload)
    s!"{what}: INBOUND payload differs for delivery id {id}"

private def expectedDispositionText (d : DispositionReport) : String :=
  s!"role={d.role} first={d.first} last={d.last} settled={d.settled} state={d.state} rejected_fields={d.rejectedFields} error_fields={d.errorFields} error_condition={d.errorCondition} error_description={d.errorDescription} info={d.info}"

private partial def awaitCloseWithDispositions (peer : Peer) (what : String) :
    EA (List DispositionReport × CloseReport) := do
  let rec go (disps : List DispositionReport) :
      EA (List DispositionReport × CloseReport) := do
    let line ← peerLine peer what
    if line.startsWith "P1_DISPOSITION " then do
      let d ← optionSetup (parseDispositionReport "P1_DISPOSITION" line)
        s!"{what}: malformed P1_DISPOSITION line: {line}"
      go (disps ++ [d])
    else if line.startsWith "CLOSE_RECEIVED " then do
      let cr ← optionSetup (parseCloseReceivedLine line)
        s!"{what}: malformed CLOSE_RECEIVED line: {line}"
      pure (disps, cr)
    else
      failAssert s!"{what}: expected a disposition or CLOSE_RECEIVED, got '{line.take 160}'"
  go []

/-! ## Assertion helpers -/

private def checkDeliveryBound (d : CDelivery) (inbound : InboundReport)
    (epoch : Nat) (what : String) : EA Unit := do
  require (AmqpLeanIn.Client.Delivery.deliveryId d == inbound.deliveryId)
    s!"{what}: delivery id differs from peer INBOUND"
  require (AmqpLeanIn.Client.Delivery.deliveryTag d == inbound.tag.data)
    s!"{what}: delivery tag differs from peer INBOUND"
  require (AmqpLeanIn.Client.Delivery.epoch d == epoch)
    s!"{what}: delivery epoch differs"
  match messageData? (AmqpLeanIn.Client.Delivery.message d) with
  | some data =>
      require (data == inbound.payload)
        s!"{what}: delivery payload differs from peer INBOUND"
  | none => failAssert s!"{what}: delivery message is not one Data section"

private def expectOutbound (peer : Peer) (what : String) (id : Nat)
    (payload : ByteArray) : EA OutboundReport := do
  let line ← peerLine peer s!"{what} OUTBOUND"
  let ob ← optionSetup (parseOutboundLine line)
    s!"{what}: malformed OUTBOUND line: {line}"
  require (ob.deliveryId == id)
    s!"{what}: OUTBOUND delivery id is {ob.deliveryId}, expected {id}"
  require (ob.tag == be32Tag id)
    s!"{what}: OUTBOUND tag differs for delivery id {id}"
  require (ob.messageFormat == 0)
    s!"{what}: OUTBOUND message format is {ob.messageFormat}, expected 0"
  require (ob.data == payload)
    s!"{what}: OUTBOUND payload differs for delivery id {id}"
  require (ob.others == 0)
    s!"{what}: OUTBOUND other-section count is {ob.others}, expected 0"
  pure ob

private def expectDisposition (word line what : String)
    (role first last settled state rejectedFields errorFields errorCondition
      errorDescription info : String) : EA DispositionReport := do
  let r ← optionSetup (parseDispositionReport word line)
    s!"{what}: malformed {word} line: {line}"
  require (r.role == role) s!"{what}: role is {r.role}, expected {role}"
  require (r.first == first) s!"{what}: first is {r.first}, expected {first}"
  require (r.last == last) s!"{what}: last is {r.last}, expected {last}"
  require (r.settled == settled)
    s!"{what}: settled is {r.settled}, expected {settled}"
  require (r.state == state) s!"{what}: state is {r.state}, expected {state}"
  require (r.rejectedFields == rejectedFields)
    s!"{what}: rejected_fields is {r.rejectedFields}, expected {rejectedFields}"
  require (r.errorFields == errorFields)
    s!"{what}: error_fields is {r.errorFields}, expected {errorFields}"
  require (r.errorCondition == errorCondition)
    s!"{what}: error_condition is {r.errorCondition}, expected {errorCondition}"
  require (r.errorDescription == errorDescription)
    s!"{what}: error_description is {r.errorDescription}, expected {errorDescription}"
  require (r.info == info) s!"{what}: info is {r.info}, expected {info}"
  pure r

private def expectPeerDisposition (peer : Peer) (word what : String)
    (role first last settled state rejectedFields errorFields errorCondition
      errorDescription info : String) : EA Unit := do
  let line ← peerLine peer s!"{what} {word}"
  let _ ← expectDisposition word line what role first last settled state
    rejectedFields errorFields errorCondition errorDescription info
  pure ()

/-! ## Executor episode and connection helpers -/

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

private def newClock : EA Runtime.Clock :=
  ioA (do
    let hc ← Runtime.HarnessClock.new
    pure (Runtime.HarnessClock.clock hc))

private def optionsFor (clock : Runtime.Clock) (epoch : Nat)
    (mode : AmqpLeanIn.Client.ReceiveMode) : COptions :=
  { clock := clock
    caFile := some "../channel/fixtures/trusted-ca.pem"
    receiveMode := mode
    epoch := epoch }

private def connectClient (e : Exec) (port : Nat) (opts : COptions)
    (what : String) : EA ClientHandle := do
  let res ← capture
    (AmqpLeanIn.Client.connect e (Runtime.loopback port.toUInt16) "localhost" opts)
  expectOk res what

/-! ## DS2 — reject-with-error carries condition and description; old reject stays empty -/

private def scenarioDS2 (e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let clock ← newClock
  let epoch := 1
  let opts := optionsFor clock epoch .deferred
  let client ← connectClient e port opts "DS2 connect"
  let inbound : List InboundReport ← do
    let mut acc : List InboundReport := []
    for _ in [0:2] do
      let line ← peerLine peer "INBOUND"
      let report ← optionSetup (parseInboundLine line)
        s!"DS2 malformed INBOUND line: {line}"
      acc := acc ++ [report]
    pure acc
  let (i0, i1) ← match inbound with
    | [i0, i1] => pure (i0, i1)
    | _ => failSetup "DS2 expected two peer INBOUND lines"
  require (i0.deliveryId == 0 && i0.tag == be32Tag 0 && i0.payload == dspD0)
    "DS2 peer INBOUND 0 differs from the fixed delivery"
  require (i1.deliveryId == 1 && i1.tag == be32Tag 1 && i1.payload == dspD1)
    "DS2 peer INBOUND 1 differs from the fixed delivery"
  let d0 ← expectOk (← capture (AmqpLeanIn.Client.receiveDeferred client))
    "DS2 receiveDeferred 0"
  let d1 ← expectOk (← capture (AmqpLeanIn.Client.receiveDeferred client))
    "DS2 receiveDeferred 1"
  checkDeliveryBound d0 i0 epoch "DS2 delivery 0"
  checkDeliveryBound d1 i1 epoch "DS2 delivery 1"
  let _ ← expectOk (← capture
    (AmqpLeanIn.Client.rejectWithError client d0 ds2Condition ds2Description))
    "DS2 rejectWithError"
  let line0 ← peerLine peer "P1_DISPOSITION delivery 0"
  let _ ← expectDisposition "P1_DISPOSITION" line0 "DS2 delivery 0"
    "receiver" "0" "0" "true" "rejected" "1" "2"
    s!"sym:{ds2Condition}" s!"str:{ds2Description}" "absent"
  let _ ← expectOk (← capture (AmqpLeanIn.Client.reject client d1))
    "DS2 reject"
  let line1 ← peerLine peer "P1_DISPOSITION delivery 1"
  let _ ← expectDisposition "P1_DISPOSITION" line1 "DS2 delivery 1"
    "receiver" "1" "1" "true" "rejected" "0" "-" "-" "-" "absent"
  let _ ← expectOk (← capture (AmqpLeanIn.Client.close client)) "DS2 close"
  let closeLine ← peerLine peer "CLOSE_RECEIVED"
  let cr ← optionSetup (parseCloseReceivedLine closeLine)
    s!"DS2 malformed CLOSE_RECEIVED line: {closeLine}"
  require (cr.conn == 1) s!"DS2 close report conn is {cr.conn}, expected 1"
  require (cr.dispositions == 2)
    s!"DS2 close report parsed {cr.dispositions} dispositions, expected 2"

/-! ## DS3 — sendOutcome reports sent and failed, with delivery-number send control -/

private def scenarioDS3 (e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let clock ← newClock
  let epoch := 1
  let opts := optionsFor clock epoch .autoSettle
  let client ← connectClient e port opts "DS3 connect"
  let sendResult ← capture (AmqpLeanIn.Client.send client (dataMessage dspA))
  let id0 ← match sendResult with
    | .ok id => pure id
    | .error err => failAssert s!"DS3 send returned error {repr err}"
  require (id0 == 0) s!"DS3 send returned delivery number {id0}, expected 0"
  let _ ← expectOutbound peer "DS3 send control" 0 dspA
  expectPeerDisposition peer "DISPOSITION_SENT" "DS3 control"
    "receiver" "0" "0" "true" "accepted" "-" "-" "-" "-" "absent"
  match ← capture (AmqpLeanIn.Client.sendOutcome client (dataMessage dspB)) with
  | .ok .sent => pure ()
  | .ok other => failAssert s!"DS3 sendOutcome DSP_B returned {repr other}, expected sent"
  | .error err => failAssert s!"DS3 sendOutcome DSP_B returned error {repr err}"
  let _ ← expectOutbound peer "DS3 sendOutcome B" 1 dspB
  expectPeerDisposition peer "DISPOSITION_SENT" "DS3 B"
    "receiver" "1" "1" "true" "accepted" "-" "-" "-" "-" "absent"
  match ← capture (AmqpLeanIn.Client.sendOutcome client (dataMessage dspC)) with
  | .ok (.failed (some cond) (some desc)) => do
      require (cond == ds3Condition)
        s!"DS3 sendOutcome DSP_C condition is {cond}, expected {ds3Condition}"
      require (desc == ds3Description)
        s!"DS3 sendOutcome DSP_C description is {desc}, expected {ds3Description}"
  | .ok other =>
      failAssert s!"DS3 sendOutcome DSP_C returned {repr other}, expected failed with condition and description"
  | .error err => failAssert s!"DS3 sendOutcome DSP_C returned error {repr err}"
  let _ ← expectOutbound peer "DS3 sendOutcome C" 2 dspC
  expectPeerDisposition peer "DISPOSITION_SENT" "DS3 C"
    "receiver" "2" "2" "true" "rejected" "1" "2"
    s!"sym:{ds3Condition}" s!"str:{ds3Description}" "absent"
  let _ ← expectOk (← capture (AmqpLeanIn.Client.close client)) "DS3 close"
  let closeLine ← peerLine peer "CLOSE_RECEIVED"
  let cr ← optionSetup (parseCloseReceivedLine closeLine)
    s!"DS3 malformed CLOSE_RECEIVED line: {closeLine}"
  require (cr.conn == 1) s!"DS3 close report conn is {cr.conn}, expected 1"
  require (cr.dispositions == 0)
    s!"DS3 close report parsed {cr.dispositions} client dispositions, expected 0"

/-! ## DS4a — sendOutcome reports failed on a sender-link detach error -/

private def scenarioDS4a (e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let clock ← newClock
  let epoch := 1
  let opts := optionsFor clock epoch .autoSettle
  let client ← connectClient e port opts "DS4a connect"
  match ← capture (AmqpLeanIn.Client.sendOutcome client (dataMessage dspD)) with
  | .ok (.failed (some cond) (some desc)) => do
      require (cond == ds4aCondition)
        s!"DS4a sendOutcome condition is {cond}, expected {ds4aCondition}"
      require (desc == ds4aDescription)
        s!"DS4a sendOutcome description is {desc}, expected {ds4aDescription}"
  | .ok other =>
      failAssert s!"DS4a sendOutcome returned {repr other}, expected failed with condition and description"
  | .error err => failAssert s!"DS4a sendOutcome returned error {repr err}"
  let _ ← expectOutbound peer "DS4a" 0 dspD
  let detachLine ← peerLine peer "DETACH_SENT"
  let detach ← optionSetup (parseDetachSentLine detachLine)
    s!"DS4a malformed DETACH_SENT line: {detachLine}"
  require (detach.handle == "20")
    s!"DS4a DETACH_SENT handle is {detach.handle}, expected 20"
  require (detach.closed == "true")
    s!"DS4a DETACH_SENT closed is {detach.closed}, expected true"
  require (detach.errorCondition == s!"sym:{ds4aCondition}")
    s!"DS4a DETACH_SENT error_condition is {detach.errorCondition}, expected sym:{ds4aCondition}"
  require (detach.errorDescription == s!"str:{ds4aDescription}")
    s!"DS4a DETACH_SENT error_description is {detach.errorDescription}, expected str:{ds4aDescription}"
  let _ ← capture (AmqpLeanIn.Client.close client)
  let closeLine ← peerLine peer "CLOSE_RECEIVED"
  let cr ← optionSetup (parseCloseReceivedLine closeLine)
    s!"DS4a malformed CLOSE_RECEIVED line: {closeLine}"
  require (cr.conn == 1) s!"DS4a close report conn is {cr.conn}, expected 1"
  require (cr.dispositions == 0)
    s!"DS4a close report parsed {cr.dispositions} client dispositions, expected 0"

/-! ## DS4b — sendOutcome reports unknown on connection loss before disposition -/

private def scenarioDS4b (e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let clock ← newClock
  let epoch := 1
  let opts := optionsFor clock epoch .autoSettle
  let client ← connectClient e port opts "DS4b connect"
  match ← capture (AmqpLeanIn.Client.sendOutcome client (dataMessage dspD)) with
  | .ok .unknown => pure ()
  | .ok .sent =>
      failAssert "DS4b sendOutcome returned sent, expected unknown"
  | .ok (.failed c d) =>
      failAssert s!"DS4b sendOutcome returned failed ({repr c}, {repr d}), expected unknown"
  | .error err => failAssert s!"DS4b sendOutcome returned error {repr err}"
  let _ ← expectOutbound peer "DS4b" 0 dspD
  let teardownLine ← peerLine peer "TEARDOWN"
  match parseTeardownWord teardownLine with
  | some "eof" => pure ()
  | some other =>
      failAssert s!"DS4b peer reported TEARDOWN {other}, expected eof"
  | none => failSetup s!"DS4b malformed TEARDOWN line: {teardownLine}"
  let _ ← capture (AmqpLeanIn.Client.close client)
  pure ()

/-! ## DS5 — handler accept, release and reject(condition, description) decisions -/

private def scenarioDS5 (_e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let hc ← ioA Runtime.HarnessClock.new
  let mutex ← ioA (Std.Mutex.new ({} : HostHandlerState))
  let handler : SvcHandler := fun message => do
    let payload ← handlerPayload message
    ioClient (mutex.atomically do
      let st ← get
      set { st with
        messages := st.messages ++ [message]
        payloads := st.payloads ++ [payload] }
      pure ())
    if payload == dspH0 then pure AmqpLeanIn.Service.Disposition.accept
    else if payload == dspH1 then pure AmqpLeanIn.Service.Disposition.release
    else if payload == dspH2 then
      pure (AmqpLeanIn.Service.Disposition.reject ds5Condition ds5Description)
    else
      throw (.protocol "amqp:internal-error" "unsupported"
        "unexpected handler payload")
  let source : SvcSource :=
    { name := "A", host := "localhost", port := port.toUInt16,
      clock := hc, handler := handler }
  let opts : SvcOptions :=
    { caFile := some "../channel/fixtures/trusted-ca.pem",
      concurrency := 1, drainDeadline := none }
  let host ← expectHostOk
    (← captureHost (AmqpLeanIn.Host.start [source] opts))
    "DS5 Host.start"

  expectInboundLine peer 0 dspH0 "DS5 delivery 0"
  let line0 ← peerLine peer "DS5 P1_DISPOSITION 0"
  let _ ← expectDisposition "P1_DISPOSITION" line0 "DS5 delivery 0"
    "receiver" "0" "0" "true" "accepted" "-" "-" "-" "-" "absent"

  expectInboundLine peer 1 dspH1 "DS5 delivery 1"
  let line1 ← peerLine peer "DS5 P1_DISPOSITION 1"
  let _ ← expectDisposition "P1_DISPOSITION" line1 "DS5 delivery 1"
    "receiver" "1" "1" "true" "released" "-" "-" "-" "-" "absent"

  expectInboundLine peer 2 dspH2 "DS5 delivery 2"
  let line2 ← peerLine peer "DS5 P1_DISPOSITION 2"
  let _ ← expectDisposition "P1_DISPOSITION" line2 "DS5 delivery 2"
    "receiver" "2" "2" "true" "rejected" "1" "2"
    s!"sym:{ds5Condition}" s!"str:{ds5Description}" "absent"

  let st ← ioA (mutex.atomically do pure (← get))
  require (st.payloads == [dspH0, dspH1, dspH2])
    s!"DS5 handler payloads differ from DSP_H0, DSP_H1, DSP_H2 (got {st.payloads.length} payload(s))"
  require (st.messages == [dataMessage dspH0, dataMessage dspH1, dataMessage dspH2])
    "DS5 handler messages differ from the fixed Data messages"

  let rows ← waitAccounting host 30000 "DS5 settled accounting" (fun rows =>
    match rows with
    | [row] => row.source == "A" &&
        row.accounting.settled.isEmpty &&
        row.accounting.outstanding.isEmpty &&
        row.accounting.receivedUnsettled.isEmpty
    | _ => false)
  match rows with
  | [row] =>
      require (row.source == "A")
        s!"DS5 accounting row source is '{row.source}', expected A"
      require (row.accounting.settled.isEmpty &&
          row.accounting.outstanding.isEmpty &&
          row.accounting.receivedUnsettled.isEmpty)
        s!"DS5 row A ledgers are not empty after settlement: {repr row.accounting}"
  | _ => failAssert s!"DS5 expected one accounting row, got {rows.length}"

  expectCloseRows (← captureHost (AmqpLeanIn.Host.close host)) ["A"]
    "DS5 Host.close"
  let closeLine ← peerLine peer "CLOSE_RECEIVED"
  require (closeLine.startsWith "CLOSE_RECEIVED ")
    s!"DS5 expected CLOSE_RECEIVED, got '{closeLine.take 160}'"
  let cr ← optionSetup (parseCloseReceivedLine closeLine)
    s!"DS5 malformed CLOSE_RECEIVED line: {closeLine}"
  require (cr.conn == 1)
    s!"DS5 CLOSE_RECEIVED conn {cr.conn} differs from 1"
  require (cr.dispositions == 3)
    s!"DS5 CLOSE_RECEIVED dispositions={cr.dispositions}, expected exactly 3 (accepted control, released and rejected decisions)"

/-! ## DS6a — typed handler fault leaves the delivery released or unsettled -/

private def scenarioDS6a (_e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let hc ← ioA Runtime.HarnessClock.new
  let mutex ← ioA (Std.Mutex.new ({} : HostHandlerState))
  let handler : SvcHandler := fun message => do
    let payload ← handlerPayload message
    if payload == dspH0 then do
      ioClient (mutex.atomically do
        let st ← get
        set { st with
          messages := st.messages ++ [message]
          payloads := st.payloads ++ [payload] }
        pure ())
      pure AmqpLeanIn.Service.Disposition.accept
    else if payload == dspH1 then do
      ioClient (mutex.atomically do
        let st ← get
        set { st with
          messages := st.messages ++ [message]
          payloads := st.payloads ++ [payload]
          typedThrows := st.typedThrows + 1 }
        pure ())
      throw .config
    else
      throw (.protocol "amqp:internal-error" "unsupported"
        "unexpected handler payload")
  let source : SvcSource :=
    { name := "A", host := "localhost", port := port.toUInt16,
      clock := hc, handler := handler }
  let opts : SvcOptions :=
    { caFile := some "../channel/fixtures/trusted-ca.pem",
      concurrency := 1, drainDeadline := none }
  let host ← expectHostOk
    (← captureHost (AmqpLeanIn.Host.start [source] opts))
    "DS6a Host.start"

  expectInboundLine peer 0 dspH0 "DS6a control delivery 0"
  let line0 ← peerLine peer "DS6a control P1_DISPOSITION"
  let _ ← expectDisposition "P1_DISPOSITION" line0 "DS6a control delivery 0"
    "receiver" "0" "0" "true" "accepted" "-" "-" "-" "-" "absent"

  expectInboundLine peer 1 dspH1 "DS6a fault delivery 1"
  waitOption 30000 "DS6a fault handler record" (mutex.atomically do
    let st ← get
    pure (if st.payloads.length >= 2 then some () else none))
  let st ← ioA (mutex.atomically do pure (← get))
  require (st.payloads == [dspH0, dspH1])
    s!"DS6a handler payloads differ from DSP_H0, DSP_H1 (got {st.payloads.length} payload(s))"
  require (st.messages == [dataMessage dspH0, dataMessage dspH1])
    "DS6a handler messages differ from the fixed Data messages"
  require (st.typedThrows == 1)
    s!"DS6a handler threw typed Client.Error.config {st.typedThrows} time(s), expected exactly 1"
  require (st.rawFaults == 0)
    s!"DS6a handler raw fault path ran {st.rawFaults} time(s), expected 0"

  let closeRes ← captureHost (AmqpLeanIn.Host.close host)
  let _ := closeRes
  let (faultDisps, cr) ← awaitCloseWithDispositions peer "DS6a"
  match faultDisps with
  | [] => pure ()
  | [d] =>
      require (d.role == "receiver" && d.first == "1" && d.last == "1" &&
          d.settled == "true" && d.state == "released" &&
          d.rejectedFields == "-" && d.errorFields == "-" &&
          d.errorCondition == "-" && d.errorDescription == "-" &&
          d.info == "absent")
        s!"DS6a fault delivery 1 disposition differs: {expectedDispositionText d}, expected receiver settled released bound first=last=1 and never accepted or rejected"
  | _ => failAssert s!"DS6a fault delivery 1 has {faultDisps.length} dispositions, expected none or one released"
  require (cr.conn == 1)
    s!"DS6a CLOSE_RECEIVED conn {cr.conn} differs from 1"
  require (cr.dispositions == 1 + faultDisps.length)
    s!"DS6a CLOSE_RECEIVED dispositions={cr.dispositions}, expected {1 + faultDisps.length} (control plus fault released or absent)"

/-! ## DS6b — raw handler fault leaves the delivery released or unsettled -/

private def scenarioDS6b (_e : Exec) (peer : Peer) : EA Unit := do
  let port ← peerPort peer
  let hc ← ioA Runtime.HarnessClock.new
  let mutex ← ioA (Std.Mutex.new ({} : HostHandlerState))
  let handler : SvcHandler := fun message => do
    let payload ← handlerPayload message
    if payload == dspH0 then do
      ioClient (mutex.atomically do
        let st ← get
        set { st with
          messages := st.messages ++ [message]
          payloads := st.payloads ++ [payload] }
        pure ())
      pure AmqpLeanIn.Service.Disposition.accept
    else if payload == dspH2 then do
      ioClient (mutex.atomically do
        let st ← get
        set { st with
          messages := st.messages ++ [message]
          payloads := st.payloads ++ [payload]
          rawFaults := st.rawFaults + 1 }
        pure ())
      rawHandlerFault
    else
      throw (.protocol "amqp:internal-error" "unsupported"
        "unexpected handler payload")
  let source : SvcSource :=
    { name := "A", host := "localhost", port := port.toUInt16,
      clock := hc, handler := handler }
  let opts : SvcOptions :=
    { caFile := some "../channel/fixtures/trusted-ca.pem",
      concurrency := 1, drainDeadline := none }
  let host ← expectHostOk
    (← captureHost (AmqpLeanIn.Host.start [source] opts))
    "DS6b Host.start"

  expectInboundLine peer 0 dspH0 "DS6b control delivery 0"
  let line0 ← peerLine peer "DS6b control P1_DISPOSITION"
  let _ ← expectDisposition "P1_DISPOSITION" line0 "DS6b control delivery 0"
    "receiver" "0" "0" "true" "accepted" "-" "-" "-" "-" "absent"

  expectInboundLine peer 1 dspH2 "DS6b fault delivery 1"
  waitOption 30000 "DS6b fault handler record" (mutex.atomically do
    let st ← get
    pure (if st.payloads.length >= 2 then some () else none))
  let st ← ioA (mutex.atomically do pure (← get))
  require (st.payloads == [dspH0, dspH2])
    s!"DS6b handler payloads differ from DSP_H0, DSP_H2 (got {st.payloads.length} payload(s))"
  require (st.messages == [dataMessage dspH0, dataMessage dspH2])
    "DS6b handler messages differ from the fixed Data messages"
  require (st.rawFaults == 1)
    s!"DS6b raw fault handler path ran {st.rawFaults} time(s), expected exactly 1"
  require (st.typedThrows == 0)
    s!"DS6b handler typed throw count is {st.typedThrows}, expected 0"

  let closeRes ← captureHost (AmqpLeanIn.Host.close host)
  let _ := closeRes
  let (faultDisps, cr) ← awaitCloseWithDispositions peer "DS6b"
  match faultDisps with
  | [] => pure ()
  | [d] =>
      require (d.role == "receiver" && d.first == "1" && d.last == "1" &&
          d.settled == "true" && d.state == "released" &&
          d.rejectedFields == "-" && d.errorFields == "-" &&
          d.errorCondition == "-" && d.errorDescription == "-" &&
          d.info == "absent")
        s!"DS6b fault delivery 1 disposition differs: {expectedDispositionText d}, expected receiver settled released bound first=last=1 and never accepted or rejected"
  | _ => failAssert s!"DS6b fault delivery 1 has {faultDisps.length} dispositions, expected none or one released"
  require (cr.conn == 1)
    s!"DS6b CLOSE_RECEIVED conn {cr.conn} differs from 1"
  require (cr.dispositions == 1 + faultDisps.length)
    s!"DS6b CLOSE_RECEIVED dispositions={cr.dispositions}, expected {1 + faultDisps.length} (control plus fault released or absent)"

end DispositionContract

open DispositionContract

public def main (args : List String) : IO UInt32 := do
  let id := match args with
    | [id] => id
    | _ => ""
  let runOne (id : String) : IO Unit :=
    match id with
    | "DS2" => runScenario "ds2-reject-error" scenarioDS2
    | "DS3" => runScenario "ds3-send-outcome" scenarioDS3
    | "DS4a" => runScenario "ds4a-detach-error" scenarioDS4a
    | "DS4b" => runScenario "ds4b-connection-loss" scenarioDS4b
    | "DS5" => runScenario "ds5-handler-disposition" scenarioDS5
    | "DS6a" => runScenario "ds6a-typed-fault" scenarioDS6a
    | "DS6b" => runScenario "ds6b-raw-fault" scenarioDS6b
    | _ => throw (IO.userError s!"SETUP: unknown scenario '{id}'")
  let status ←
    try
      if id.isEmpty then
        throw (IO.userError "SETUP: usage: amqp-leanin-disposition-contract DS2|DS3|DS4a|DS4b|DS5|DS6a|DS6b")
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
