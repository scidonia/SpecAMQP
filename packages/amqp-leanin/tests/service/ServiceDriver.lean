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
private abbrev SAccounting := AmqpLeanIn.Supervisor.Accounting
private abbrev SEntry := AmqpLeanIn.Supervisor.AccountingEntry

private abbrev HHost := AmqpLeanIn.Host.Host
private abbrev HError := AmqpLeanIn.Host.Error
private abbrev HAccountingRow := AmqpLeanIn.Host.SourceAccounting
private abbrev HDrain := AmqpLeanIn.Host.DrainOutcome
private abbrev SvcSource := AmqpLeanIn.Service.Source
private abbrev SvcOptions := AmqpLeanIn.Service.Options
private abbrev SvcHandler := AmqpLeanIn.Service.Handler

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

private def dataMessage (payload : ByteArray) : CMessage :=
  { sections :=
      [ .described (.ulong (descriptorCode "data")) (.binary payload.data) ] }

private def outcomeValue (typeName : String) : SpecAMQP.Spec.Codec.Value :=
  .described (.ulong (descriptorCode typeName)) (.list [])

private def outcomeMarker (typeName : String) : String :=
  s!"described:{descriptorCode typeName}:list:0"

private def entryMatches (e : SEntry) (epoch id : Nat) (tag : ByteArray)
    (outcome : Option SpecAMQP.Spec.Codec.Value) : Bool :=
  e.epoch == epoch && e.deliveryId == id && e.deliveryTag == tag.data &&
    e.outcome == outcome

private def entriesMatch (xs : List SEntry)
    (spec : List (Nat × Nat × ByteArray × Option SpecAMQP.Spec.Codec.Value)) : Bool :=
  xs.length == spec.length &&
    (xs.zip spec).all (fun pair =>
      let (epoch, id, tag, outcome) := pair.2
      entryMatches pair.1 epoch id tag outcome)

private def accountingEntryEq (a b : SEntry) : Bool :=
  a.epoch == b.epoch && a.deliveryId == b.deliveryId &&
    a.deliveryTag == b.deliveryTag && a.outcome == b.outcome

private def accountingEntriesEq (xs ys : List SEntry) : Bool :=
  xs.length == ys.length &&
    (xs.zip ys).all (fun pair => accountingEntryEq pair.1 pair.2)

private def accountingEq (a b : SAccounting) : Bool :=
  a.epoch == b.epoch && accountingEntriesEq a.settled b.settled &&
    accountingEntriesEq a.outstanding b.outstanding &&
    accountingEntriesEq a.receivedUnsettled b.receivedUnsettled &&
    accountingEntriesEq a.linkDetached b.linkDetached

private def closeRowsEq (xs ys : List HAccountingRow) : Bool :=
  xs.length == ys.length &&
    (xs.zip ys).all (fun pair =>
      pair.1.source == pair.2.source &&
        accountingEq pair.1.accounting pair.2.accounting)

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

private def parseConnToken (s : String) : Option Nat :=
  match parseKV s with
  | some ("conn", v) => v.toNat?
  | _ => none

private def parseInboundLineTagged (line : String) :
    Option (Option Nat × Nat × ByteArray × ByteArray) :=
  match afterWord "INBOUND" line with
  | some [idS, tagS, dataS] => do
      let id ← idS.toNat?
      let tag ← hexDecode tagS
      let data ← hexDecode dataS
      pure (none, id, tag, data)
  | some [idS, tagS, dataS, connTok] => do
      let id ← idS.toNat?
      let tag ← hexDecode tagS
      let data ← hexDecode dataS
      pure (parseConnToken connTok, id, tag, data)
  | _ => none

private def parseInboundLine (line : String) :
    Option (Nat × ByteArray × ByteArray) :=
  match parseInboundLineTagged line with
  | some (_, id, tag, data) => some (id, tag, data)
  | none => none

private structure AttachInfo where
  name : String
  handle : Nat
  role : Bool
  conn : Option Nat := none

private def parseAttachLine (line : String) : Option AttachInfo :=
  match afterWord "ATTACH" line with
  | some [name, hs, roleS] => do
      let handle ← hs.toNat?
      let role ← parseBoolToken roleS
      pure { name := name, handle := handle, role := role }
  | some [name, hs, roleS, connTok] => do
      let handle ← hs.toNat?
      let role ← parseBoolToken roleS
      pure { name := name, handle := handle, role := role,
             conn := parseConnToken connTok }
  | _ => none

private structure FlowInfo where
  handle : Nat
  deliveryCount : Nat
  linkCredit : Nat
  drain : Option Bool
  conn : Option Nat := none

private def parseFlowFields (hS dcS lcS drainS : String) (conn : Option Nat) :
    Option FlowInfo := do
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
         linkCredit := linkCredit, drain := drain, conn := conn }

private def parseFlowSentLine (line : String) : Option FlowInfo :=
  match afterWord "FLOW_SENT" line with
  | some [hS, dcS, lcS, drainS] => parseFlowFields hS dcS lcS drainS none
  | some [hS, dcS, lcS, drainS, connTok] =>
      parseFlowFields hS dcS lcS drainS (parseConnToken connTok)
  | _ => none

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

private structure DispInfo where
  role : String
  first : Nat
  last : Nat
  settled : Bool
  state : String
  conn : Option Nat := none
deriving Repr

private structure DispDetail where
  role : String
  first : Nat
  last : Nat
  settled : Bool
  state : String
  conn : Option Nat := none
  rejectedFields : String := "-"
  errorFields : String := "-"
  errorCondition : String := "-"
  errorDescription : String := "-"
  info : String := "absent"
deriving Repr

private def dispositionDetailKeys : List String :=
  ["role", "first", "last", "settled", "state", "conn",
   "rejected_fields", "error_fields", "error_condition",
   "error_description", "info"]

private def parseDispositionDetail (line : String) : Option DispDetail := do
  let kvs := parseKeyTokens "P1_DISPOSITION" line dispositionDetailKeys
  let role ← kv? kvs "role"
  let firstS ← kv? kvs "first"
  let lastS ← kv? kvs "last"
  let settledS ← kv? kvs "settled"
  let state ← kv? kvs "state"
  let first ← firstS.toNat?
  let last ← lastS.toNat?
  let settled ← parseBoolToken settledS
  pure { role := role, first := first, last := last,
         settled := settled, state := state,
         conn := (kv? kvs "conn").bind String.toNat?,
         rejectedFields := (kv? kvs "rejected_fields").getD "-",
         errorFields := (kv? kvs "error_fields").getD "-",
         errorCondition := (kv? kvs "error_condition").getD "-",
         errorDescription := (kv? kvs "error_description").getD "-",
         info := (kv? kvs "info").getD "absent" }

private def parseDispositionLine (line : String) : Option DispInfo :=
  let kvs := kvsAfter "P1_DISPOSITION" line
  match kv? kvs "role", kv? kvs "first", kv? kvs "last",
      kv? kvs "settled", kv? kvs "state" with
  | some role, some firstS, some lastS, some settledS, some state => do
      let first ← firstS.toNat?
      let last ← lastS.toNat?
      let settled ← parseBoolToken settledS
      pure { role := role, first := first, last := last,
             settled := settled, state := state,
             conn := (kv? kvs "conn").bind String.toNat? }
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

private structure EofInfo where
  conn : Nat
  close : Bool
  tls : String

private def parseEofLine (line : String) : Option EofInfo :=
  let kvs := kvsAfter "P1_EOF" line
  match (kv? kvs "conn").bind String.toNat?, kv? kvs "close", kv? kvs "tls" with
  | some conn, some closeS, some tls => do
      let close ← parseBoolToken closeS
      pure { conn := conn, close := close, tls := tls }
  | _, _, _ => none

private def parseResetDoneLine (line : String) : Option CloseCounts :=
  parseConnCounts "RESET_DONE" line

private def parseSyncedLine (line : String) : Option CloseCounts :=
  parseConnCounts "SYNCED" line

private def parseDispositionFor (word : String) (line : String) : Option DispInfo :=
  let kvs := kvsAfter word line
  match kv? kvs "role", kv? kvs "first", kv? kvs "last",
      kv? kvs "settled", kv? kvs "state" with
  | some role, some firstS, some lastS, some settledS, some state => do
      let first ← firstS.toNat?
      let last ← lastS.toNat?
      let settled ← parseBoolToken settledS
      pure { role := role, first := first, last := last,
             settled := settled, state := state,
             conn := (kv? kvs "conn").bind String.toNat? }
  | _, _, _, _, _ => none

private def parseDispositionSentLine (line : String) : Option DispInfo :=
  parseDispositionFor "DISPOSITION_SENT" line

private def parseOutboundLine (line : String) :
    Option (Nat × ByteArray × Nat × ByteArray × Nat) :=
  match afterWord "OUTBOUND" line with
  | some [idS, tagS, fmtS, dataS, othersS] => do
      let id ← idS.toNat?
      let tag ← hexDecode tagS
      let fmt ← fmtS.toNat?
      let data ← hexDecode dataS
      let others ← othersS.toNat?
      pure (id, tag, fmt, data, others)
  | _ => none

private structure BarrierInfo where
  index : Nat
  count : Nat
  entries : List DispInfo

private def parseBarrierEntry (s : String) : Option DispInfo :=
  match s.splitOn ":" with
  | [role, firstS, lastS, settledS, state] => do
      let first ← firstS.toNat?
      let last ← lastS.toNat?
      let settled ← parseBoolToken settledS
      pure { role := role, first := first, last := last,
             settled := settled, state := state }
  | _ => none

private def parseBarrierLine (line : String) : Option BarrierInfo :=
  match afterWord "BARRIER" line with
  | some [idxS, countTok, entriesTok] => do
      let index ← idxS.toNat?
      let countV ←
        match parseKV countTok with
        | some ("count", v) => some v
        | _ => none
      let count ← countV.toNat?
      let entriesV ←
        match parseKV entriesTok with
        | some ("entries", v) => some v
        | _ => none
      let entries ←
        if entriesV == "-" then
          pure ([] : List DispInfo)
        else
          (entriesV.splitOn "|").mapM parseBarrierEntry
      pure { index := index, count := count, entries := entries }
  | _ => none

private def parseConnectLine (line : String) : Option Nat :=
  match afterWord "CONNECT" line with
  | some [nS] => nS.toNat?
  | _ => none

private structure StatsInfo where
  attempts : Nat
  conns : Nat
  dispositions : Nat
  flows : Nat

private def parseStatsLine (line : String) : Option StatsInfo :=
  let kvs := kvsAfter "STATS" line
  match (kv? kvs "attempts").bind String.toNat?,
      (kv? kvs "conns").bind String.toNat?,
      (kv? kvs "dispositions").bind String.toNat?,
      (kv? kvs "flows").bind String.toNat? with
  | some attempts, some conns, some dispositions, some flows =>
      some { attempts := attempts, conns := conns,
             dispositions := dispositions, flows := flows }
  | _, _, _, _ => none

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

private def requireFlowOnConn (f : FlowInfo) (conn handle deliveryCount
    linkCredit : Nat) (drain : Option Bool) (what : String) : EA Unit := do
  require (f.conn == some conn)
    s!"{what}: Flow conn {repr f.conn} differs from session {conn}"
  requireFlow f handle deliveryCount linkCredit drain what

private def channelRelease {α : Type} (ch : LeanIn.Task.Sync.Channel α)
    (v : α) : EA Unit := do
  let r ← LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Sync.Channel.send ch v)
  match r with
  | .sent => pure ()
  | other => failSetup s!"release channel send returned {repr other}"

private def channelRecv {α : Type} (ch : LeanIn.Task.Sync.Channel α) : EA α := do
  let r ← LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Sync.Channel.recv ch)
  match r with
  | .value v => pure v
  | .closed => failSetup "channel recv returned closed"
  | .empty => failSetup "channel recv returned empty"

private def expectInboundTagged (p : Peer) (conn id : Nat) (tag payload : ByteArray)
    (what : String) : EA Unit := do
  let line ← peerLine p "INBOUND"
  let (inConn, inId, inTag, inData) ←
    optionSetup (parseInboundLineTagged line) s!"{what}: malformed INBOUND line: {line}"
  requireSetup (inConn == some conn && inId == id && inTag == tag && inData == payload)
    s!"{what}: peer INBOUND fixture differs: {line}"

private structure SessionInit where
  conn : Nat
  receiverHandle : Nat
  initialFlow : FlowInfo

private partial def awaitSessionInitsGo (p : Peer) (target : Nat)
    (handles : List (Nat × Nat)) (flows : List (Nat × FlowInfo)) :
    EA (List SessionInit) := do
  let conns := (flows.map (fun pair => pair.1)).eraseDups
  if conns.length >= target then
    flows.mapM (fun pair =>
      match handles.find? (fun h => h.1 == pair.1) with
      | some (conn, handle) =>
          pure { conn := conn, receiverHandle := handle, initialFlow := pair.2 }
      | none => failSetup s!"session {pair.1} reported a Flow without a receiver ATTACH")
  else do
    let line ← peerLine p "session initialization"
    if line.startsWith "ATTACH " then
      let a ← optionSetup (parseAttachLine line) s!"malformed ATTACH line: {line}"
      let conn ← optionSetup a.conn s!"tagged ATTACH line lacks conn: {line}"
      if a.role then
        awaitSessionInitsGo p target
          ((conn, a.handle) :: handles.filter (fun h => h.1 != conn)) flows
      else
        awaitSessionInitsGo p target handles flows
    else if line.startsWith "CONNECT " then
      awaitSessionInitsGo p target handles flows
    else if line.startsWith "FLOW_SENT " then
      let f ← optionSetup (parseFlowSentLine line) s!"malformed FLOW_SENT line: {line}"
      let conn ← optionSetup f.conn s!"tagged FLOW_SENT line lacks conn: {line}"
      awaitSessionInitsGo p target handles
        ((conn, f) :: flows.filter (fun pair => pair.1 != conn))
    else
      failSetup s!"expected session initialization line, got '{line.take 160}'"

private def awaitSessionInits (p : Peer) (target : Nat) : EA (List SessionInit) :=
  awaitSessionInitsGo p target [] []

private structure ExpectedSettlement where
  conn : Nat
  deliveryId : Nat
  deliveryCount : Nat
  linkCredit : Nat
  handle : Nat

private structure SettlementProgress where
  expected : ExpectedSettlement
  gotDisp : Bool := false
  gotFlow : Bool := false

private def settlementDone (ps : List SettlementProgress) : Bool :=
  ps.all (fun p => p.gotDisp && p.gotFlow)

private partial def markDisposition (ps : List SettlementProgress)
    (d : DispInfo) (what : String) : EA (List SettlementProgress) := do
  let conn ← optionSetup d.conn s!"{what}: disposition line lacks conn"
  let rec go (xs : List SettlementProgress) : EA (List SettlementProgress) :=
    match xs with
    | [] =>
        failAssert s!"{what}: disposition for unannounced session {conn}: role={d.role} first={d.first} last={d.last}"
    | p :: rest =>
        if p.expected.conn == conn then do
          require (!p.gotDisp)
            s!"{what}: duplicate disposition for session {conn} delivery {p.expected.deliveryId}"
          require (d.role == "receiver" && d.first == p.expected.deliveryId &&
              d.last == p.expected.deliveryId && d.settled && d.state == "accepted")
            s!"{what}: accepted disposition differs for session {conn} delivery {p.expected.deliveryId}: role={d.role} first={d.first} last={d.last} settled={d.settled} state={d.state}"
          pure ({ p with gotDisp := true } :: rest)
        else do
          let rest' ← go rest
          pure (p :: rest')
  go ps

private partial def markFlow (ps : List SettlementProgress)
    (f : FlowInfo) (what : String) : EA (List SettlementProgress) := do
  let conn ← optionSetup f.conn s!"{what}: Flow line lacks conn"
  let rec go (xs : List SettlementProgress) : EA (List SettlementProgress) :=
    match xs with
    | [] =>
        failAssert s!"{what}: Flow for unannounced session {conn}: handle={f.handle} delivery-count={f.deliveryCount} link-credit={f.linkCredit}"
    | p :: rest =>
        if p.expected.conn == conn then do
          require (!p.gotFlow)
            s!"{what}: duplicate Flow for session {conn} delivery {p.expected.deliveryId}"
          require (f.handle == p.expected.handle &&
              f.deliveryCount == p.expected.deliveryCount &&
              f.linkCredit == p.expected.linkCredit && f.drain != some true)
            s!"{what}: replenishing Flow differs for session {conn} delivery {p.expected.deliveryId}: handle={f.handle} delivery-count={f.deliveryCount} link-credit={f.linkCredit} drain={repr f.drain}, expected handle={p.expected.handle} delivery-count={p.expected.deliveryCount} link-credit={p.expected.linkCredit} not-draining"
          pure ({ p with gotFlow := true } :: rest)
        else do
          let rest' ← go rest
          pure (p :: rest')
  go ps

private partial def awaitSettlementsGo (p : Peer) (ps : List SettlementProgress)
    (what : String) : EA Unit := do
  if settlementDone ps then pure ()
  else do
    let line ← peerLine p what
    if line.startsWith "P1_DISPOSITION " then
      let d ← optionSetup (parseDispositionLine line)
        s!"{what}: malformed P1_DISPOSITION line: {line}"
      let ps' ← markDisposition ps d what
      awaitSettlementsGo p ps' what
    else if line.startsWith "FLOW_SENT " then
      let f ← optionSetup (parseFlowSentLine line)
        s!"{what}: malformed FLOW_SENT line: {line}"
      let ps' ← markFlow ps f what
      awaitSettlementsGo p ps' what
    else
      failAssert s!"{what}: expected a disposition or Flow line, got '{line.take 160}'"

private def awaitSettlements (p : Peer) (expected : List ExpectedSettlement)
    (what : String) : EA Unit :=
  awaitSettlementsGo p (expected.map (fun e => ({ expected := e } : SettlementProgress))) what

private partial def awaitClosesGo (p : Peer)
    (remaining : List (Nat × Nat × Nat)) (what : String) : EA Unit := do
  match remaining with
  | [] => pure ()
  | _ =>
      let line ← peerLine p what
      if line.startsWith "CLOSE_RECEIVED " then
        let c ← optionSetup (parseCloseReceivedLine line)
          s!"{what}: malformed CLOSE_RECEIVED line: {line}"
        match remaining.find? (fun r => r.1 == c.conn) with
        | some (_, expD, expF) =>
            require (c.dispositions == expD)
              s!"{what}: CLOSE_RECEIVED conn {c.conn} dispositions={c.dispositions} differs from {expD}"
            require (c.flows == expF)
              s!"{what}: CLOSE_RECEIVED conn {c.conn} flows={c.flows} differs from {expF}"
            awaitClosesGo p (remaining.filter (fun r => r.1 != c.conn)) what
        | none =>
            failAssert s!"{what}: unexpected CLOSE_RECEIVED for conn {c.conn}: {line}"
      else if line.startsWith "P1_DISPOSITION " || line.startsWith "FLOW_SENT " then
        failAssert s!"{what}: unexpected extra frame after settlement: {line}"
      else
        failSetup s!"{what}: expected CLOSE_RECEIVED, got '{line.take 160}'"

private def awaitCloses (p : Peer) (expected : List (Nat × Nat × Nat))
    (what : String) : EA Unit :=
  awaitClosesGo p expected what

private partial def awaitCloseBeforeEofGo (p : Peer) (what : String)
    (allowFlowBefore : Bool) (flows : List FlowInfo) :
    EA (CloseCounts × List FlowInfo) := do
  let line ← peerLine p what
  if line.startsWith "FLOW_SENT " then
    if !allowFlowBefore then
      failAssert s!"{what}: unexpected Flow before CLOSE_RECEIVED: '{line.take 160}'"
    else do
      let f ← optionSetup (parseFlowSentLine line)
        s!"{what}: malformed FLOW_SENT line: {line}"
      awaitCloseBeforeEofGo p what allowFlowBefore (flows ++ [f])
  else if line.startsWith "P1_DISPOSITION " then
    failAssert s!"{what}: unexpected disposition before CLOSE_RECEIVED: '{line.take 160}'"
  else if line.startsWith "P1_EOF " then
    failSetup s!"{what}: peer session ended before AMQP Close: {line}"
  else if line.startsWith "CLOSE_RECEIVED " then
    let c ← optionSetup (parseCloseReceivedLine line)
      s!"{what}: malformed CLOSE_RECEIVED line: {line}"
    pure (c, flows)
  else
    failSetup s!"{what}: expected CLOSE_RECEIVED, got '{line.take 160}'"

private def awaitCloseBeforeEof (p : Peer) (what : String)
    (allowFlowBefore : Bool) : EA (CloseCounts × List FlowInfo) :=
  awaitCloseBeforeEofGo p what allowFlowBefore []

private def expectCleanEof (p : Peer) (conn : Nat) (what : String) : EA Unit := do
  let line ← peerLine p what
  if line.startsWith "P1_EOF " then do
    let eof ← optionSetup (parseEofLine line)
      s!"{what}: malformed P1_EOF line: {line}"
    require (eof.conn == conn)
      s!"{what}: P1_EOF conn {eof.conn} differs from {conn}"
    require (eof.close)
      s!"{what}: P1_EOF reports the session ended before AMQP Close"
    require (eof.tls == "clean")
      s!"{what}: P1_EOF tls '{eof.tls}' differs from a clean close_notify shutdown"
  else if line.startsWith "FLOW_SENT " ||
      line.startsWith "P1_DISPOSITION " ||
      line.startsWith "CLOSE_RECEIVED " then
    failAssert s!"{what}: expected P1_EOF immediately after CLOSE_RECEIVED, got '{line.take 160}'"
  else
    failSetup s!"{what}: expected a complete P1_EOF line, got '{line.take 160}'"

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

/-! ## Host helpers for SV1 and SV12 -/

private def captureHost {α : Type} (a : LeanIn.Task.EAsync HError α) :
    EA (Except HError α) :=
  LeanIn.Task.EAsync.ofAsync a

private def captureIn {ε₁ ε₂ α : Type} (a : LeanIn.Task.EAsync ε₁ α) :
    LeanIn.Task.EAsync ε₂ (Except ε₁ α) :=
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

private def supErrToClient (err : SError) : ClientError :=
  match err with
  | .client e => e
  | other => .protocol "amqp:internal-error" "unsupported" s!"{repr other}"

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

private partial def awaitPeerConnects (p : Peer) (target : Nat) : EA Unit := do
  let rec go (seen : List Nat) : EA Unit := do
    if seen.length >= target then pure ()
    else do
      let line ← peerLine p "CONNECT"
      if line.startsWith "ATTACH " then go seen
      else if line.startsWith "FLOW_SENT " then go seen
      else if line.startsWith "CONNECT " then do
        let n ← optionSetup (parseConnectLine line)
          s!"malformed CONNECT line: {line}"
        requireSetup (!seen.contains n) s!"duplicate session number {n}"
        go (seen ++ [n])
      else
        failSetup s!"expected handshake line before CONNECT {target}, got '{line.take 120}'"
  go []

private partial def awaitStats (p : Peer) : EA StatsInfo := do
  let line ← peerLine p "STATS"
  if line.startsWith "ATTACH " || line.startsWith "CONNECT " ||
      line.startsWith "FLOW_SENT " then
    awaitStats p
  else if line.startsWith "STATS " then
    match parseStatsLine line with
    | some s => pure s
    | none => failSetup s!"malformed STATS line: {line}"
  else
    failSetup s!"expected STATS, got '{line.take 120}'"

/-! ## SV1 — multi-source serving accounts for every source -/

private def scenarioSV1 (_e : Exec) (p : Peer) : EA Unit := do
  let port ← peerPort p
  let clockA ← ioA Runtime.HarnessClock.new
  let clockB ← ioA Runtime.HarnessClock.new
  let sourceA : SvcSource :=
    { name := "A", host := "localhost", port := port.toUInt16,
      clock := clockA, handler := fun _ => pure .accept }
  let sourceB : SvcSource :=
    { name := "B", host := "localhost", port := port.toUInt16,
      clock := clockB, handler := fun _ => pure .accept }
  let opts : SvcOptions :=
    { caFile := some "../channel/fixtures/trusted-ca.pem" }
  let host ← expectHostOk
    (← captureHost (AmqpLeanIn.Host.start [sourceA, sourceB] opts))
    "SV1 Host.start"
  let rows ← expectHostOk
    (← captureHost (AmqpLeanIn.Host.accounting host))
    "SV1 Host.accounting"

  -- In-run controls: the configured rows both exist, and the peer reports at
  -- least one connection, before the absence assertions are read.
  require (rows.length == 2)
    s!"SV1 expected two accounting rows, got {rows.length}: {repr rows}"
  require (rows.any (fun row => row.source == "B"))
    s!"SV1 positive control: row B is absent from {repr (rows.map (fun r => r.source))}"

  match rows with
  | [rowA, rowB] =>
      require (rowA.source == "A" && rowB.source == "B")
        s!"SV1 accounting row names differ: {repr ([rowA.source, rowB.source])}"
      require (rowA.accounting.settled.isEmpty &&
          rowA.accounting.outstanding.isEmpty &&
          rowA.accounting.receivedUnsettled.isEmpty)
        s!"SV1 row A ledgers are not empty: {repr rowA.accounting}"
      require (rowB.accounting.settled.isEmpty &&
          rowB.accounting.outstanding.isEmpty &&
          rowB.accounting.receivedUnsettled.isEmpty)
        s!"SV1 row B ledgers are not empty: {repr rowB.accounting}"
  | _ => failAssert s!"SV1 expected rows A then B, got {repr (rows.map (fun r => r.source))}"

  awaitPeerConnects p 1
  pSendLine p "PROBE"
  let stats ← awaitStats p
  require (stats.conns >= 1 && stats.attempts >= 1)
    s!"SV1 positive control: peer observed no connection (attempts={stats.attempts} conns={stats.conns})"
  require (stats.conns == 2)
    s!"SV1 peer STATS conns={stats.conns} differs from 2"
  require (stats.attempts == 2)
    s!"SV1 peer STATS attempts={stats.attempts} differs from 2"

  match ← captureHost (AmqpLeanIn.Host.close host) with
  | .ok _ => pure ()
  | .error err => failSetup s!"SV1 Host.close failed: {repr err}"

/-! ## SV2 — host-wide concurrency is bounded and handlers run on worker carriers -/

private structure S2Slot where
  prepareTid : Option UInt64 := none
  prepareCount : Nat := 0
  entrySeen : Bool := false
  exited : Bool := false
  handlerTid : UInt64 := 0
  payload : ByteArray := ByteArray.empty
  entryOrder : Nat := 0
  exitOrder : Nat := 0

private structure S2State where
  a : S2Slot := {}
  b : S2Slot := {}
  active : Nat := 0
  maxActive : Nat := 0
  nextOrder : Nat := 0

private def S2State.withSlot (st : S2State) (source : String)
    (f : S2Slot → S2Slot) : S2State :=
  if source == "A" then { st with a := f st.a } else { st with b := f st.b }

private def scenarioSV2 (_e : Exec) (p : Peer) : EA Unit := do
  let port ← peerPort p
  let clockA ← ioA Runtime.HarnessClock.new
  let clockB ← ioA Runtime.HarnessClock.new
  let mutex ← ioA (Std.Mutex.new ({} : S2State))
  let releaseA ← ioA (LeanIn.Task.Sync.Channel.new Unit 1)
  let releaseB ← ioA (LeanIn.Task.Sync.Channel.new Unit 1)
  let prepFor (source : String) : SSupervisor → LeanIn.Task.EAsync ClientError Unit :=
    fun _ => do
      let tid ← ioClient (IO.getTID : IO UInt64)
      ioClient (mutex.atomically do
        let st ← get
        set (st.withSlot source (fun s =>
          { s with prepareTid := some tid, prepareCount := s.prepareCount + 1 }))
        pure ())
  let handlerFor (source : String)
      (release : LeanIn.Task.Sync.Channel Unit) : SvcHandler := fun message => do
    let tid ← ioClient (IO.getTID : IO UInt64)
    let payload ←
      match messageData? message with
      | some data => pure data
      | none =>
          throw (.protocol "amqp:internal-error" "unsupported"
            "handler message is not one Data section")
    ioClient (mutex.atomically do
      let st ← get
      let order := st.nextOrder
      let st1 := st.withSlot source (fun s =>
        { s with entrySeen := true, handlerTid := tid, payload := payload,
                 entryOrder := order })
      let active := st1.active + 1
      set { st1 with
        active := active
        maxActive := max st1.maxActive active
        nextOrder := order + 1 }
      pure ())
    let r ← LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Sync.Channel.recv release)
    match r with
    | .value () => pure ()
    | other =>
        throw (.protocol "amqp:internal-error" "unsupported"
          s!"release channel closed: {repr other}")
    ioClient (mutex.atomically do
      let st ← get
      let order := st.nextOrder
      let st1 := st.withSlot source (fun s =>
        { s with exited := true, exitOrder := order })
      set { st1 with active := st1.active - 1, nextOrder := order + 1 }
      pure ())
    pure .accept
  let sourceA : SvcSource :=
    { name := "A", host := "localhost", port := port.toUInt16,
      clock := clockA, handler := handlerFor "A" releaseA, prepare := prepFor "A" }
  let sourceB : SvcSource :=
    { name := "B", host := "localhost", port := port.toUInt16,
      clock := clockB, handler := handlerFor "B" releaseB, prepare := prepFor "B" }
  let opts : SvcOptions :=
    { caFile := some "../channel/fixtures/trusted-ca.pem", concurrency := 1 }
  let host ← expectHostOk
    (← captureHost (AmqpLeanIn.Host.start [sourceA, sourceB] opts))
    "SV2 Host.start"

  let inits ← awaitSessionInits p 2
  let initA ← optionSetup (inits.find? (fun i => i.conn == 1))
    "SV2 session 1 (source A) did not initialize"
  let initB ← optionSetup (inits.find? (fun i => i.conn == 2))
    "SV2 session 2 (source B) did not initialize"
  let st0 ← ioA (mutex.atomically do pure (← get))
  let prepA ← optionSetup st0.a.prepareTid "SV2 source A prepare recorded no owner-lane TID"
  let prepB ← optionSetup st0.b.prepareTid "SV2 source B prepare recorded no owner-lane TID"
  require (st0.a.prepareCount == 1 && st0.b.prepareCount == 1)
    s!"SV2 prepare counts differ: A={st0.a.prepareCount} B={st0.b.prepareCount}"

  pSendLine p s!"SEND 1 {toHex msgD0}"
  expectInboundTagged p 1 0 (be32Tag 0) msgD0 "SV2 A inbound 0"
  waitOption 30000 "SV2 handler A entry" (mutex.atomically do
    let st ← get
    pure (if st.a.entrySeen then some () else none))

  pSendLine p s!"SEND 2 {toHex msgD1}"
  expectInboundTagged p 2 0 (be32Tag 0) msgD1 "SV2 B inbound 0"
  let _ ← waitAccounting host 30000 "SV2 B delivery receipt barrier" (fun rows =>
    match rows with
    | [_, rowB] =>
        rowB.source == "B" &&
        rowB.accounting.receivedUnsettled.any
          (fun e => entryMatches e 1 0 (be32Tag 0) none)
    | _ => false)

  let st1 ← ioA (mutex.atomically do pure (← get))
  require (st1.a.entrySeen && !st1.a.exited)
    s!"SV2 held source A state differs: entry={st1.a.entrySeen} exited={st1.a.exited}"
  require (!st1.b.entrySeen)
    "SV2 handler B entered while handler A was still held under concurrency 1"
  require (st1.active == 1 && st1.maxActive == 1)
    s!"SV2 active/maxActive at receipt barrier differ: active={st1.active} maxActive={st1.maxActive}"

  channelRelease releaseA ()
  waitOption 30000 "SV2 handler B entry after releasing A" (mutex.atomically do
    let st ← get
    pure (if st.b.entrySeen then some () else none))
  let st2 ← ioA (mutex.atomically do pure (← get))
  require (st2.a.exited && st2.b.entrySeen && !st2.b.exited)
    s!"SV2 state after releasing A differs: A.exited={st2.a.exited} B.entrySeen={st2.b.entrySeen} B.exited={st2.b.exited}"
  require (st2.a.exitOrder < st2.b.entryOrder)
    s!"SV2 handler B entered (order {st2.b.entryOrder}) before A exited (order {st2.a.exitOrder})"
  require (st2.active == 1 && st2.maxActive == 1)
    s!"SV2 active/maxActive after B entry differ: active={st2.active} maxActive={st2.maxActive}"

  channelRelease releaseB ()
  waitOption 30000 "SV2 handler B exit" (mutex.atomically do
    let st ← get
    pure (if st.b.exited then some () else none))
  let st3 ← ioA (mutex.atomically do pure (← get))
  require (st3.active == 0 && st3.maxActive == 1)
    s!"SV2 active/maxActive after completion differ: active={st3.active} maxActive={st3.maxActive}"
  require (st3.a.handlerTid != prepA)
    s!"SV2 handler A TID {st3.a.handlerTid} equals source A owner-lane TID {prepA}"
  require (st3.a.handlerTid != prepB)
    s!"SV2 handler A TID {st3.a.handlerTid} equals source B owner-lane TID {prepB}"
  require (st3.b.handlerTid != prepB)
    s!"SV2 handler B TID {st3.b.handlerTid} equals source B owner-lane TID {prepB}"
  require (st3.b.handlerTid != prepA)
    s!"SV2 handler B TID {st3.b.handlerTid} equals source A owner-lane TID {prepA}"
  require (st3.a.payload == msgD0 && st3.b.payload == msgD1)
    "SV2 handler payloads differ from the fixed inbound payloads"
  require (st3.a.entryOrder < st3.a.exitOrder &&
      st3.a.exitOrder < st3.b.entryOrder && st3.b.entryOrder < st3.b.exitOrder)
    s!"SV2 handler order differs: A[{st3.a.entryOrder},{st3.a.exitOrder}] B[{st3.b.entryOrder},{st3.b.exitOrder}]"

  awaitSettlements p [
    { conn := 1, deliveryId := 0, deliveryCount := 1, linkCredit := 1,
      handle := initA.receiverHandle },
    { conn := 2, deliveryId := 0, deliveryCount := 1, linkCredit := 1,
      handle := initB.receiverHandle }
  ] "SV2 settlement"
  let settledRows ← waitAccounting host 30000 "SV2 settled accounting" (fun rows =>
    match rows with
    | [rowA, rowB] =>
        rowA.source == "A" && rowB.source == "B" &&
        rowA.accounting.settled.isEmpty &&
        rowA.accounting.outstanding.isEmpty &&
        rowA.accounting.receivedUnsettled.isEmpty &&
        rowB.accounting.settled.isEmpty &&
        rowB.accounting.outstanding.isEmpty &&
        rowB.accounting.receivedUnsettled.isEmpty
    | _ => false)
  match settledRows with
  | [rowA, rowB] =>
      require (rowA.source == "A" && rowB.source == "B")
        s!"SV2 settled accounting row names differ: {repr ([rowA.source, rowB.source])}"
      require (rowA.accounting.settled.isEmpty &&
          rowA.accounting.outstanding.isEmpty &&
          rowA.accounting.receivedUnsettled.isEmpty)
        s!"SV2 row A ledgers are not empty after settlement: {repr rowA.accounting}"
      require (rowB.accounting.settled.isEmpty &&
          rowB.accounting.outstanding.isEmpty &&
          rowB.accounting.receivedUnsettled.isEmpty)
        s!"SV2 row B ledgers are not empty after settlement: {repr rowB.accounting}"
  | _ => failAssert s!"SV2 expected rows A then B after settlement, got {repr (settledRows.map (fun r => r.source))}"

  pSendLine p "PROBE"
  let stats ← awaitStats p
  require (stats.conns == 2 && stats.attempts == 2)
    s!"SV2 peer STATS attempts={stats.attempts} conns={stats.conns}, expected two sessions"
  expectCloseRows (← captureHost (AmqpLeanIn.Host.close host)) ["A", "B"]
    "SV2 Host.close"
  awaitCloses p [(1, 1, 2), (2, 1, 2)] "SV2 close"

/-! ## SV3 — host receiver credit is granted by window and released only at settlement -/

private structure S3Slot where
  entryCount : Nat := 0
  exitCount : Nat := 0
  handlerTid : UInt64 := 0
  payload : ByteArray := ByteArray.empty

private def scenarioSV3 (_e : Exec) (p : Peer) : EA Unit := do
  let port ← peerPort p
  let clock ← ioA Runtime.HarnessClock.new
  let mutex ← ioA (Std.Mutex.new ({} : S3Slot))
  let release ← ioA (LeanIn.Task.Sync.Channel.new Unit 1)
  let handler : SvcHandler := fun message => do
    let tid ← ioClient (IO.getTID : IO UInt64)
    let payload ←
      match messageData? message with
      | some data => pure data
      | none =>
          throw (.protocol "amqp:internal-error" "unsupported"
            "handler message is not one Data section")
    ioClient (mutex.atomically do
      let st ← get
      set { st with
        entryCount := st.entryCount + 1
        handlerTid := tid
        payload := payload }
      pure ())
    let r ← LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Sync.Channel.recv release)
    match r with
    | .value () => pure ()
    | other =>
        throw (.protocol "amqp:internal-error" "unsupported"
          s!"release channel closed: {repr other}")
    ioClient (mutex.atomically do
      let st ← get
      set { st with exitCount := st.exitCount + 1 }
      pure ())
    pure .accept
  let source : SvcSource :=
    { name := "A", host := "localhost", port := port.toUInt16,
      clock := clock, handler := handler }
  let opts : SvcOptions :=
    { caFile := some "../channel/fixtures/trusted-ca.pem", concurrency := 1 }
  let host ← expectHostOk
    (← captureHost (AmqpLeanIn.Host.start [source] opts))
    "SV3 Host.start"

  let receiverHandle ← expectAttaches p
  expectPeerExact p "CONNECT 1"
  let initial ← expectFlowSent p "SV3 initial Flow"
  requireFlowOnConn initial 1 receiverHandle 0 1 none "SV3 initial Flow"

  pSendLine p s!"SEND 1 {toHex msgD0}"
  expectInboundTagged p 1 0 (be32Tag 0) msgD0 "SV3 inbound 0"
  waitOption 30000 "SV3 handler entry 0" (mutex.atomically do
    let st ← get
    pure (if st.entryCount >= 1 then some () else none))
  let _ ← waitAccounting host 30000 "SV3 delivery 0 received" (fun rows =>
    match rows with
    | [row] =>
        row.source == "A" &&
        row.accounting.receivedUnsettled.any
          (fun e => entryMatches e 1 0 (be32Tag 0) none)
    | _ => false)

  pSendLine p "SYNC 1"
  let syncLine ← peerLine p "SYNCED"
  if !syncLine.startsWith "SYNCED " then
    failAssert s!"SV3: receiver frame observed while handler held: '{syncLine.take 160}'"
  let syncCounts ← optionSetup (parseSyncedLine syncLine)
    s!"SV3 malformed SYNCED line: {syncLine}"
  require (syncCounts.conn == 1 && syncCounts.dispositions == 0 &&
      syncCounts.flows == 1)
    s!"SV3 before release: conn={syncCounts.conn} dispositions={syncCounts.dispositions} flows={syncCounts.flows}, expected conn 1, no disposition, and only the initial Flow"

  channelRelease release ()
  waitOption 30000 "SV3 handler exit 0" (mutex.atomically do
    let st ← get
    pure (if st.exitCount >= 1 then some () else none))
  awaitSettlements p
    [{ conn := 1, deliveryId := 0, deliveryCount := 1, linkCredit := 1,
       handle := receiverHandle }]
    "SV3 settlement 0"

  pSendLine p s!"SEND 1 {toHex msgD1}"
  expectInboundTagged p 1 1 (be32Tag 1) msgD1 "SV3 inbound 1"
  waitOption 30000 "SV3 handler entry 1" (mutex.atomically do
    let st ← get
    pure (if st.entryCount >= 2 then some () else none))
  channelRelease release ()
  waitOption 30000 "SV3 handler exit 1" (mutex.atomically do
    let st ← get
    pure (if st.exitCount >= 2 then some () else none))
  awaitSettlements p
    [{ conn := 1, deliveryId := 1, deliveryCount := 2, linkCredit := 1,
       handle := receiverHandle }]
    "SV3 settlement 1"

  expectCloseRows (← captureHost (AmqpLeanIn.Host.close host)) ["A"]
    "SV3 Host.close"
  awaitCloses p [(1, 2, 3)] "SV3 close"

/-! ## SV4 — one in-flight delivery per link with parallelism across links -/

private structure S4Record where
  tid : UInt64
  payload : ByteArray
  entryOrder : Nat
  exitOrder : Option Nat := none

private structure S4State where
  prepareTidA : Option UInt64 := none
  prepareTidB : Option UInt64 := none
  prepareCountA : Nat := 0
  prepareCountB : Nat := 0
  recordsA : List S4Record := []
  recordsB : List S4Record := []
  active : Nat := 0
  maxActive : Nat := 0
  nextOrder : Nat := 0

private def closeFirstExit (order : Nat) (xs : List S4Record) : List S4Record :=
  match xs with
  | [] => []
  | r :: rest =>
      if r.exitOrder.isNone then { r with exitOrder := some order } :: rest
      else r :: closeFirstExit order rest

private def scenarioSV4 (_e : Exec) (p : Peer) : EA Unit := do
  let port ← peerPort p
  let clockA ← ioA Runtime.HarnessClock.new
  let clockB ← ioA Runtime.HarnessClock.new
  let mutex ← ioA (Std.Mutex.new ({} : S4State))
  let releaseA ← ioA (LeanIn.Task.Sync.Channel.new Unit 1)
  let releaseB ← ioA (LeanIn.Task.Sync.Channel.new Unit 1)
  let prepFor (source : String) : SSupervisor → LeanIn.Task.EAsync ClientError Unit :=
    fun _ => do
      let tid ← ioClient (IO.getTID : IO UInt64)
      ioClient (mutex.atomically do
        let st ← get
        if source == "A" then
          set { st with
            prepareTidA := some tid
            prepareCountA := st.prepareCountA + 1 }
        else
          set { st with
            prepareTidB := some tid
            prepareCountB := st.prepareCountB + 1 }
        pure ())
  let handlerFor (source : String)
      (release : LeanIn.Task.Sync.Channel Unit) : SvcHandler := fun message => do
    let tid ← ioClient (IO.getTID : IO UInt64)
    let payload ←
      match messageData? message with
      | some data => pure data
      | none =>
          throw (.protocol "amqp:internal-error" "unsupported"
            "handler message is not one Data section")
    ioClient (mutex.atomically do
      let st ← get
      let order := st.nextOrder
      let entry : S4Record :=
        { tid := tid, payload := payload, entryOrder := order }
      let st1 :=
        if source == "A" then { st with recordsA := st.recordsA ++ [entry] }
        else { st with recordsB := st.recordsB ++ [entry] }
      let active := st1.active + 1
      set { st1 with
        active := active
        maxActive := max st1.maxActive active
        nextOrder := order + 1 }
      pure ())
    let r ← LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Sync.Channel.recv release)
    match r with
    | .value () => pure ()
    | other =>
        throw (.protocol "amqp:internal-error" "unsupported"
          s!"release channel closed: {repr other}")
    ioClient (mutex.atomically do
      let st ← get
      let order := st.nextOrder
      let st1 :=
        if source == "A" then { st with recordsA := closeFirstExit order st.recordsA }
        else { st with recordsB := closeFirstExit order st.recordsB }
      set { st1 with active := st1.active - 1, nextOrder := order + 1 }
      pure ())
    pure .accept
  let sourceA : SvcSource :=
    { name := "A", host := "localhost", port := port.toUInt16,
      clock := clockA, handler := handlerFor "A" releaseA, prepare := prepFor "A" }
  let sourceB : SvcSource :=
    { name := "B", host := "localhost", port := port.toUInt16,
      clock := clockB, handler := handlerFor "B" releaseB, prepare := prepFor "B" }
  let opts : SvcOptions :=
    { caFile := some "../channel/fixtures/trusted-ca.pem", concurrency := 2 }
  let host ← expectHostOk
    (← captureHost (AmqpLeanIn.Host.start [sourceA, sourceB] opts))
    "SV4 Host.start"

  let inits ← awaitSessionInits p 2
  let initA ← optionSetup (inits.find? (fun i => i.conn == 1))
    "SV4 session 1 (source A) did not initialize"
  let initB ← optionSetup (inits.find? (fun i => i.conn == 2))
    "SV4 session 2 (source B) did not initialize"
  let stPrep ← ioA (mutex.atomically do pure (← get))
  let prepA ← optionSetup stPrep.prepareTidA
    "SV4 source A prepare recorded no owner-lane TID"
  let prepB ← optionSetup stPrep.prepareTidB
    "SV4 source B prepare recorded no owner-lane TID"
  require (stPrep.prepareCountA == 1 && stPrep.prepareCountB == 1)
    s!"SV4 prepare counts differ: A={stPrep.prepareCountA} B={stPrep.prepareCountB}"

  pSendLine p s!"SEND 1 {toHex msgD0}"
  expectInboundTagged p 1 0 (be32Tag 0) msgD0 "SV4 A inbound 0"
  pSendLine p s!"SEND 2 {toHex msgD1}"
  expectInboundTagged p 2 0 (be32Tag 0) msgD1 "SV4 B inbound 0"
  waitOption 30000 "SV4 A0 and B0 handler entries" (mutex.atomically do
    let st ← get
    pure (if st.recordsA.length >= 1 && st.recordsB.length >= 1 then some () else none))

  let st1 ← ioA (mutex.atomically do pure (← get))
  let a0 ← optionSetup st1.recordsA.head? "SV4 missing A0 handler record"
  let b0 ← optionSetup st1.recordsB.head? "SV4 missing B0 handler record"
  require (a0.exitOrder.isNone && b0.exitOrder.isNone)
    "SV4 a handler exited before both held entries were released"
  require (st1.active == 2 && st1.maxActive == 2)
    s!"SV4 cross-link overlap differs: active={st1.active} maxActive={st1.maxActive}, expected 2 and 2"
  require (a0.tid != b0.tid)
    s!"SV4 A0 and B0 handlers share worker TID {a0.tid}"
  require (a0.tid != prepA)
    s!"SV4 A0 handler TID {a0.tid} equals source A owner-lane TID {prepA}"
  require (b0.tid != prepB)
    s!"SV4 B0 handler TID {b0.tid} equals source B owner-lane TID {prepB}"
  require (a0.payload == msgD0 && b0.payload == msgD1)
    "SV4 A0/B0 handler payloads differ from the fixed inbound payloads"

  channelRelease releaseA ()
  channelRelease releaseB ()
  waitOption 30000 "SV4 A0 and B0 handler exits" (mutex.atomically do
    let st ← get
    let aExited :=
      match st.recordsA.head? with
      | some r => r.exitOrder.isSome
      | none => false
    let bExited :=
      match st.recordsB.head? with
      | some r => r.exitOrder.isSome
      | none => false
    pure (if aExited && bExited then some () else none))
  awaitSettlements p [
    { conn := 1, deliveryId := 0, deliveryCount := 1, linkCredit := 1,
      handle := initA.receiverHandle },
    { conn := 2, deliveryId := 0, deliveryCount := 1, linkCredit := 1,
      handle := initB.receiverHandle }
  ] "SV4 settlement A0/B0"

  pSendLine p s!"SEND 1 {toHex msgD2}"
  expectInboundTagged p 1 1 (be32Tag 1) msgD2 "SV4 A inbound 1"
  waitOption 30000 "SV4 A1 handler entry" (mutex.atomically do
    let st ← get
    pure (if st.recordsA.length >= 2 then some () else none))
  let st3 ← ioA (mutex.atomically do pure (← get))
  let a0Mid ← optionSetup st3.recordsA.head? "SV4 missing A0 handler record"
  let a1 ← match st3.recordsA with
    | [_, second] => pure second
    | _ => failAssert s!"SV4 expected two A handler records, got {st3.recordsA.length}"
  let a0MidExit ← optionSetup a0Mid.exitOrder "SV4 A0 did not exit before A1 entry"
  require (a1.exitOrder.isNone)
    "SV4 A1 exited before release"
  require (a1.entryOrder > a0MidExit)
    s!"SV4 A1 entered (order {a1.entryOrder}) before A0 exited (order {a0MidExit})"
  require (st3.active == 1 && st3.maxActive == 2)
    s!"SV4 active/maxActive at A1 entry differ: active={st3.active} maxActive={st3.maxActive}"
  require (a1.tid != prepA)
    s!"SV4 A1 handler TID {a1.tid} equals source A owner-lane TID {prepA}"
  require (a1.payload == msgD2)
    "SV4 A1 handler payload differs from the fixed inbound payload"

  channelRelease releaseA ()
  waitOption 30000 "SV4 A1 handler exit" (mutex.atomically do
    let st ← get
    let a1Exited :=
      match st.recordsA with
      | [_, r] => r.exitOrder.isSome
      | _ => false
    pure (if a1Exited then some () else none))
  awaitSettlements p
    [{ conn := 1, deliveryId := 1, deliveryCount := 2, linkCredit := 1,
       handle := initA.receiverHandle }]
    "SV4 settlement A1"

  let st4 ← ioA (mutex.atomically do pure (← get))
  let a0f ← optionSetup st4.recordsA.head? "SV4 missing final A0 handler record"
  let b0f ← optionSetup st4.recordsB.head? "SV4 missing final B0 handler record"
  let a1f ← match st4.recordsA with
    | [_, second] => pure second
    | _ => failAssert s!"SV4 expected two final A handler records, got {st4.recordsA.length}"
  let a0Exit ← optionSetup a0f.exitOrder "SV4 A0 never exited"
  let b0Exit ← optionSetup b0f.exitOrder "SV4 B0 never exited"
  let a1Exit ← optionSetup a1f.exitOrder "SV4 A1 never exited"
  require (st4.active == 0 && st4.maxActive == 2)
    s!"SV4 final active/maxActive differ: active={st4.active} maxActive={st4.maxActive}"
  require (a0f.entryOrder < b0Exit && b0f.entryOrder < a0Exit)
    s!"SV4 A0/B0 entries and exits do not overlap: A0[{a0f.entryOrder},{a0Exit}] B0[{b0f.entryOrder},{b0Exit}]"
  require (a0Exit < a1f.entryOrder && a1f.entryOrder < a1Exit)
    s!"SV4 A per-link order differs: A0 exit {a0Exit}, A1 entry {a1f.entryOrder}, A1 exit {a1Exit}"
  require (a1f.tid != prepA)
    s!"SV4 A1 handler TID {a1f.tid} equals source A owner-lane TID {prepA}"

  let settledRows ← waitAccounting host 30000 "SV4 settled accounting" (fun rows =>
    match rows with
    | [rowA, rowB] =>
        rowA.source == "A" && rowB.source == "B" &&
        rowA.accounting.settled.isEmpty &&
        rowA.accounting.outstanding.isEmpty &&
        rowA.accounting.receivedUnsettled.isEmpty &&
        rowB.accounting.settled.isEmpty &&
        rowB.accounting.outstanding.isEmpty &&
        rowB.accounting.receivedUnsettled.isEmpty
    | _ => false)
  match settledRows with
  | [rowA, rowB] =>
      require (rowA.source == "A" && rowB.source == "B")
        s!"SV4 settled accounting row names differ: {repr ([rowA.source, rowB.source])}"
      require (rowA.accounting.settled.isEmpty &&
          rowA.accounting.outstanding.isEmpty &&
          rowA.accounting.receivedUnsettled.isEmpty)
        s!"SV4 row A ledgers are not empty after settlement: {repr rowA.accounting}"
      require (rowB.accounting.settled.isEmpty &&
          rowB.accounting.outstanding.isEmpty &&
          rowB.accounting.receivedUnsettled.isEmpty)
        s!"SV4 row B ledgers are not empty after settlement: {repr rowB.accounting}"
  | _ => failAssert s!"SV4 expected rows A then B after settlement, got {repr (settledRows.map (fun r => r.source))}"
  pSendLine p "PROBE"
  let stats ← awaitStats p
  require (stats.conns == 2 && stats.attempts == 2)
    s!"SV4 peer STATS attempts={stats.attempts} conns={stats.conns}, expected two sessions"
  expectCloseRows (← captureHost (AmqpLeanIn.Host.close host)) ["A", "B"]
    "SV4 Host.close"
  awaitCloses p [(1, 2, 3), (2, 1, 2)] "SV4 close"

private def awaitSettlementState (p : Peer) (conn deliveryId deliveryCount
    linkCredit handle : Nat) (state : String) (what : String) : EA Unit := do
  let mut disp : Option DispInfo := none
  let mut flow : Option FlowInfo := none
  for _ in [0:2] do
    let line ← peerLine p what
    if line.startsWith "P1_DISPOSITION " then
      match parseDispositionLine line with
      | some d => disp := some d
      | none => failSetup s!"{what}: malformed P1_DISPOSITION line: {line}"
    else if line.startsWith "FLOW_SENT " then
      match parseFlowSentLine line with
      | some f => flow := some f
      | none => failSetup s!"{what}: malformed FLOW_SENT line: {line}"
    else
      failAssert s!"{what}: expected a disposition or Flow line, got '{line.take 160}'"
  match disp, flow with
  | some d, some f =>
      require (d.conn == some conn && d.role == "receiver" &&
          d.first == deliveryId && d.last == deliveryId &&
          d.settled && d.state == state)
        s!"{what}: disposition differs for delivery {deliveryId}: conn={repr d.conn} role={d.role} first={d.first} last={d.last} settled={d.settled} state={d.state}, expected receiver settled {state} bound to {deliveryId}"
      require (f.conn == some conn && f.handle == handle &&
          f.deliveryCount == deliveryCount && f.linkCredit == linkCredit &&
          f.drain != some true)
        s!"{what}: replenishing Flow differs: conn={repr f.conn} handle={f.handle} delivery-count={f.deliveryCount} link-credit={f.linkCredit} drain={repr f.drain}, expected conn={conn} handle={handle} delivery-count={deliveryCount} link-credit={linkCredit} not-draining"
  | _, _ =>
      failAssert s!"{what}: expected one disposition and one Flow"

/-! ## SV5/SV6 — handler-returned release and reject decisions, and fault handling -/

private structure DecisionRecord where
  message : CMessage
  payload : ByteArray

private structure DecisionState where
  records : List DecisionRecord := []
  typedThrows : Nat := 0

private def decisionHandlerPayload (message : CMessage) :
    LeanIn.Task.EAsync ClientError ByteArray := do
  match messageData? message with
  | some data => pure data
  | none =>
      throw (.protocol "amqp:internal-error" "unsupported"
        "handler message is not one Data section")

private def sv6Condition : String := "synthetic:service-reject"
private def sv6Description : String := "synthetic service rejection"

private def expectRejectedSettlement (p : Peer) (conn deliveryId deliveryCount
    linkCredit handle : Nat) (condition description : String)
    (what : String) : EA Unit := do
  let mut disp : Option DispDetail := none
  let mut flow : Option FlowInfo := none
  for _ in [0:2] do
    let line ← peerLine p what
    if line.startsWith "P1_DISPOSITION " then
      match parseDispositionDetail line with
      | some d => disp := some d
      | none => failSetup s!"{what}: malformed P1_DISPOSITION line: {line}"
    else if line.startsWith "FLOW_SENT " then
      match parseFlowSentLine line with
      | some f => flow := some f
      | none => failSetup s!"{what}: malformed FLOW_SENT line: {line}"
    else
      failAssert s!"{what}: expected a disposition or Flow line, got '{line.take 160}'"
  match disp, flow with
  | some d, some f => do
      require (d.conn == some conn && d.role == "receiver" &&
          d.first == deliveryId && d.last == deliveryId &&
          d.settled && d.state == "rejected")
        s!"{what}: disposition differs for delivery {deliveryId}: conn={repr d.conn} role={d.role} first={d.first} last={d.last} settled={d.settled} state={d.state}, expected receiver settled rejected bound to {deliveryId}"
      require (d.rejectedFields == "1")
        s!"{what}: rejected_fields is {d.rejectedFields}, expected 1"
      require (d.errorFields == "2")
        s!"{what}: error_fields is {d.errorFields}, expected 2"
      require (d.errorCondition == s!"sym:{condition}")
        s!"{what}: error_condition is {d.errorCondition}, expected sym:{condition}"
      require (d.errorDescription == s!"str:{description}")
        s!"{what}: error_description is {d.errorDescription}, expected str:{description}"
      require (d.info == "absent")
        s!"{what}: info is {d.info}, expected absent"
      require (f.conn == some conn && f.handle == handle &&
          f.deliveryCount == deliveryCount && f.linkCredit == linkCredit &&
          f.drain != some true)
        s!"{what}: replenishing Flow differs: conn={repr f.conn} handle={f.handle} delivery-count={f.deliveryCount} link-credit={f.linkCredit} drain={repr f.drain}, expected conn={conn} handle={handle} delivery-count={deliveryCount} link-credit={linkCredit} not-draining"
  | _, _ =>
      failAssert s!"{what}: expected one disposition and one Flow"

private partial def awaitCloseWithDispositions (p : Peer) (what : String) :
    EA (List DispInfo × CloseCounts) := do
  let rec go (disps : List DispInfo) : EA (List DispInfo × CloseCounts) := do
    let line ← peerLine p what
    if line.startsWith "P1_DISPOSITION " then do
      let d ← optionSetup (parseDispositionLine line)
        s!"{what}: malformed P1_DISPOSITION line: {line}"
      go (disps ++ [d])
    else if line.startsWith "FLOW_SENT " then
      go disps
    else if line.startsWith "CLOSE_RECEIVED " then do
      let c ← optionSetup (parseCloseReceivedLine line)
        s!"{what}: malformed CLOSE_RECEIVED line: {line}"
      pure (disps, c)
    else
      failAssert s!"{what}: expected disposition, Flow, or CLOSE_RECEIVED, got '{line.take 160}'"
  go []

private def scenarioSV5 (_e : Exec) (p : Peer) : EA Unit := do
  let port ← peerPort p
  let clock ← ioA Runtime.HarnessClock.new
  let mutex ← ioA (Std.Mutex.new ({} : DecisionState))
  let handler : SvcHandler := fun message => do
    let payload ← decisionHandlerPayload message
    ioClient (mutex.atomically do
      let st ← get
      let record : DecisionRecord := { message := message, payload := payload }
      set { st with records := st.records ++ [record] }
      pure ())
    if payload == msgD0 then pure .accept
    else if payload == msgD1 then pure .release
    else
      throw (.protocol "amqp:internal-error" "unsupported"
        "unexpected handler payload")
  let source : SvcSource :=
    { name := "A", host := "localhost", port := port.toUInt16,
      clock := clock, handler := handler }
  let opts : SvcOptions :=
    { caFile := some "../channel/fixtures/trusted-ca.pem",
      concurrency := 1 }
  let host ← expectHostOk
    (← captureHost (AmqpLeanIn.Host.start [source] opts))
    "SV5 Host.start"
  let receiverHandle ← expectAttaches p
  expectPeerExact p "CONNECT 1"
  let initial ← expectFlowSent p "SV5 initial Flow"
  requireFlowOnConn initial 1 receiverHandle 0 1 none "SV5 initial Flow"

  pSendLine p s!"SEND 1 {toHex msgD0}"
  expectInboundTagged p 1 0 (be32Tag 0) msgD0 "SV5 control inbound 0"
  waitOption 30000 "SV5 control handler record" (mutex.atomically do
    let st ← get
    pure (if st.records.length >= 1 then some () else none))
  let stControl ← ioA (mutex.atomically do pure (← get))
  let controlRecord ←
    match stControl.records with
    | [r] => pure r
    | _ => failAssert s!"SV5 expected one control handler record, got {stControl.records.length}"
  require (controlRecord.payload == msgD0)
    "SV5 control handler payload differs from MSG_D0"
  require (controlRecord.message == dataMessage msgD0)
    "SV5 control handler message differs from the exact MSG_D0 Data message"
  require (stControl.typedThrows == 0)
    s!"SV5 control handler threw typed config {stControl.typedThrows} time(s)"
  awaitSettlementState p 1 0 1 1 receiverHandle "accepted"
    "SV5 control settlement"

  pSendLine p s!"SEND 1 {toHex msgD1}"
  expectInboundTagged p 1 1 (be32Tag 1) msgD1 "SV5 release inbound 1"
  waitOption 30000 "SV5 release handler record" (mutex.atomically do
    let st ← get
    pure (if st.records.length >= 2 then some () else none))
  let stRelease ← ioA (mutex.atomically do pure (← get))
  let releaseRecord ←
    match stRelease.records with
    | [_, r] => pure r
    | _ => failAssert s!"SV5 expected two handler records, got {stRelease.records.length}"
  require (releaseRecord.payload == msgD1)
    "SV5 release handler payload differs from MSG_D1"
  require (releaseRecord.message == dataMessage msgD1)
    "SV5 release handler message differs from the exact MSG_D1 Data message"
  require (stRelease.typedThrows == 0)
    s!"SV5 release handler threw typed config {stRelease.typedThrows} time(s)"
  awaitSettlementState p 1 1 2 1 receiverHandle "released"
    "SV5 release decision settlement"

  let rows ← waitAccounting host 30000 "SV5 settled accounting" (fun rows =>
    match rows with
    | [row] =>
        row.source == "A" &&
        row.accounting.settled.isEmpty &&
        row.accounting.outstanding.isEmpty &&
        row.accounting.receivedUnsettled.isEmpty
    | _ => false)
  match rows with
  | [row] =>
      require (row.source == "A")
        s!"SV5 accounting row source is '{row.source}', expected A"
      require (row.accounting.settled.isEmpty &&
          row.accounting.outstanding.isEmpty &&
          row.accounting.receivedUnsettled.isEmpty)
        s!"SV5 row A ledgers are not empty after settlement: {repr row.accounting}"
  | _ => failAssert s!"SV5 expected one accounting row, got {rows.length}"

  expectCloseRows (← captureHost (AmqpLeanIn.Host.close host)) ["A"]
    "SV5 Host.close"
  let closeLine ← peerLine p "SV5 CLOSE_RECEIVED"
  require (closeLine.startsWith "CLOSE_RECEIVED ")
    s!"SV5 expected CLOSE_RECEIVED, got '{closeLine.take 160}'"
  let closeCounts ← optionSetup (parseCloseReceivedLine closeLine)
    s!"SV5 malformed CLOSE_RECEIVED line: {closeLine}"
  require (closeCounts.conn == 1)
    s!"SV5 CLOSE_RECEIVED conn {closeCounts.conn} differs from 1"
  require (closeCounts.dispositions == 2)
    s!"SV5 CLOSE_RECEIVED dispositions={closeCounts.dispositions}, expected exactly 2 (control accepted and release decision, no extra disposition)"
  pSendLine p "PROBE"
  let stats ← awaitStats p
  require (stats.attempts == 1 && stats.conns == 1)
    s!"SV5 peer STATS attempts={stats.attempts} conns={stats.conns}, expected one session"
  require (stats.dispositions == 2)
    s!"SV5 peer STATS dispositions={stats.dispositions}, expected exactly 2 (control accepted and release decision, no extra disposition)"

private def scenarioSV6 (_e : Exec) (p : Peer) : EA Unit := do
  let port ← peerPort p
  let clock ← ioA Runtime.HarnessClock.new
  let mutex ← ioA (Std.Mutex.new ({} : DecisionState))
  let handler : SvcHandler := fun message => do
    let payload ← decisionHandlerPayload message
    ioClient (mutex.atomically do
      let st ← get
      let typedThrows := if payload == msgD2 then st.typedThrows + 1 else st.typedThrows
      let record : DecisionRecord := { message := message, payload := payload }
      set { st with
        records := st.records ++ [record]
        typedThrows := typedThrows }
      pure ())
    if payload == msgD0 then pure .accept
    else if payload == msgD1 then pure (.reject sv6Condition sv6Description)
    else if payload == msgD2 then throw .config
    else
      throw (.protocol "amqp:internal-error" "unsupported"
        "unexpected handler payload")
  let source : SvcSource :=
    { name := "A", host := "localhost", port := port.toUInt16,
      clock := clock, handler := handler }
  let opts : SvcOptions :=
    { caFile := some "../channel/fixtures/trusted-ca.pem",
      concurrency := 1 }
  let host ← expectHostOk
    (← captureHost (AmqpLeanIn.Host.start [source] opts))
    "SV6 Host.start"
  let receiverHandle ← expectAttaches p
  expectPeerExact p "CONNECT 1"
  let initial ← expectFlowSent p "SV6 initial Flow"
  requireFlowOnConn initial 1 receiverHandle 0 1 none "SV6 initial Flow"

  pSendLine p s!"SEND 1 {toHex msgD0}"
  expectInboundTagged p 1 0 (be32Tag 0) msgD0 "SV6 control inbound 0"
  waitOption 30000 "SV6 control handler record" (mutex.atomically do
    let st ← get
    pure (if st.records.length >= 1 then some () else none))
  let stControl ← ioA (mutex.atomically do pure (← get))
  let controlRecord ←
    match stControl.records with
    | [r] => pure r
    | _ => failAssert s!"SV6 expected one control handler record, got {stControl.records.length}"
  require (controlRecord.payload == msgD0)
    "SV6 control handler payload differs from MSG_D0"
  require (controlRecord.message == dataMessage msgD0)
    "SV6 control handler message differs from the exact MSG_D0 Data message"
  require (stControl.typedThrows == 0)
    s!"SV6 control handler threw typed config {stControl.typedThrows} time(s)"
  awaitSettlementState p 1 0 1 1 receiverHandle "accepted"
    "SV6 control settlement"

  pSendLine p s!"SEND 1 {toHex msgD1}"
  expectInboundTagged p 1 1 (be32Tag 1) msgD1 "SV6 reject inbound 1"
  waitOption 30000 "SV6 reject handler record" (mutex.atomically do
    let st ← get
    pure (if st.records.length >= 2 then some () else none))
  let stReject ← ioA (mutex.atomically do pure (← get))
  let rejectRecord ←
    match stReject.records with
    | [_, r] => pure r
    | _ => failAssert s!"SV6 expected two handler records, got {stReject.records.length}"
  require (rejectRecord.payload == msgD1)
    "SV6 reject handler payload differs from MSG_D1"
  require (rejectRecord.message == dataMessage msgD1)
    "SV6 reject handler message differs from the exact MSG_D1 Data message"
  require (stReject.typedThrows == 0)
    s!"SV6 reject handler threw typed config {stReject.typedThrows} time(s)"
  expectRejectedSettlement p 1 1 2 1 receiverHandle sv6Condition sv6Description
    "SV6 reject decision settlement"

  pSendLine p s!"SEND 1 {toHex msgD2}"
  expectInboundTagged p 1 2 (be32Tag 2) msgD2 "SV6 fault inbound 2"
  waitOption 30000 "SV6 fault handler record" (mutex.atomically do
    let st ← get
    pure (if st.records.length >= 3 && st.typedThrows >= 1 then some () else none))
  let stFault ← ioA (mutex.atomically do pure (← get))
  let faultRecord ←
    match stFault.records with
    | [_, _, r] => pure r
    | _ => failAssert s!"SV6 expected three handler records, got {stFault.records.length}"
  require (faultRecord.payload == msgD2)
    "SV6 fault handler payload differs from MSG_D2"
  require (faultRecord.message == dataMessage msgD2)
    "SV6 fault handler message differs from the exact MSG_D2 Data message"
  require (stFault.typedThrows == 1)
    s!"SV6 handler threw config {stFault.typedThrows} time(s), expected typed Client.Error.config exactly once"

  expectCloseRows (← captureHost (AmqpLeanIn.Host.close host)) ["A"]
    "SV6 Host.close"
  let (faultDisps, closeCounts) ← awaitCloseWithDispositions p "SV6 close"
  match faultDisps with
  | [] => pure ()
  | [d] =>
      require (d.conn == some 1 && d.role == "receiver" &&
          d.first == 2 && d.last == 2 && d.settled &&
          d.state == "released")
        s!"SV6 fault delivery 2 disposition differs: conn={repr d.conn} role={d.role} first={d.first} last={d.last} settled={d.settled} state={d.state}, expected receiver settled released bound to 2 and never accepted or rejected"
  | _ => failAssert s!"SV6 fault delivery 2 has {faultDisps.length} dispositions, expected none or one released"
  require (closeCounts.conn == 1)
    s!"SV6 CLOSE_RECEIVED conn {closeCounts.conn} differs from 1"
  let expectedCounts := 2 + faultDisps.length
  require (closeCounts.dispositions == expectedCounts)
    s!"SV6 CLOSE_RECEIVED dispositions={closeCounts.dispositions}, expected {expectedCounts} (control and rejected decisions plus fault released or absent)"
  pSendLine p "PROBE"
  let stats ← awaitStats p
  require (stats.attempts == 1 && stats.conns == 1)
    s!"SV6 peer STATS attempts={stats.attempts} conns={stats.conns}, expected one session"
  require (stats.dispositions == expectedCounts)
    s!"SV6 peer STATS dispositions={stats.dispositions}, expected {expectedCounts} (control and rejected decisions plus fault released or absent)"

/-! ## SV7 — deferred settlement decision is preserved across the handoff -/

private structure S7Record where
  tid : UInt64
  message : CMessage
  payload : ByteArray

private structure S7State where
  prepareCount : Nat := 0
  prepareTid : Option UInt64 := none
  handlerEntry : Option S7Record := none

private def sv7SendOnce (sup : SSupervisor)
    (requests : LeanIn.Task.Sync.Channel CMessage)
    (replies : LeanIn.Task.Sync.Channel Nat) :
    LeanIn.Task.EAsync ClientError Unit := do
  let req ← LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Sync.Channel.recv requests)
  match req with
  | .value message =>
      let res ← captureIn (AmqpLeanIn.Supervisor.send sup message)
      match res with
      | .ok id =>
          let sent ← LeanIn.Task.EAsync.ofAsync
            (LeanIn.Task.Sync.Channel.send replies id)
          match sent with
          | .sent => pure ()
          | other =>
              throw (.protocol "amqp:internal-error" "unsupported"
                s!"SV7 reply channel send returned {repr other}")
      | .error err => throw (supErrToClient err)
  | other =>
      throw (.protocol "amqp:internal-error" "unsupported"
        s!"SV7 request channel recv returned {repr other}")

private def sv7Helper (sup : SSupervisor)
    (requests : LeanIn.Task.Sync.Channel CMessage)
    (replies : LeanIn.Task.Sync.Channel Nat) :
    LeanIn.Task.EAsync ClientError Unit := do
  sv7SendOnce sup requests replies
  sv7SendOnce sup requests replies

private def awaitOutboundBarrier (p : Peer) (expectedPayload : ByteArray)
    (what : String) : EA (Nat × ByteArray) := do
  let line ← peerLine p what
  require (line.startsWith "OUTBOUND ")
    s!"{what}: expected OUTBOUND for barrier Transfer, got '{line.take 160}'"
  match parseOutboundLine line with
  | some (id, tag, fmt, data, others) => do
      require (fmt == 0)
        s!"{what}: OUTBOUND message format {fmt} differs from 0"
      require (others == 0)
        s!"{what}: OUTBOUND carries {others} non-Data section(s)"
      require (data == expectedPayload)
        s!"{what}: OUTBOUND payload differs from the fixed barrier payload"
      pure (id, tag)
  | none => failSetup s!"{what}: malformed OUTBOUND line: {line}"

private def awaitBarrierDispositionSent (p : Peer) (deliveryId : Nat)
    (what : String) : EA Unit := do
  let line ← peerLine p what
  require (line.startsWith "DISPOSITION_SENT ")
    s!"{what}: expected DISPOSITION_SENT, got '{line.take 160}'"
  let d ← optionSetup (parseDispositionSentLine line)
    s!"{what}: malformed DISPOSITION_SENT line: {line}"
  require (d.role == "receiver" && d.first == deliveryId &&
      d.last == deliveryId && d.settled &&
      d.state == outcomeMarker "accepted")
    s!"{what}: peer settlement disposition differs for barrier {deliveryId}: role={d.role} first={d.first} last={d.last} settled={d.settled} state={d.state}"

private def awaitBarrierSnapshot (p : Peer) (index : Nat)
    (what : String) : EA BarrierInfo := do
  let line ← peerLine p what
  require (line.startsWith "BARRIER ")
    s!"{what}: expected BARRIER snapshot, got '{line.take 160}'"
  let b ← optionSetup (parseBarrierLine line)
    s!"{what}: malformed BARRIER line: {line}"
  require (b.index == index)
    s!"{what}: BARRIER index {b.index} differs from {index}"
  require (b.count == b.entries.length)
    s!"{what}: BARRIER count {b.count} differs from its {b.entries.length} entries"
  pure b

private def scenarioSV7 (_e : Exec) (p : Peer) : EA Unit := do
  let port ← peerPort p
  let clock ← ioA Runtime.HarnessClock.new
  let stateMutex ← ioA (Std.Mutex.new ({} : S7State))
  let requestChannel ←
    ioA (LeanIn.Task.Sync.Channel.new CMessage 1)
  let replyChannel ←
    ioA (LeanIn.Task.Sync.Channel.new Nat 1)
  let release ← ioA (LeanIn.Task.Sync.Channel.new Unit 1)
  let prepare : SSupervisor → LeanIn.Task.EAsync ClientError Unit := fun sup => do
    let tid ← ioClient (IO.getTID : IO UInt64)
    ioClient (stateMutex.atomically do
      let st ← get
      set { st with
        prepareCount := st.prepareCount + 1
        prepareTid := some tid }
      pure ())
    let _ ← LeanIn.Task.MonadAsync.spawn
      (sv7Helper sup requestChannel replyChannel)
    pure ()
  let handler : SvcHandler := fun message => do
    let tid ← ioClient (IO.getTID : IO UInt64)
    let payload ←
      match messageData? message with
      | some data => pure data
      | none =>
          throw (.protocol "amqp:internal-error" "unsupported"
            "handler message is not one Data section")
    ioClient (stateMutex.atomically do
      let st ← get
      let entry : S7Record :=
        { tid := tid, message := message, payload := payload }
      set { st with handlerEntry := some entry }
      pure ())
    let r ← LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Sync.Channel.recv release)
    match r with
    | .value () => pure .accept
    | other =>
        throw (.protocol "amqp:internal-error" "unsupported"
          s!"SV7 release channel closed: {repr other}")
  let source : SvcSource :=
    { name := "A", host := "localhost", port := port.toUInt16,
      clock := clock, handler := handler, prepare := prepare }
  let opts : SvcOptions :=
    { caFile := some "../channel/fixtures/trusted-ca.pem", concurrency := 1 }
  let host ← expectHostOk
    (← captureHost (AmqpLeanIn.Host.start [source] opts))
    "SV7 Host.start"

  let receiverHandle ← expectAttaches p
  expectPeerExact p "CONNECT 1"
  let initial ← expectFlowSent p "SV7 initial Flow"
  requireFlowOnConn initial 1 receiverHandle 0 1 none "SV7 initial Flow"

  let stStart ← ioA (stateMutex.atomically do pure (← get))
  require (stStart.prepareCount == 1)
    s!"SV7 prepare ran {stStart.prepareCount} time(s), expected exactly once"
  let prepTid ← optionSetup stStart.prepareTid
    "SV7 prepare recorded no owner-lane TID"

  pSendLine p s!"SEND 1 {toHex msgD0}"
  expectInboundTagged p 1 0 (be32Tag 0) msgD0 "SV7 inbound 0"
  waitOption 30000 "SV7 handler entry" (stateMutex.atomically do
    let st ← get
    pure (if st.handlerEntry.isSome then some () else none))
  let entryOpt ← ioA (stateMutex.atomically do
    let st ← get
    pure st.handlerEntry)
  let entry ← optionSetup entryOpt "SV7 handler entry record missing"
  require (entry.payload == msgD0)
    s!"SV7 handler payload differs from the inbound Data payload: {toHex entry.payload}"
  require (entry.message == dataMessage msgD0)
    "SV7 handler message differs from the exact inbound Data message"
  require (entry.tid != prepTid)
    s!"SV7 handler TID {entry.tid} equals prepare owner-lane TID {prepTid}"

  channelRelease requestChannel (dataMessage msgD1)
  let (outId0, outTag0) ← awaitOutboundBarrier p msgD1 "SV7 barrier 0 OUTBOUND"
  let reply0 ← channelRecv replyChannel
  require (outId0 == 0)
    s!"SV7 barrier 0 OUTBOUND delivery id {outId0} differs from 0"
  require (outTag0 == be32Tag outId0)
    s!"SV7 barrier 0 OUTBOUND tag differs from big-endian delivery id {outId0}"
  require (reply0 == outId0)
    s!"SV7 barrier 0 helper send returned delivery id {reply0}, peer OUTBOUND reported {outId0}"
  awaitBarrierDispositionSent p outId0 "SV7 barrier 0 DISPOSITION_SENT"
  let snap0 ← awaitBarrierSnapshot p 0 "SV7 barrier 0 snapshot"
  require (snap0.count == 0 && snap0.entries.isEmpty)
    s!"SV7 barrier 0 snapshot has receiver dispositions before the handoff returned: count={snap0.count} entries={repr snap0.entries}"
  require (!snap0.entries.any (fun d => d.role == "receiver" &&
      d.first == 0 && d.last == 0))
    "SV7 barrier 0 snapshot contains a receiver disposition for inbound delivery 0"

  channelRelease release ()
  awaitSettlements p
    [{ conn := 1, deliveryId := 0, deliveryCount := 1, linkCredit := 1,
       handle := receiverHandle }]
    "SV7 inbound settlement"

  channelRelease requestChannel (dataMessage msgD2)
  let (outId1, outTag1) ← awaitOutboundBarrier p msgD2 "SV7 barrier 1 OUTBOUND"
  let reply1 ← channelRecv replyChannel
  require (outId1 == 1)
    s!"SV7 barrier 1 OUTBOUND delivery id {outId1} differs from 1"
  require (outTag1 == be32Tag outId1)
    s!"SV7 barrier 1 OUTBOUND tag differs from big-endian delivery id {outId1}"
  require (reply1 == outId1)
    s!"SV7 barrier 1 helper send returned delivery id {reply1}, peer OUTBOUND reported {outId1}"
  awaitBarrierDispositionSent p outId1 "SV7 barrier 1 DISPOSITION_SENT"
  let snap1 ← awaitBarrierSnapshot p 1 "SV7 barrier 1 snapshot"
  require (snap1.count == 1 && snap1.entries.length == 1)
    s!"SV7 barrier 1 snapshot count differs: count={snap1.count} entries={repr snap1.entries}"
  match snap1.entries with
  | [d] =>
      require (d.role == "receiver" && d.first == 0 && d.last == 0 &&
          d.settled && d.state == "accepted")
        s!"SV7 barrier 1 snapshot disposition differs: role={d.role} first={d.first} last={d.last} settled={d.settled} state={d.state}"
  | _ => failAssert s!"SV7 barrier 1 expected one receiver disposition, got {snap1.entries.length}"

  let accepted := outcomeValue "accepted"
  let rows ← waitAccounting host 30000 "SV7 settled accounting" (fun rows =>
    match rows with
    | [row] =>
        row.source == "A" &&
        row.accounting.settled.length == 2 &&
        entriesMatch row.accounting.settled
          [(1, outId0, outTag0, some accepted),
           (1, outId1, outTag1, some accepted)] &&
        row.accounting.outstanding.isEmpty &&
        row.accounting.receivedUnsettled.isEmpty
    | _ => false)
  match rows with
  | [row] =>
      require (row.source == "A")
        s!"SV7 accounting row source is '{row.source}', expected A"
      require (entriesMatch row.accounting.settled
          [(1, outId0, outTag0, some accepted),
           (1, outId1, outTag1, some accepted)])
        s!"SV7 row A settled ledger differs from the two accepted barrier entries: {repr row.accounting.settled}"
      require (row.accounting.receivedUnsettled.isEmpty)
        s!"SV7 row A receivedUnsettled is not empty after inbound settlement: {repr row.accounting.receivedUnsettled}"
  | _ => failAssert s!"SV7 expected one accounting row, got {rows.length}"

  expectCloseRows (← captureHost (AmqpLeanIn.Host.close host)) ["A"]
    "SV7 Host.close"

/-! ## SV12 — prepare runs once on the source owner lane with the connected supervisor -/

private structure PrepareRecord where
  sourceName : String
  tid : UInt64
  seedDeliveryId : Nat

private structure HandlerRecord where
  tid : UInt64
  payload : ByteArray
  preparedCount : Nat
  preparedDone : Bool
  result : String

private structure PrepareState where
  count : Nat := 0
  record : Option PrepareRecord := none
  done : Bool := false

private partial def awaitSeedOutbound (p : Peer) (seed : ByteArray) :
    EA (Nat × ByteArray × ByteArray) := do
  let line ← peerLine p "OUTBOUND"
  if line.startsWith "ATTACH " || line.startsWith "CONNECT " ||
      line.startsWith "FLOW_SENT " then
    awaitSeedOutbound p seed
  else if line.startsWith "OUTBOUND " then
    match parseOutboundLine line with
    | some (id, tag, fmt, data, others) => do
        require (fmt == 0)
          s!"SV12 seed OUTBOUND message format {fmt} differs from 0"
        require (others == 0)
          s!"SV12 seed OUTBOUND carries {others} non-Data section(s)"
        require (data == seed)
          s!"SV12 seed OUTBOUND payload differs from the fixed seed"
        pure (id, tag, data)
    | none => failSetup s!"SV12 malformed OUTBOUND line: {line}"
  else
    failSetup s!"SV12 expected seed OUTBOUND, got '{line.take 120}'"

private partial def awaitSeedDisposition (p : Peer) (deliveryId : Nat) : EA Unit := do
  let line ← peerLine p "DISPOSITION_SENT"
  if line.startsWith "FLOW_SENT " then awaitSeedDisposition p deliveryId
  else if line.startsWith "DISPOSITION_SENT " then
    let d ← optionSetup (parseDispositionSentLine line)
      s!"SV12 malformed DISPOSITION_SENT line: {line}"
    require (d.role == "receiver" && d.first == deliveryId &&
        d.last == deliveryId && d.settled &&
        d.state == outcomeMarker "accepted")
      s!"SV12 seed disposition differs: role={d.role} first={d.first} last={d.last} settled={d.settled} state={d.state}"
  else
    failSetup s!"SV12 expected seed DISPOSITION_SENT, got '{line.take 120}'"

private partial def awaitInboundDelivery (p : Peer) :
    EA (Nat × ByteArray × ByteArray) := do
  let line ← peerLine p "INBOUND"
  if line.startsWith "FLOW_SENT " then awaitInboundDelivery p
  else if line.startsWith "INBOUND " then
    match parseInboundLine line with
    | some v => pure v
    | none => failSetup s!"SV12 malformed INBOUND line: {line}"
  else
    failSetup s!"SV12 expected INBOUND, got '{line.take 120}'"

private partial def awaitAcceptedInboundDisposition (p : Peer)
    (deliveryId : Nat) : EA Unit := do
  let line ← peerLine p "P1_DISPOSITION"
  if line.startsWith "FLOW_SENT " then
    awaitAcceptedInboundDisposition p deliveryId
  else if line.startsWith "P1_DISPOSITION " then
    let d ← optionSetup (parseDispositionLine line)
      s!"SV12 malformed P1_DISPOSITION line: {line}"
    require (d.role == "receiver" && d.first == deliveryId &&
        d.last == deliveryId && d.settled && d.state == "accepted")
      s!"SV12 inbound disposition differs for delivery {deliveryId}: role={d.role} first={d.first} last={d.last} settled={d.settled} state={d.state}"
  else
    failSetup s!"SV12 expected inbound P1_DISPOSITION, got '{line.take 120}'"

private def scenarioSV12 (e : Exec) (p : Peer) : EA Unit := do
  let port ← peerPort p
  let clock ← ioA Runtime.HarnessClock.new
  let seedPayload : ByteArray := msgD1
  let inboundPayload : ByteArray := msgD0
  let seedMessage : CMessage := dataMessage seedPayload
  let prepareMutex ← ioA (Std.Mutex.new ({} : PrepareState))
  let handlerMutex ← ioA (Std.Mutex.new (none : Option HandlerRecord))

  let prepare : SSupervisor → LeanIn.Task.EAsync ClientError Unit := fun sup => do
    let tid ← ioClient (IO.getTID : IO UInt64)
    let count ← ioClient (prepareMutex.atomically do
      let st ← get
      set { st with count := st.count + 1 }
      pure (st.count + 1))
    if count != 1 then
      throw (.protocol "amqp:internal-error" "unsupported"
        s!"prepare called {count} times")
    let res ← captureIn (AmqpLeanIn.Supervisor.send sup seedMessage)
    match res with
    | .ok id =>
        ioClient (prepareMutex.atomically do
          let st ← get
          set { st with
            record := some
              { sourceName := "A", tid := tid, seedDeliveryId := id },
            done := true })
        pure ()
    | .error err => throw (supErrToClient err)

  let handler : SvcHandler := fun message => do
    let tid ← ioClient (IO.getTID : IO UInt64)
    let (count, done) ← ioClient (prepareMutex.atomically do
      let st ← get
      pure (st.count, st.done))
    let payload ←
      match messageData? message with
      | some data => pure data
      | none =>
          throw (.protocol "amqp:internal-error" "unsupported"
            "handler message is not one Data section")
    ioClient (handlerMutex.atomically do
      set (some
        ({ tid := tid, payload := payload, preparedCount := count,
           preparedDone := done, result := "ok" } : HandlerRecord)))
    pure .accept

  let source : SvcSource :=
    { name := "A", host := "localhost", port := port.toUInt16,
      clock := clock, handler := handler, prepare := prepare }
  let opts : SvcOptions :=
    { caFile := some "../channel/fixtures/trusted-ca.pem" }
  let host ← expectHostOk
    (← captureHost (AmqpLeanIn.Host.start [source] opts))
    "SV12 Host.start"

  let (prep?, countAfterStart) ← ioA (prepareMutex.atomically do
    let st ← get
    pure (st.record, st.count))
  let prep ← optionSetup prep? "SV12 prepare did not run before Host.start returned"
  require (prep.sourceName == "A")
    s!"SV12 prepare recorded source name '{prep.sourceName}' instead of A"
  require (countAfterStart == 1)
    s!"SV12 prepare ran {countAfterStart} time(s) before serving, expected exactly once"

  let (seedId, seedTag, seedData) ← awaitSeedOutbound p seedPayload
  awaitSeedDisposition p seedId
  require (seedData == seedPayload)
    "SV12 seed OUTBOUND payload differs from the fixed seed"
  require (prep.seedDeliveryId == seedId)
    s!"SV12 prepare Supervisor.send returned delivery id {prep.seedDeliveryId}, peer OUTBOUND reported {seedId}"

  let accepted := outcomeValue "accepted"
  let rows ← waitAccounting host 30000 "SV12 seed settled accounting"
    (fun rows =>
      match rows with
      | [row] =>
          row.source == "A" &&
          row.accounting.settled.any
            (fun e => entryMatches e 1 seedId seedTag (some accepted))
      | _ => false)
  match rows with
  | [row] =>
      require (row.source == "A")
        s!"SV12 accounting row source is '{row.source}', expected A"
      require (entriesMatch row.accounting.settled
          [(1, seedId, seedTag, some accepted)])
        s!"SV12 row A settled ledger differs from the single accepted seed entry bound to delivery {seedId} tag {toHex seedTag}: {repr row.accounting.settled}"
  | _ => failAssert s!"SV12 expected one accounting row, got {rows.length}"

  pSendLine p s!"SEND 1 {toHex inboundPayload}"
  let (inId, inTag, inData) ← awaitInboundDelivery p
  require (inTag == be32Tag inId)
    s!"SV12 INBOUND tag differs from big-endian delivery id {inId}"
  require (inData == inboundPayload)
    "SV12 INBOUND payload differs from the fixed inbound payload"

  let hrec ← waitOption 30000 "SV12 handler record"
    (handlerMutex.atomically do pure (← get))
  require (hrec.payload == inboundPayload)
    s!"SV12 handler message payload differs from the inbound Data payload: {toHex hrec.payload}"
  require (hrec.preparedCount == 1 && hrec.preparedDone)
    s!"SV12 handler ran before prepare completed exactly once: count={hrec.preparedCount} done={hrec.preparedDone}"
  require (hrec.tid != prep.tid)
    s!"SV12 handler TID {hrec.tid} equals prepare owner-lane TID {prep.tid}"
  require (hrec.result == "ok")
    s!"SV12 handler recorded result '{hrec.result}' instead of ok"

  awaitAcceptedInboundDisposition p inId

  let finalCount ← ioA (prepareMutex.atomically do pure (← get).count)
  require (finalCount == 1)
    s!"SV12 prepare ran {finalCount} times after serving, expected exactly once"

  match ← captureHost (AmqpLeanIn.Host.close host) with
  | .ok _ => pure ()
  | .error err => failSetup s!"SV12 Host.close failed: {repr err}"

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

/-! ## SV8 — drain stops credit, waits admitted handlers, then settles -/

private structure S8Slot where
  entryCount : Nat := 0
  exitCount : Nat := 0
  payload : ByteArray := ByteArray.empty

private def scenarioSV8 (_e : Exec) (p : Peer) : EA Unit := do
  let port ← peerPort p
  let clock ← ioA Runtime.HarnessClock.new
  let mutex ← ioA (Std.Mutex.new ({} : S8Slot))
  let release ← ioA (LeanIn.Task.Sync.Channel.new Unit 1)
  let handler : SvcHandler := fun message => do
    let payload ←
      match messageData? message with
      | some data => pure data
      | none =>
          throw (.protocol "amqp:internal-error" "unsupported"
            "handler message is not one Data section")
    ioClient (mutex.atomically do
      let st ← get
      set { st with
        entryCount := st.entryCount + 1
        payload := payload }
      pure ())
    let r ← LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Sync.Channel.recv release)
    match r with
    | .value () => pure ()
    | other =>
        throw (.protocol "amqp:internal-error" "unsupported"
          s!"release channel closed: {repr other}")
    ioClient (mutex.atomically do
      let st ← get
      set { st with exitCount := st.exitCount + 1 }
      pure ())
    pure .accept
  let source : SvcSource :=
    { name := "A", host := "localhost", port := port.toUInt16,
      clock := clock, handler := handler }
  let opts : SvcOptions :=
    { caFile := some "../channel/fixtures/trusted-ca.pem",
      concurrency := 1,
      drainDeadline := some (5000 : Std.Time.Millisecond.Offset) }
  let host ← expectHostOk
    (← captureHost (AmqpLeanIn.Host.start [source] opts))
    "SV8 Host.start"

  let receiverHandle ← expectAttaches p
  expectPeerExact p "CONNECT 1"
  let initial ← expectFlowSent p "SV8 initial Flow"
  requireFlowOnConn initial 1 receiverHandle 0 1 none "SV8 initial Flow"

  pSendLine p s!"SEND 1 {toHex msgD0}"
  expectInboundTagged p 1 0 (be32Tag 0) msgD0 "SV8 inbound 0"
  waitOption 30000 "SV8 handler entry 0" (mutex.atomically do
    let st ← get
    pure (if st.entryCount >= 1 then some () else none))

  let drainHand ← LeanIn.Task.MonadAsync.spawn
    (captureHost (AmqpLeanIn.Host.drain host))
  let drainFlow ← expectFlowSent p "SV8 drain Flow"
  requireFlowOnConn drainFlow 1 receiverHandle 1 0 (some true)
    "SV8 drain Flow"

  pSendLine p "SYNC 1"
  let syncLine ← peerLine p "SV8 SYNCED"
  if !syncLine.startsWith "SYNCED " then
    failAssert s!"SV8: receiver frame observed while the handler was held: '{syncLine.take 160}'"
  let syncCounts ← optionSetup (parseSyncedLine syncLine)
    s!"SV8 malformed SYNCED line: {syncLine}"
  require (syncCounts.conn == 1 && syncCounts.dispositions == 0 &&
      syncCounts.flows == 2)
    s!"SV8 before release: conn={syncCounts.conn} dispositions={syncCounts.dispositions} flows={syncCounts.flows}, expected conn 1, no disposition, and initial plus drain Flows (2)"

  let drainCell ← ioA (LeanIn.Task.Join.value? drainHand.cell)
  require (drainCell.isNone)
    "SV8 Host.drain resolved while the admitted handler was still held"
  let heldState ← ioA (mutex.atomically do pure (← get))
  require (heldState.entryCount == 1 && heldState.exitCount == 0)
    s!"SV8 handler state while held differs: entries={heldState.entryCount} exits={heldState.exitCount}"
  require (heldState.payload == msgD0)
    "SV8 handler payload differs from MSG_D0"

  channelRelease release ()
  waitOption 30000 "SV8 handler exit 0" (mutex.atomically do
    let st ← get
    pure (if st.exitCount >= 1 then some () else none))

  let dispLine ← peerLine p "SV8 settlement disposition"
  if dispLine.startsWith "FLOW_SENT " then
    failAssert s!"SV8: replenishing Flow emitted after the drain Flow before settlement: '{dispLine.take 160}'"
  require (dispLine.startsWith "P1_DISPOSITION ")
    s!"SV8 expected P1_DISPOSITION after release, got '{dispLine.take 160}'"
  let disp ← optionSetup (parseDispositionLine dispLine)
    s!"SV8 malformed P1_DISPOSITION line: {dispLine}"
  require (disp.conn == some 1 && disp.role == "receiver" &&
      disp.first == 0 && disp.last == 0 && disp.settled &&
      disp.state == "accepted")
    s!"SV8 disposition differs for delivery 0: conn={repr disp.conn} role={disp.role} first={disp.first} last={disp.last} settled={disp.settled} state={disp.state}"

  let drainRes ← LeanIn.Task.MonadAwait.await drainHand
  match drainRes with
  | .ok .settled => pure ()
  | .ok other =>
      failAssert s!"SV8 Host.drain returned {repr other} instead of .settled"
  | .error err => failSetup s!"SV8 Host.drain failed: {repr err}"

  expectCloseRows (← captureHost (AmqpLeanIn.Host.close host)) ["A"]
    "SV8 Host.close"
  let (closeCounts, _) ← awaitCloseBeforeEof p "SV8 close" false
  require (closeCounts.conn == 1 && closeCounts.dispositions == 1 &&
      closeCounts.flows == 2)
    s!"SV8 CLOSE_RECEIVED conn={closeCounts.conn} dispositions={closeCounts.dispositions} flows={closeCounts.flows}, expected conn 1, the accepted delivery 0 disposition (1), and initial plus drain Flows only (2)"

/-! ## SV9 — drain deadline expiry is a typed outcome, not a silent hang -/

private structure S9Slot where
  entries : List ByteArray := []
  subjectEntries : Nat := 0
  subjectExits : Nat := 0

private def scenarioSV9 (_e : Exec) (p : Peer) : EA Unit := do
  let port ← peerPort p
  let hc ← ioA Runtime.HarnessClock.new
  let mutex ← ioA (Std.Mutex.new ({} : S9Slot))
  let release ← ioA (LeanIn.Task.Sync.Channel.new Unit 1)
  let handler : SvcHandler := fun message => do
    let payload ←
      match messageData? message with
      | some data => pure data
      | none =>
          throw (.protocol "amqp:internal-error" "unsupported"
            "handler message is not one Data section")
    ioClient (mutex.atomically do
      let st ← get
      set { st with entries := st.entries ++ [payload] }
      pure ())
    if payload == msgD0 then
      pure .accept
    else if payload == msgD1 then do
      ioClient (mutex.atomically do
        let st ← get
        set { st with subjectEntries := st.subjectEntries + 1 }
        pure ())
      let r ← LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Sync.Channel.recv release)
      match r with
      | .value () => pure ()
      | other =>
          throw (.protocol "amqp:internal-error" "unsupported"
            s!"release channel closed: {repr other}")
      ioClient (mutex.atomically do
        let st ← get
        set { st with subjectExits := st.subjectExits + 1 }
        pure ())
      pure .accept
    else
      throw (.protocol "amqp:internal-error" "unsupported"
        "unexpected handler payload")
  let source : SvcSource :=
    { name := "A", host := "localhost", port := port.toUInt16,
      clock := hc, handler := handler }
  let opts : SvcOptions :=
    { caFile := some "../channel/fixtures/trusted-ca.pem",
      concurrency := 1,
      drainDeadline := some (1000 : Std.Time.Millisecond.Offset) }
  let host ← expectHostOk
    (← captureHost (AmqpLeanIn.Host.start [source] opts))
    "SV9 Host.start"

  let receiverHandle ← expectAttaches p
  expectPeerExact p "CONNECT 1"
  let initial ← expectFlowSent p "SV9 initial Flow"
  requireFlowOnConn initial 1 receiverHandle 0 1 none "SV9 initial Flow"

  pSendLine p s!"SEND 1 {toHex msgD0}"
  expectInboundTagged p 1 0 (be32Tag 0) msgD0 "SV9 control inbound 0"
  awaitSettlementState p 1 0 1 1 receiverHandle "accepted"
    "SV9 control settlement"
  let controlState ← ioA (mutex.atomically do pure (← get))
  require (controlState.entries.length == 1 && controlState.entries.head? == some msgD0)
    s!"SV9 control handler records are {repr (controlState.entries.map toHex)}, expected exactly MSG_D0"

  pSendLine p s!"SEND 1 {toHex msgD1}"
  expectInboundTagged p 1 1 (be32Tag 1) msgD1 "SV9 subject inbound 1"
  waitOption 30000 "SV9 subject handler entry" (mutex.atomically do
    let st ← get
    pure (if st.subjectEntries >= 1 then some () else none))

  let drainHand ← LeanIn.Task.MonadAsync.spawn
    (captureHost (AmqpLeanIn.Host.drain host))
  let drainFlow ← expectFlowSent p "SV9 drain Flow"
  requireFlowOnConn drainFlow 1 receiverHandle 2 0 (some true)
    "SV9 drain Flow"

  let pPending ← waitPending hc (fun n => n >= 1) "SV9 drain deadline timer"
  require (pPending >= 1)
    s!"SV9 expected an armed drain deadline timer on source A's clock, pending={pPending}"
  let moved ← ioTask (Runtime.HarnessClock.advance hc)
  requireSetup moved "SV9 HarnessClock.advance found no pending drain deadline"
  let nowNs ← ioA (Runtime.HarnessClock.now hc)
  require (nowNs == 1000000000)
    s!"SV9 advanced A's clock to {nowNs} ns, expected 1000000000 ns (1000 ms drain deadline)"

  let drainRes ← LeanIn.Task.MonadAwait.await drainHand
  match drainRes with
  | .ok (.deadlineExpired sources) =>
      require (sources == ["A"])
        s!"SV9 Host.drain deadlineExpired sources {repr sources} differ from [\"A\"]"
  | .ok .settled =>
      failAssert "SV9 Host.drain returned .settled while the subject handler was still held"
  | .error err =>
      failAssert s!"SV9 Host.drain returned {repr err}"

  let heldState ← ioA (mutex.atomically do pure (← get))
  require (heldState.subjectEntries == 1 && heldState.subjectExits == 0)
    s!"SV9 after deadline expiry: subject entries={heldState.subjectEntries} exits={heldState.subjectExits}, expected the handler still held"

  pSendLine p "SYNC 1"
  let syncLine ← peerLine p "SV9 SYNCED"
  if !syncLine.startsWith "SYNCED " then
    failAssert s!"SV9: frame observed after expiry while the subject was held: '{syncLine.take 160}'"
  let syncCounts ← optionSetup (parseSyncedLine syncLine)
    s!"SV9 malformed SYNCED line: {syncLine}"
  require (syncCounts.conn == 1 && syncCounts.dispositions == 1 &&
      syncCounts.flows == 3)
    s!"SV9 after expiry: conn={syncCounts.conn} dispositions={syncCounts.dispositions} flows={syncCounts.flows}, expected conn 1, the control accepted disposition only (1), and initial plus replenishing plus drain Flows (3)"

  channelRelease release ()
  waitOption 30000 "SV9 subject handler exit" (mutex.atomically do
    let st ← get
    pure (if st.subjectExits >= 1 then some () else none))

  expectCloseRows (← captureHost (AmqpLeanIn.Host.close host)) ["A"]
    "SV9 Host.close"
  let (closeCounts, _) ← awaitCloseBeforeEof p "SV9 close" false
  require (closeCounts.conn == 1 && closeCounts.dispositions == 1 &&
      closeCounts.flows == 3)
    s!"SV9 CLOSE_RECEIVED conn={closeCounts.conn} dispositions={closeCounts.dispositions} flows={closeCounts.flows}, expected conn 1, the control disposition only (1, no disposition for subject delivery 1), and three Flows (initial, replenishing, drain; no replenishing Flow after expiry)"
  expectCleanEof p 1 "SV9 P1_EOF"

/-! ## SV10 — close completes through the owner-lane close state machine -/

private def scenarioSV10 (_e : Exec) (p : Peer) : EA Unit := do
  let port ← peerPort p
  let hc ← ioA Runtime.HarnessClock.new
  let handler : SvcHandler := fun _ => pure .accept
  let source : SvcSource :=
    { name := "A", host := "localhost", port := port.toUInt16,
      clock := hc, handler := handler }
  let opts : SvcOptions :=
    { caFile := some "../channel/fixtures/trusted-ca.pem" }
  let host ← expectHostOk
    (← captureHost (AmqpLeanIn.Host.start [source] opts))
    "SV10 Host.start"

  let receiverHandle ← expectAttaches p
  expectPeerExact p "CONNECT 1"
  let initial ← expectFlowSent p "SV10 initial Flow"
  requireFlowOnConn initial 1 receiverHandle 0 1 none "SV10 initial Flow"

  let firstRows ← expectHostOk
    (← captureHost (AmqpLeanIn.Host.close host))
    "SV10 first Host.close"
  require (firstRows.map (fun r => r.source) == ["A"])
    s!"SV10 first close rows are {repr (firstRows.map (fun r => r.source))}, expected [\"A\"]"

  let (closeCounts, drainFlows) ← awaitCloseBeforeEof p "SV10 close" true
  require (drainFlows.length <= 1)
    s!"SV10: {drainFlows.length} Flows appeared before CLOSE_RECEIVED, but only one documented drain Flow is allowed"
  for f in drainFlows do
    require (f.conn == some 1 && f.handle == receiverHandle &&
        f.drain == some true)
      s!"SV10: Flow before CLOSE_RECEIVED is not a documented drain Flow on the receiver ATTACH handle: conn={repr f.conn} handle={f.handle} delivery-count={f.deliveryCount} link-credit={f.linkCredit} drain={repr f.drain}"
  require (closeCounts.conn == 1 && closeCounts.dispositions == 0 &&
      closeCounts.flows == 1 + drainFlows.length)
    s!"SV10 CLOSE_RECEIVED conn={closeCounts.conn} dispositions={closeCounts.dispositions} flows={closeCounts.flows}, expected conn 1, no disposition, and initial plus at most one documented drain Flow"
  expectCleanEof p 1 "SV10 P1_EOF"

  let secondRows ← expectHostOk
    (← captureHost (AmqpLeanIn.Host.close host))
    "SV10 repeated Host.close"
  require (closeRowsEq secondRows firstRows)
    s!"SV10 repeated Host.close ledger differs: {repr secondRows} vs {repr firstRows}"
  let accRes ← captureHost (AmqpLeanIn.Host.accounting host)
  match accRes with
  | .error .closed => pure ()
  | .error err =>
      failAssert s!"SV10 Host.accounting after close returned {repr err} instead of .closed"
  | .ok rows =>
      failAssert s!"SV10 Host.accounting after close returned rows {repr rows} instead of .closed"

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
    | "SV1" => runScenario "sv1" scenarioSV1
    | "SV2" => runScenario "sv2" scenarioSV2
    | "SV3" => runScenario "sv3" scenarioSV3
    | "SV4" => runScenario "sv4" scenarioSV4
    | "SV5" => runScenario "sv5" scenarioSV5
    | "SV6" => runScenario "sv6" scenarioSV6
    | "SV7" => runScenario "sv7" scenarioSV7
    | "SV8" => runScenario "sv8" scenarioSV8
    | "SV9" => runScenario "sv9" scenarioSV9
    | "SV10" => runScenario "sv10" scenarioSV10
    | "SV11" => runScenario "sv11" scenarioSV11
    | "SV12" => runScenario "sv12" scenarioSV12
    | "SV13" => runScenario "sv13" scenarioSV13
    | "SV13b" => runScenario "sv13b" scenarioSV13b
    | _ => throw (IO.userError s!"SETUP: unknown scenario '{id}'")
  let status ←
    try
      if id.isEmpty then
        throw (IO.userError "SETUP: usage: amqp-leanin-service-contract SV1|SV2|SV3|SV4|SV5|SV6|SV7|SV8|SV9|SV10|SV11|SV12|SV13|SV13b")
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
