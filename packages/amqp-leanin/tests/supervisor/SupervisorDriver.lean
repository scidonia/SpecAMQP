import LeanIn
import LeanIn.Runtime.Net
import LeanIn.Runtime.Clock
import Tls
import AmqpLeanIn.Channel
import AmqpLeanIn.Error
import AmqpLeanIn.Client
import AmqpLeanIn.Supervisor
import AmqpLeanIn.Auth

/-!
# Supervisor behavior-contract driver

Compiled caller for the `AmqpLeanIn.Supervisor` contracts SC1–SC13. The
scenario identifier is the single command-line argument. Exit status 0 means
the scenario's own assertions hold, 1 means its own assertion failed, and 2
means a setup failure that never reached the assertion.

Every scenario drives the public `AmqpLeanIn.Supervisor` boundary and the
independent loopback peer `peer.py`, using the injected `HarnessClock` for
virtual time. Payloads, fixtures, and peer report lines are fixed here and in
`peer.py`. No assertion reads elapsed host time.
-/

open LeanIn
open AmqpLeanIn

namespace SupervisorContract

private abbrev Exec := LeanIn.Sched.Executor LeanIn.Task.Item 256

private abbrev SSupervisor := AmqpLeanIn.Supervisor.Supervisor
private abbrev SError := AmqpLeanIn.Supervisor.Error
private abbrev SOptions := AmqpLeanIn.Supervisor.Options
private abbrev SAccounting := AmqpLeanIn.Supervisor.Accounting
private abbrev SEntry := AmqpLeanIn.Supervisor.AccountingEntry
private abbrev SDelivery := AmqpLeanIn.Supervisor.Delivery
private abbrev SReceived := AmqpLeanIn.Supervisor.Received
private abbrev SMessage := AmqpLeanIn.Supervisor.Message
private abbrev CReceiveMode := AmqpLeanIn.Client.ReceiveMode

private instance : Inhabited (Runtime.Pinned α) :=
  ⟨Runtime.Pinned.fail default⟩

private abbrev EA (α : Type) := LeanIn.Task.EAsync IO.Error α

private def failAssert {α : Type} (msg : String) : EA α :=
  throw (IO.userError ("ASSERT: " ++ msg))

private def failSetup {α : Type} (msg : String) : EA α :=
  throw (IO.userError ("SETUP: " ++ msg))

private def ioA {α : Type} (act : IO α) : EA α :=
  LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.ofIO act)

private def captureSup {α : Type} (a : LeanIn.Task.EAsync SError α) :
    EA (Except SError α) :=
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

private def awaitJoinEA {α : Type} (cell : LeanIn.Task.Join α) : EA α :=
  LeanIn.Task.EAsync.ofAsync
    ⟨fun k ctx => LeanIn.Task.Join.onReady cell ctx k⟩

private def awaitJoin {α : Type} (cell : LeanIn.Task.Join α) : LeanIn.Task.Async α :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady cell ctx k⟩

private def ioTask {α : Type} (act : IO α) : EA α := do
  let cell ← ioA (LeanIn.Task.Join.new (α := Except IO.Error α))
  let push ← LeanIn.Task.EAsync.ofAsync LeanIn.Task.Async.resumeShared
  let _ ← ioA (IO.asTask (do
    let res : Except IO.Error α ←
      try pure (.ok (← act))
      catch err => pure (.error err)
    let _ ← LeanIn.Task.Join.resolveFirst? cell push res
    pure ()) Task.Priority.dedicated)
  match ← awaitJoinEA cell with
  | .ok v => pure v
  | .error err => throw err

private def expectSupOk {α : Type} (res : Except SError α) (what : String) : EA α :=
  match res with
  | .ok v => pure v
  | .error e => failAssert s!"{what}: expected success, got {repr e}"

private def deliveryMessage (d : SDelivery) : SMessage :=
  AmqpLeanIn.Supervisor.Delivery.message d

private def deliveryId (d : SDelivery) : Nat :=
  AmqpLeanIn.Supervisor.Delivery.deliveryId d

private def deliveryTag (d : SDelivery) : SpecAMQP.Harness.Octets :=
  AmqpLeanIn.Supervisor.Delivery.deliveryTag d

private def deliveryEpoch (d : SDelivery) : Nat :=
  AmqpLeanIn.Supervisor.Delivery.epoch d

/-! ## Fixed payloads, message helpers, and accounting comparisons -/

private def descriptorCode (typeName : String) : Nat :=
  match SpecAMQP.Generated.Oasis.descriptorOf typeName with
  | some d => d.domain * 2 ^ 32 + d.code
  | none => 0

private def dataMessage (payload : ByteArray) : SMessage :=
  { sections :=
      [ .described (.ulong (descriptorCode "data")) (.binary payload.data) ] }

private def messageData? (m : SMessage) : Option ByteArray :=
  match m.sections with
  | [sec] =>
      match sec with
      | .described (.ulong code) (.binary payload) =>
          if code == descriptorCode "data" then some (ByteArray.mk payload) else none
      | _ => none
  | _ => none

private def payloadOf (s : String) : ByteArray :=
  ByteArray.mk (s.toUTF8.data.toList.toArray)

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

private def entryMatches (e : SEntry) (epoch id : Nat) (tag : ByteArray)
    (outcome : Option SpecAMQP.Spec.Codec.Value) : Bool :=
  e.epoch == epoch && e.deliveryId == id && e.deliveryTag == tag.data &&
    e.outcome == outcome

private def entryEq (a b : SEntry) : Bool :=
  a.epoch == b.epoch && a.deliveryId == b.deliveryId &&
    a.deliveryTag == b.deliveryTag && a.outcome == b.outcome

private def entriesEq (xs ys : List SEntry) : Bool :=
  xs.length == ys.length && (xs.zip ys).all (fun pair => entryEq pair.1 pair.2)

private def entriesMatch (xs : List SEntry) (spec : List (Nat × Nat × ByteArray × Option SpecAMQP.Spec.Codec.Value)) : Bool :=
  xs.length == spec.length &&
    (xs.zip spec).all (fun pair =>
      let (epoch, id, tag, outcome) := pair.2
      entryMatches pair.1 epoch id tag outcome)

private def settledEq (a b : SAccounting) : Bool :=
  a.epoch == b.epoch && entriesEq a.settled b.settled &&
    entriesEq a.outstanding b.outstanding &&
    entriesEq a.receivedUnsettled b.receivedUnsettled &&
    entriesEq a.linkDetached b.linkDetached

private def accountingUnsettledEmpty (a : SAccounting) : Bool :=
  a.outstanding.isEmpty && a.receivedUnsettled.isEmpty && a.linkDetached.isEmpty

private def accountingEmpty (a : SAccounting) : Bool :=
  a.settled.isEmpty && accountingUnsettledEmpty a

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

private def parseInboundLine (line : String) : Option (Nat × ByteArray × ByteArray) :=
  match afterWord "INBOUND" line with
  | some [idS, tagS, dataS] => do
      let id ← idS.toNat?
      let tag ← hexDecode tagS
      let data ← hexDecode dataS
      pure (id, tag, data)
  | _ => none

private def parseBoolToken (s : String) : Option Bool :=
  if s == "true" then some true
  else if s == "false" then some false
  else none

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

private structure DispLine where
  role : String
  first : Nat
  last : Nat
  settled : Bool
  state : String

private def parseDispLine (word : String) (line : String) : Option DispLine :=
  match afterWord word line with
  | some [role, firstS, lastS, settledS, state] => do
      let first ← firstS.toNat?
      let last ← lastS.toNat?
      let settled ← parseBoolToken settledS
      pure { role := role, first := first, last := last,
             settled := settled, state := state }
  | _ => none

private def parseSaslInit (line : String) : Option (String × Nat) :=
  match afterWord "SASL_INIT" line with
  | some [mech, lenTok] => do
      let nS ← stripPrefix "len=" lenTok
      let n ← nS.toNat?
      pure (mech, n)
  | _ => none

private structure Stats where
  attempts : Nat
  conns : Nat
  dispositions : Nat

private def parseTransferCount (line : String) : Option (String × Nat) :=
  match afterWord "TRANSFER_COUNT" line with
  | some [hex, nS] => do
      let n ← nS.toNat?
      pure (hex, n)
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
  peerLineWithin p 10000 what

private def peerPort (p : Peer) : EA Nat := do
  let line ← peerLine p "READY"
  match parsePort line with
  | some port => pure port
  | none => failSetup s!"expected READY <port>, got '{line.take 100}'"

private def expectPeerExact (p : Peer) (expected : String) : EA Unit := do
  let line ← peerLine p expected
  require (line == expected)
    s!"expected peer line '{expected}', got '{line.take 160}'"

private def expectAttach (p : Peer) : EA AttachInfo := do
  let line ← peerLine p "ATTACH"
  if !line.startsWith "ATTACH " then
    failAssert s!"expected peer ATTACH line, got '{line.take 160}'"
  else
    match parseAttachLine line with
    | some a => pure a
    | none => failSetup s!"malformed ATTACH line: {line}"

private def expectDisposition (p : Peer) (word : String) (role : String)
    (first last : Nat) (settled : Bool) (state : String) (what : String) : EA Unit := do
  let line ← peerLine p word
  match parseDispLine word line with
  | some d =>
      require (d.role == role && d.first == first && d.last == last &&
          d.settled == settled && d.state == state)
        s!"{what}: expected {word} {role} {first} {last} {settled} {state}, got '{line.take 200}'"
  | none => failSetup s!"malformed {word} line: {line}"

private structure Handshake where
  attaches : List AttachInfo
  saslInit : Option String

private def expectHandshake (p : Peer) (attempt connNo : Nat)
    (sasl : Bool) : EA Handshake := do
  expectPeerExact p s!"ATTEMPT {attempt} TLS"
  let saslInit ← if sasl then
      let saslLine ← peerLine p "SASL_INIT"
      match parseSaslInit saslLine with
      | some (mech, n) =>
          require (mech == "PLAIN" && n > 0)
            s!"expected SASL_INIT PLAIN with length > 0, got '{saslLine}'"
      | none => failSetup s!"malformed SASL_INIT line: {saslLine}"
      expectPeerExact p "AUTH_ACCEPTED"
      pure (some saslLine)
    else pure none
  expectPeerExact p "PROTOCOL ok"
  expectPeerExact p "OPEN ok"
  expectPeerExact p "BEGIN ok"
  let a1 ← expectAttach p
  let a2 ← expectAttach p
  let creditLine ← peerLine p "CREDIT_SENT"
  match afterWord "CREDIT_SENT" creditLine with
  | some [ws, cs] =>
      match ws.toNat?, cs.toNat? with
      | some w, some c =>
          requireSetup (w > 0 && c > 0)
            s!"peer credit line differs: {creditLine}"
      | _, _ => failSetup s!"malformed CREDIT_SENT line: {creditLine}"
  | _ => failSetup s!"malformed CREDIT_SENT line: {creditLine}"
  expectPeerExact p s!"CONNECT {connNo}"
  pure { attaches := [a1, a2], saslInit := saslInit }

private def probeStats (p : Peer) : EA Stats := do
  pSendLine p "PROBE"
  let line ← peerLine p "STATS"
  if !line.startsWith "STATS " then
    failAssert s!"expected peer STATS line, got '{line.take 160}'"
  else
    let kvs := kvsAfter "STATS" line
    match kv? kvs "attempts", kv? kvs "conns", kv? kvs "dispositions" with
    | some aS, some cS, some dS =>
        match aS.toNat?, cS.toNat?, dS.toNat? with
        | some a, some c, some d =>
            pure { attempts := a, conns := c, dispositions := d }
        | _, _, _ => failSetup s!"malformed STATS line: {line}"
    | _, _, _ => failSetup s!"malformed STATS line: {line}"

private def probeExpectStats (p : Peer) (attempts conns : Nat)
    (what : String) : EA Stats := do
  let st ← probeStats p
  require (st.attempts == attempts && st.conns == conns)
    s!"{what}: expected attempts={attempts} conns={conns}, got attempts={st.attempts} conns={st.conns}"
  pure st

private def countTransfers (p : Peer) (dataHex : String) : EA Nat := do
  pSendLine p s!"COUNT {dataHex}"
  let line ← peerLine p "TRANSFER_COUNT"
  match parseTransferCount line with
  | some (hex, n) =>
      require (hex == dataHex)
        s!"TRANSFER_COUNT payload '{hex}' differs from requested '{dataHex}'"
      pure n
  | none => failSetup s!"malformed TRANSFER_COUNT line: {line}"

/-! ## Harness-clock helpers -/

private def clockNow (hc : Runtime.HarnessClock) : EA Nat :=
  ioA (Runtime.HarnessClock.now hc)

private def clockPending (hc : Runtime.HarnessClock) : EA Nat :=
  ioA (Runtime.HarnessClock.pending hc)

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

private def awaitWithin {α : Type} (ms : Nat) (what : String)
    (a : EA α) : EA α := do
  let h ← LeanIn.Task.MonadAsync.spawn a
  match ← ioTask (awaitWithinIO h.cell ms what) with
  | .ok v => pure v
  | .error err => throw err

private def scheduleMarker (hc : Runtime.HarnessClock) (instant : Nat) : EA Unit :=
  ioA (Runtime.HarnessClock.schedule hc instant (pure ()))

private def advanceClock (hc : Runtime.HarnessClock) : EA Unit := do
  let moved ← ioTask (Runtime.HarnessClock.advance hc)
  requireSetup moved "HarnessClock.advance found no pending deadline"

private def requireNow (hc : Runtime.HarnessClock) (expected : Nat)
    (what : String) : EA Unit := do
  let now ← clockNow hc
  require (now == expected) s!"{what}: expected HarnessClock.now == {expected}, got {now}"

private def requirePending (hc : Runtime.HarnessClock) (expected : Nat)
    (what : String) : EA Unit := do
  let p ← clockPending hc
  require (p == expected) s!"{what}: expected HarnessClock.pending == {expected}, got {p}"

/-! ## Supervisor and message helpers -/

private def optionsFor (hc : Runtime.HarnessClock)
    (mode : CReceiveMode := .autoSettle)
    (sasl : Option AmqpLeanIn.Client.SaslHandler := none) : SOptions :=
  { clock := hc
    caFile := some "../channel/fixtures/trusted-ca.pem"
    sasl := sasl
    receiveMode := mode
    writeBatchBytes := 16384 }

private def connectSupervisor (e : Exec) (p : Peer) (opts : SOptions) :
    EA SSupervisor := do
  let port ← peerPort p
  match ← captureSup
      (AmqpLeanIn.Supervisor.connect e (Runtime.loopback port.toUInt16) "localhost" opts) with
  | .ok s => pure s
  | .error err => failAssert s!"connect returned {repr err}"

private def supSend (s : SSupervisor) (payload : ByteArray) : EA Nat := do
  match ← captureSup (AmqpLeanIn.Supervisor.send s (dataMessage payload)) with
  | .ok id => pure id
  | .error err => failAssert s!"send returned {repr err}"

private def supReceive (s : SSupervisor) : EA SReceived := do
  match ← captureSup (AmqpLeanIn.Supervisor.receive s) with
  | .ok r => pure r
  | .error err => failAssert s!"receive returned {repr err}"

private def supReceiveDeferred (s : SSupervisor) : EA SDelivery := do
  match ← captureSup (AmqpLeanIn.Supervisor.receiveDeferred s) with
  | .ok d => pure d
  | .error err => failAssert s!"receiveDeferred returned {repr err}"

private def supAccounting (s : SSupervisor) : EA SAccounting := do
  match ← captureSup (AmqpLeanIn.Supervisor.accounting s) with
  | .ok a => pure a
  | .error err => failAssert s!"accounting returned {repr err}"

private def supLinkDetached (s : SSupervisor) (d : SDelivery) : EA Bool := do
  match ← captureSup (AmqpLeanIn.Supervisor.linkDetached s d) with
  | .ok b => pure b
  | .error err => failAssert s!"linkDetached returned {repr err}"

private def supClose (s : SSupervisor) : EA SAccounting := do
  match ← captureSup (AmqpLeanIn.Supervisor.close s) with
  | .ok a => pure a
  | .error err => failAssert s!"close returned {repr err}"

private def expectReceivedData (r : SReceived) (inId : Nat) (inTag : ByteArray)
    (inPayload : ByteArray) (epoch : Nat) (what : String) : EA Unit := do
  require (r.deliveryId == inId) s!"{what}: delivery id {r.deliveryId} differs from peer {inId}"
  require (r.deliveryTag == inTag.data) s!"{what}: delivery tag differs from peer tag"
  require (r.epoch == epoch) s!"{what}: epoch {r.epoch} differs from {epoch}"
  match messageData? r.message with
  | some data =>
      require (data == inPayload) s!"{what}: payload differs from peer INBOUND"
  | none => failAssert s!"{what}: received message is not one Data section"

private def expectOutbound (p : Peer) (returnedId : Nat) (payload : ByteArray)
    (what : String) : EA Unit := do
  let line ← peerLine p "OUTBOUND"
  let (outId, outTag, outFmt, outData, outOthers) ←
    optionSetup (parseOutboundLine "OUTBOUND" line)
      s!"{what}: malformed OUTBOUND line: {line}"
  require (outId == returnedId)
    s!"{what}: outbound id {outId} differs from returned id {returnedId}"
  require (outTag == be32Tag returnedId)
    s!"{what}: outbound tag differs from big-endian id {returnedId}"
  require (outFmt == 0) s!"{what}: outbound format {outFmt} is not 0"
  require (outData == payload) s!"{what}: outbound payload differs"
  require (outOthers == 0) s!"{what}: outbound carries {outOthers} non-Data section(s)"

private def expectInbound (p : Peer) (id : Nat) (tag : ByteArray)
    (payload : ByteArray) (what : String) : EA Unit := do
  let line ← peerLine p "INBOUND"
  let (inId, inTag, inData) ←
    optionSetup (parseInboundLine line) s!"{what}: malformed INBOUND line: {line}"
  requireSetup (inId == id && inTag == tag && inData == payload)
    s!"{what}: peer INBOUND fixture differs: {line}"

private def expectAcceptedClientDisposition (p : Peer) (id : Nat)
    (what : String) : EA Unit := do
  expectDisposition p "DISPOSITION" "receiver" id id true
    (outcomeMarker "accepted") what

private def expectAcceptedPeerDisposition (p : Peer) (id : Nat)
    (what : String) : EA Unit := do
  expectDisposition p "DISPOSITION_SENT" "receiver" id id true
    (outcomeMarker "accepted") what

private def expectClosed {α : Type} (res : Except SError α) (what : String) : EA Unit :=
  match res with
  | .error .closed => pure ()
  | .error err => failAssert s!"{what}: expected .closed, got {repr err}"
  | .ok _ => failAssert s!"{what}: expected .closed, got success"

/-! ## SC1 — dropped connection recovers at exactly 100 ms -/

private def scenarioSC1 (e : Exec) (p : Peer) : EA Unit := do
  let hc ← ioA Runtime.HarnessClock.new
  let s ← connectSupervisor e p (optionsFor hc)
  let _ ← expectHandshake p 1 1 false
  let hRecv ← LeanIn.Task.MonadAsync.spawn
    (captureSup (AmqpLeanIn.Supervisor.receive s))
  let _ ← supAccounting s
  pSendLine p "RESET"
  expectPeerExact p "RESET_DONE"
  let p0 ← waitPending hc (fun n => n >= 1) "SC1 supervisor retry timer"
  require (p0 >= 1) s!"SC1 expected an armed retry timer, pending={p0}"
  requireNow hc 0 "SC1 after drop before advance"
  let _ ← probeExpectStats p 1 1 "SC1 before advance"
  scheduleMarker hc 99000000
  advanceClock hc
  requireNow hc 99000000 "SC1 at 99 ms marker"
  let _ ← probeExpectStats p 1 1 "SC1 at 99 ms"
  advanceClock hc
  requireNow hc 100000000 "SC1 at 100 ms deadline"
  let _ ← expectHandshake p 2 2 false
  let replacement := payloadOf "S2C1:replacement"
  let _ ← expectInbound p 0 (be32Tag 0) replacement "SC1 replacement"
  let recvRes ← LeanIn.Task.MonadAwait.await hRecv
  let received ← expectSupOk recvRes "SC1 pending receive"
  expectReceivedData received 0 (be32Tag 0) replacement 2 "SC1 pending receive"
  expectAcceptedClientDisposition p 0 "SC1 replacement auto-settle"
  let request := payloadOf "S2C1:request"
  let id ← supSend s request
  expectOutbound p id request "SC1 send"

/-! ## SC2 — capped exponential schedule and reset after attach -/

private def scenarioSC2 (e : Exec) (p : Peer) : EA Unit := do
  let hc ← ioA Runtime.HarnessClock.new
  let s ← connectSupervisor e p (optionsFor hc)
  let _ ← expectHandshake p 1 1 false
  let hRecv ← LeanIn.Task.MonadAsync.spawn
    (captureSup (AmqpLeanIn.Supervisor.receive s))
  let _ ← supAccounting s
  pSendLine p "RESET"
  expectPeerExact p "RESET_DONE"
  let p0 ← waitPending hc (fun n => n >= 1) "SC2 first retry timer"
  require (p0 == 1) s!"SC2 expected exactly one armed supervisor timer, got {p0}"
  requireNow hc 0 "SC2 after first drop"
  let mut deadline : Nat := 100000000
  -- Attempts 2..6 drop after the protocol header at 100, 300, 700, 1500,
  -- 2500 ms.
  let dropDelays := [100, 200, 400, 800, 1000]
  let mut attemptIdx : Nat := 2
  for delayMs in dropDelays do
    scheduleMarker hc (deadline - 1000000)
    advanceClock hc
    requireNow hc (deadline - 1000000) s!"SC2 pre-deadline marker for attempt {attemptIdx}"
    let _ ← probeExpectStats p (attemptIdx - 1) 1 s!"SC2 pre-deadline probe {attemptIdx}"
    advanceClock hc
    requireNow hc deadline s!"SC2 deadline instant for attempt {attemptIdx}"
    expectPeerExact p s!"ATTEMPT {attemptIdx} TLS"
    expectPeerExact p s!"ATTEMPT {attemptIdx} DROP"
    let nextPending ← waitPending hc (fun n => n >= 1)
      s!"SC2 next retry timer after attempt {attemptIdx}"
    require (nextPending >= 1)
      s!"SC2 expected a next retry timer after attempt {attemptIdx}"
    requireNow hc deadline s!"SC2 clock after arming next timer {attemptIdx}"
    if delayMs == 100 then deadline := deadline + 200000000
    else if delayMs == 200 then deadline := deadline + 400000000
    else if delayMs == 400 then deadline := deadline + 800000000
    else if delayMs == 800 then deadline := deadline + 1000000000
    else deadline := deadline + 1000000000
    attemptIdx := attemptIdx + 1
  -- Attempt 7 at 3500 ms completes and sends S2C2:recovered.
  require (deadline == 3500000000) s!"SC2 schedule internal mismatch: {deadline}"
  -- The final advance has not happened yet: deadline is 3500 ms and the
  -- supervisor timer is armed there. Advance to it.
  advanceClock hc
  requireNow hc 3500000000 "SC2 attempt 7 instant"
  let _ ← expectHandshake p 7 2 false
  let recovered := payloadOf "S2C2:recovered"
  let _ ← expectInbound p 0 (be32Tag 0) recovered "SC2 recovered"
  let recvRes ← LeanIn.Task.MonadAwait.await hRecv
  let received ← expectSupOk recvRes "SC2 pending receive"
  expectReceivedData received 0 (be32Tag 0) recovered 2 "SC2 pending receive"
  expectAcceptedClientDisposition p 0 "SC2 recovered auto-settle"
  -- Second loss on epoch 2 resets the failure count: next attempt at 3600 ms.
  let hRecv2 ← LeanIn.Task.MonadAsync.spawn
    (captureSup (AmqpLeanIn.Supervisor.receive s))
  let _ ← supAccounting s
  pSendLine p "RESET"
  expectPeerExact p "RESET_DONE"
  let p2 ← waitPending hc (fun n => n >= 1) "SC2 second timer"
  require (p2 >= 1) s!"SC2 expected armed timer after second loss, got {p2}"
  requireNow hc 3500000000 "SC2 before second recovery"
  scheduleMarker hc 3599000000
  advanceClock hc
  requireNow hc 3599000000 "SC2 second 99 ms marker"
  let _ ← probeExpectStats p 7 2 "SC2 second pre-deadline probe"
  advanceClock hc
  requireNow hc 3600000000 "SC2 second deadline instant"
  let _ ← expectHandshake p 8 3 false
  let again := payloadOf "S2C2:recovered-again"
  let _ ← expectInbound p 0 (be32Tag 0) again "SC2 recovered again"
  let recvRes2 ← LeanIn.Task.MonadAwait.await hRecv2
  let received2 ← expectSupOk recvRes2 "SC2 second pending receive"
  expectReceivedData received2 0 (be32Tag 0) again 3 "SC2 second pending receive"
  expectAcceptedClientDisposition p 0 "SC2 recovered-again auto-settle"

/-! ## SC3 — idle transport drop detected by the root pump -/

private def scenarioSC3 (e : Exec) (p : Peer) : EA Unit := do
  let hc ← ioA Runtime.HarnessClock.new
  let s ← connectSupervisor e p (optionsFor hc)
  let _ ← expectHandshake p 1 1 false
  pSendLine p "RESET"
  expectPeerExact p "RESET_DONE"
  let p0 ← waitPending hc (fun n => n >= 1) "SC3 idle-drop retry timer"
  require (p0 >= 1) s!"SC3 expected armed retry timer with no caller operation, pending={p0}"
  requireNow hc 0 "SC3 after idle drop"
  let _ ← probeExpectStats p 1 1 "SC3 before advance"
  scheduleMarker hc 99000000
  advanceClock hc
  requireNow hc 99000000 "SC3 99 ms marker"
  let _ ← probeExpectStats p 1 1 "SC3 at 99 ms"
  advanceClock hc
  requireNow hc 100000000 "SC3 100 ms deadline"
  let _ ← expectHandshake p 2 2 false
  let replacement := payloadOf "S2C3:replacement"
  let _ ← expectInbound p 0 (be32Tag 0) replacement "SC3 replacement"
  let received ← supReceive s
  expectReceivedData received 0 (be32Tag 0) replacement 2 "SC3 receive"
  expectAcceptedClientDisposition p 0 "SC3 replacement auto-settle"
  let request := payloadOf "S2C3:request"
  let id ← supSend s request
  expectOutbound p id request "SC3 send"

/-! ## SC4 — links re-attach in retained order -/

private def scenarioSC4 (e : Exec) (p : Peer) : EA Unit := do
  let hc ← ioA Runtime.HarnessClock.new
  let s ← connectSupervisor e p (optionsFor hc)
  let hs1 ← expectHandshake p 1 1 false
  match hs1.attaches with
  | [a1, a2] =>
      require (a1.name == "send" && a1.role == false)
        s!"SC4 initial first Attach differs: {a1.name}/{a1.role}"
      require (a2.name == "receive" && a2.role == true)
        s!"SC4 initial second Attach differs: {a2.name}/{a2.role}"
      require (a1.handle != a2.handle)
        s!"SC4 initial Attach handles are not distinct"
  | _ => failAssert s!"SC4 initial Attach count differs: {hs1.attaches.length}"
  let hRecv ← LeanIn.Task.MonadAsync.spawn
    (captureSup (AmqpLeanIn.Supervisor.receive s))
  let _ ← supAccounting s
  pSendLine p "RESET"
  expectPeerExact p "RESET_DONE"
  let p0 ← waitPending hc (fun n => n >= 1) "SC4 retry timer"
  require (p0 >= 1) s!"SC4 expected armed retry timer, pending={p0}"
  requireNow hc 0 "SC4 after reset"
  scheduleMarker hc 99000000
  advanceClock hc
  requireNow hc 99000000 "SC4 99 ms marker"
  let _ ← probeExpectStats p 1 1 "SC4 at 99 ms"
  advanceClock hc
  requireNow hc 100000000 "SC4 100 ms deadline"
  let hs2 ← expectHandshake p 2 2 false
  match hs2.attaches with
  | [b1, b2] =>
      let initialPairs := hs1.attaches.map (fun a => (a.name, a.role))
      let replacementPairs := hs2.attaches.map (fun a => (a.name, a.role))
      require (initialPairs == [("send", false), ("receive", true)])
        s!"SC4 initial ordered Attach pairs differ: {repr initialPairs}"
      require (replacementPairs == initialPairs)
        s!"SC4 replacement ordered Attach pairs differ: {repr replacementPairs}"
      require (b1.handle != b2.handle)
        s!"SC4 replacement Attach handles are not distinct"
  | _ => failAssert s!"SC4 replacement Attach count differs: {hs2.attaches.length}"
  let replacement := payloadOf "S2C4:replacement"
  let _ ← expectInbound p 0 (be32Tag 0) replacement "SC4 replacement"
  let recvRes ← LeanIn.Task.MonadAwait.await hRecv
  let received ← expectSupOk recvRes "SC4 pending receive"
  expectReceivedData received 0 (be32Tag 0) replacement 2 "SC4 pending receive"
  expectAcceptedClientDisposition p 0 "SC4 replacement auto-settle"
  let request := payloadOf "S2C4:request"
  let id ← supSend s request
  expectOutbound p id request "SC4 send"

/-! ## SC5 — peer-settled delivery survives reconnect and is not replayed -/

private def scenarioSC5 (e : Exec) (p : Peer) : EA Unit := do
  let hc ← ioA Runtime.HarnessClock.new
  let s ← connectSupervisor e p (optionsFor hc)
  let _ ← expectHandshake p 1 1 false
  let request := payloadOf "S2C5:request"
  let id ← supSend s request
  require (id == 0) s!"SC5 first send returned {id}, expected 0"
  expectOutbound p id request "SC5 request"
  expectAcceptedPeerDisposition p 0 "SC5 peer settle"
  let barrier := payloadOf "S2C5:barrier"
  let _ ← expectInbound p 0 (be32Tag 0) barrier "SC5 barrier"
  let received ← supReceive s
  expectReceivedData received 0 (be32Tag 0) barrier 1 "SC5 barrier receive"
  expectAcceptedClientDisposition p 0 "SC5 barrier auto-settle"
  let accepted := outcomeValue "accepted"
  let acct1 ← supAccounting s
  require (acct1.epoch == 1) s!"SC5 pre-drop epoch differs: {acct1.epoch}"
  require (entriesMatch acct1.settled [(1, id, be32Tag id, some accepted)])
    s!"SC5 pre-drop settled differs: {repr acct1.settled}"
  require (acct1.outstanding.isEmpty && acct1.receivedUnsettled.isEmpty &&
      acct1.linkDetached.isEmpty)
    s!"SC5 pre-drop other lists are not empty: {repr acct1}"
  pSendLine p "RESET"
  expectPeerExact p "RESET_DONE"
  let p0 ← waitPending hc (fun n => n >= 1) "SC5 retry timer"
  require (p0 >= 1) s!"SC5 expected armed retry timer, pending={p0}"
  scheduleMarker hc 99000000
  advanceClock hc
  requireNow hc 99000000 "SC5 99 ms marker"
  let _ ← probeExpectStats p 1 1 "SC5 at 99 ms"
  advanceClock hc
  requireNow hc 100000000 "SC5 100 ms deadline"
  let _ ← expectHandshake p 2 2 false
  let replacement := payloadOf "S2C5:replacement"
  let _ ← expectInbound p 0 (be32Tag 0) replacement "SC5 replacement"
  let acct2 ← supAccounting s
  require (entriesEq acct2.settled acct1.settled)
    s!"SC5 post-drop settled differs: {repr acct2.settled}"
  require (acct2.outstanding.isEmpty && acct2.receivedUnsettled.isEmpty &&
      acct2.linkDetached.isEmpty)
    s!"SC5 post-drop other lists are not empty: {repr acct2}"
  let received2 ← supReceive s
  expectReceivedData received2 0 (be32Tag 0) replacement 2 "SC5 replacement receive"
  expectAcceptedClientDisposition p 0 "SC5 replacement auto-settle"
  let marker := payloadOf "S2C5:marker"
  let id2 ← supSend s marker
  expectOutbound p id2 marker "SC5 marker send"
  let count ← countTransfers p (toHex request)
  require (count == 1) s!"SC5 request transfer count is {count}, expected 1"

/-! ## SC6 — on loss deferred deliveries are link-detached; no old tag settled -/

private def scenarioSC6 (e : Exec) (p : Peer) : EA Unit := do
  let hc ← ioA Runtime.HarnessClock.new
  let s ← connectSupervisor e p (optionsFor hc .deferred none)
  let _ ← expectHandshake p 1 1 false
  let oldMsg := payloadOf "S2C6:old"
  let _ ← expectInbound p 0 (be32Tag 0) oldMsg "SC6 old inbound"
  let dOld ← supReceiveDeferred s
  require (deliveryEpoch dOld == 1) s!"SC6 d_old epoch differs: {deliveryEpoch dOld}"
  require (deliveryId dOld == 0) s!"SC6 d_old id differs: {deliveryId dOld}"
  require (deliveryTag dOld == (be32Tag 0).data)
    s!"SC6 d_old tag differs"
  match messageData? (deliveryMessage dOld) with
  | some data => require (data == oldMsg) s!"SC6 d_old payload differs"
  | none => failAssert "SC6 d_old message is not one Data section"
  let detOld1 ← supLinkDetached s dOld
  require (detOld1 == false) s!"SC6 d_old linkDetached before loss is true"
  let acct1 ← supAccounting s
  require (acct1.epoch == 1) s!"SC6 pre-loss epoch differs: {acct1.epoch}"
  require (entriesMatch acct1.receivedUnsettled [(1, 0, be32Tag 0, none)])
    s!"SC6 pre-loss receivedUnsettled differs: {repr acct1.receivedUnsettled}"
  require (acct1.linkDetached.isEmpty && acct1.settled.isEmpty &&
      acct1.outstanding.isEmpty)
    s!"SC6 pre-loss other lists are not empty: {repr acct1}"
  pSendLine p "RESET"
  expectPeerExact p "RESET_DONE"
  let p0 ← waitPending hc (fun n => n >= 1) "SC6 retry timer"
  require (p0 >= 1) s!"SC6 expected armed retry timer, pending={p0}"
  scheduleMarker hc 99000000
  advanceClock hc
  requireNow hc 99000000 "SC6 99 ms marker"
  let _ ← probeExpectStats p 1 1 "SC6 at 99 ms"
  advanceClock hc
  requireNow hc 100000000 "SC6 100 ms deadline"
  let _ ← expectHandshake p 2 2 false
  let newMsg := payloadOf "S2C6:new"
  let _ ← expectInbound p 0 (be32Tag 0) newMsg "SC6 new inbound"
  let dNew ← supReceiveDeferred s
  require (deliveryEpoch dNew == 2) s!"SC6 d_new epoch differs: {deliveryEpoch dNew}"
  require (deliveryId dNew == 0) s!"SC6 d_new id differs: {deliveryId dNew}"
  require (deliveryTag dNew == (be32Tag 0).data) s!"SC6 d_new tag differs"
  match messageData? (deliveryMessage dNew) with
  | some data => require (data == newMsg) s!"SC6 d_new payload differs"
  | none => failAssert "SC6 d_new message is not one Data section"
  require (deliveryEpoch dNew != deliveryEpoch dOld)
    s!"SC6 d_new shares the old delivery epoch"
  let detOld ← supLinkDetached s dOld
  require (detOld == true) s!"SC6 d_old is not link-detached after loss"
  let detNew ← supLinkDetached s dNew
  require (detNew == false) s!"SC6 d_new is link-detached before loss"
  let acct2 ← supAccounting s
  require (acct2.epoch == 2) s!"SC6 after-loss epoch differs: {acct2.epoch}"
  require (entriesMatch acct2.linkDetached [(1, 0, be32Tag 0, none)])
    s!"SC6 linkDetached differs: {repr acct2.linkDetached}"
  require (entriesMatch acct2.receivedUnsettled [(2, 0, be32Tag 0, none)])
    s!"SC6 receivedUnsettled differs: {repr acct2.receivedUnsettled}"
  require (acct2.settled.isEmpty && acct2.outstanding.isEmpty)
    s!"SC6 settled/outstanding should be empty: {repr acct2}"
  -- Old-epoch settlement refusals put no frame on the wire.
  let oldEpochError : SError := .linkDetached 1
  match ← captureSup (AmqpLeanIn.Supervisor.accept s dOld) with
  | .error e => require (e == oldEpochError) s!"SC6 accept old returned {repr e}"
  | .ok _ => failAssert "SC6 accept old succeeded instead of .linkDetached 1"
  match ← captureSup (AmqpLeanIn.Supervisor.release s dOld) with
  | .error e => require (e == oldEpochError) s!"SC6 release old returned {repr e}"
  | .ok _ => failAssert "SC6 release old succeeded instead of .linkDetached 1"
  match ← captureSup (AmqpLeanIn.Supervisor.reject s dOld) with
  | .error e => require (e == oldEpochError) s!"SC6 reject old returned {repr e}"
  | .ok _ => failAssert "SC6 reject old succeeded instead of .linkDetached 1"
  let marker := payloadOf "S2C6:barrier"
  let markerId ← supSend s marker
  expectOutbound p markerId marker "SC6 marker"
  let stats0 ← probeExpectStats p 2 2 "SC6 after marker before new accept"
  require (stats0.dispositions == 0)
    s!"SC6 peer parsed {stats0.dispositions} client dispositions before new accept"
  match ← captureSup (AmqpLeanIn.Supervisor.accept s dNew) with
  | .ok () => pure ()
  | .error e => failAssert s!"SC6 accept new returned {repr e}"
  expectAcceptedClientDisposition p 0 "SC6 new accept"
  let stats1 ← probeExpectStats p 2 2 "SC6 after new accept"
  require (stats1.dispositions == 1)
    s!"SC6 peer parsed {stats1.dispositions} dispositions, expected 1"
  let acct3 ← supAccounting s
  require (entriesMatch acct3.linkDetached [(1, 0, be32Tag 0, none)])
    s!"SC6 final linkDetached differs: {repr acct3.linkDetached}"
  require (acct3.receivedUnsettled.isEmpty && acct3.settled.isEmpty)
    s!"SC6 final receivedUnsettled/settled should be empty: {repr acct3}"
  require (entriesMatch acct3.outstanding [(2, markerId, be32Tag markerId, none)])
    s!"SC6 final outstanding differs: {repr acct3.outstanding}"
  let detOldEnd ← supLinkDetached s dOld
  let detNewEnd ← supLinkDetached s dNew
  require (detOldEnd == true && detNewEnd == false)
    s!"SC6 final linkDetached flags differ: old={detOldEnd} new={detNewEnd}"

/-! ## SC7 — on loss unsettled outbound deliveries are link-detached -/

private def scenarioSC7 (e : Exec) (p : Peer) : EA Unit := do
  let hc ← ioA Runtime.HarnessClock.new
  let s ← connectSupervisor e p (optionsFor hc)
  let _ ← expectHandshake p 1 1 false
  let unsettled := payloadOf "S2C7:unsettled"
  let id ← supSend s unsettled
  expectOutbound p id unsettled "SC7 unsettled"
  let acct1 ← supAccounting s
  require (acct1.epoch == 1) s!"SC7 pre-drop epoch differs: {acct1.epoch}"
  require (entriesMatch acct1.outstanding [(1, id, be32Tag id, none)])
    s!"SC7 pre-drop outstanding differs: {repr acct1.outstanding}"
  require (acct1.settled.isEmpty && acct1.linkDetached.isEmpty &&
      acct1.receivedUnsettled.isEmpty)
    s!"SC7 pre-drop other lists are not empty: {repr acct1}"
  pSendLine p "RESET"
  expectPeerExact p "RESET_DONE"
  let p0 ← waitPending hc (fun n => n >= 1) "SC7 retry timer"
  require (p0 >= 1) s!"SC7 expected armed retry timer, pending={p0}"
  scheduleMarker hc 99000000
  advanceClock hc
  requireNow hc 99000000 "SC7 99 ms marker"
  let _ ← probeExpectStats p 1 1 "SC7 at 99 ms"
  advanceClock hc
  requireNow hc 100000000 "SC7 100 ms deadline"
  let _ ← expectHandshake p 2 2 false
  let replacement := payloadOf "S2C7:replacement"
  let _ ← expectInbound p 0 (be32Tag 0) replacement "SC7 replacement"
  let received ← supReceive s
  expectReceivedData received 0 (be32Tag 0) replacement 2 "SC7 receive"
  expectAcceptedClientDisposition p 0 "SC7 replacement auto-settle"
  let acct2 ← supAccounting s
  require (acct2.epoch == 2) s!"SC7 after-loss epoch differs: {acct2.epoch}"
  require (acct2.outstanding.isEmpty)
    s!"SC7 outstanding should be empty: {repr acct2.outstanding}"
  require (entriesMatch acct2.linkDetached [(1, id, be32Tag id, none)])
    s!"SC7 linkDetached differs: {repr acct2.linkDetached}"
  require (acct2.settled.isEmpty && acct2.receivedUnsettled.isEmpty)
    s!"SC7 settled/receivedUnsettled should be empty: {repr acct2}"
  let marker := payloadOf "S2C7:marker"
  let id2 ← supSend s marker
  expectOutbound p id2 marker "SC7 marker"
  let count ← countTransfers p (toHex unsettled)
  require (count == 1) s!"SC7 unsettled transfer count is {count}, expected 1"

/-! ## SC8 — cumulative settled ledger across epochs and close -/

private def scenarioSC8 (e : Exec) (p : Peer) : EA Unit := do
  let hc ← ioA Runtime.HarnessClock.new
  let s ← connectSupervisor e p (optionsFor hc)
  let _ ← expectHandshake p 1 1 false
  let one := payloadOf "S2C8:one"
  let two := payloadOf "S2C8:two"
  let id0 ← supSend s one
  require (id0 == 0) s!"SC8 first send returned {id0}, expected 0"
  let id1 ← supSend s two
  require (id1 == 1) s!"SC8 second send returned {id1}, expected 1"
  expectOutbound p 0 one "SC8 one"
  expectOutbound p 1 two "SC8 two"
  expectAcceptedPeerDisposition p 0 "SC8 peer settle 0"
  expectAcceptedPeerDisposition p 1 "SC8 peer settle 1"
  let barrier1 := payloadOf "S2C8:barrier1"
  let _ ← expectInbound p 0 (be32Tag 0) barrier1 "SC8 barrier1"
  let received1 ← supReceive s
  expectReceivedData received1 0 (be32Tag 0) barrier1 1 "SC8 barrier1 receive"
  expectAcceptedClientDisposition p 0 "SC8 barrier1 auto-settle"
  let accepted := outcomeValue "accepted"
  let expected1 : List (Nat × Nat × ByteArray × Option SpecAMQP.Spec.Codec.Value) :=
    [(1, 0, be32Tag 0, some accepted), (1, 1, be32Tag 1, some accepted)]
  let acctA ← supAccounting s
  require (acctA.epoch == 1) s!"SC8 epoch1 first read differs: {acctA.epoch}"
  require (entriesMatch acctA.settled expected1)
    s!"SC8 epoch1 settled differs: {repr acctA.settled}"
  require (acctA.outstanding.isEmpty && acctA.receivedUnsettled.isEmpty &&
      acctA.linkDetached.isEmpty)
    s!"SC8 epoch1 other lists are not empty: {repr acctA}"
  let acctB ← supAccounting s
  require (entriesEq acctB.settled acctA.settled &&
      accountingUnsettledEmpty acctB)
    s!"SC8 repeated accounting read differs: {repr acctB}"
  let hRecv ← LeanIn.Task.MonadAsync.spawn
    (captureSup (AmqpLeanIn.Supervisor.receive s))
  let _ ← supAccounting s
  pSendLine p "RESET"
  expectPeerExact p "RESET_DONE"
  let p0 ← waitPending hc (fun n => n >= 1) "SC8 retry timer"
  require (p0 >= 1) s!"SC8 expected armed retry timer, pending={p0}"
  requireNow hc 0 "SC8 after reset"
  scheduleMarker hc 99000000
  advanceClock hc
  requireNow hc 99000000 "SC8 99 ms marker"
  let _ ← probeExpectStats p 1 1 "SC8 at 99 ms"
  advanceClock hc
  requireNow hc 100000000 "SC8 100 ms deadline"
  let _ ← expectHandshake p 2 2 false
  let three := payloadOf "S2C8:three"
  let id2 ← supSend s three
  require (id2 == 0) s!"SC8 epoch2 send returned {id2}, expected 0"
  expectOutbound p 0 three "SC8 three"
  expectAcceptedPeerDisposition p 0 "SC8 epoch2 peer settle"
  let barrier2 := payloadOf "S2C8:barrier2"
  let _ ← expectInbound p 0 (be32Tag 0) barrier2 "SC8 barrier2"
  let recvRes ← LeanIn.Task.MonadAwait.await hRecv
  let received2 ← expectSupOk recvRes "SC8 pending receive"
  expectReceivedData received2 0 (be32Tag 0) barrier2 2 "SC8 barrier2 receive"
  expectAcceptedClientDisposition p 0 "SC8 barrier2 auto-settle"
  let expected2 : List (Nat × Nat × ByteArray × Option SpecAMQP.Spec.Codec.Value) :=
    [(1, 0, be32Tag 0, some accepted), (1, 1, be32Tag 1, some accepted),
     (2, 0, be32Tag 0, some accepted)]
  let acctC ← supAccounting s
  require (acctC.epoch == 2) s!"SC8 epoch2 first read differs: {acctC.epoch}"
  require (entriesMatch acctC.settled expected2)
    s!"SC8 epoch2 settled differs: {repr acctC.settled}"
  require (acctC.outstanding.isEmpty && acctC.receivedUnsettled.isEmpty &&
      acctC.linkDetached.isEmpty)
    s!"SC8 epoch2 other lists are not empty: {repr acctC}"
  let acctD ← supAccounting s
  require (entriesEq acctD.settled acctC.settled)
    s!"SC8 epoch2 repeated accounting read differs: {repr acctD}"
  let closed ← supClose s
  require (entriesEq closed.settled acctC.settled)
    s!"SC8 close settled differs: {repr closed.settled}"
  require (closed.epoch == 2 && accountingUnsettledEmpty closed)
    s!"SC8 close accounting differs: {repr closed}"
  expectClosed (← captureSup (AmqpLeanIn.Supervisor.accounting s)) "SC8 post-close accounting"

/-! ## SC9 — close during a pending retry cancels the timer -/

private def scenarioSC9 (e : Exec) (p : Peer) : EA Unit := do
  let hc ← ioA Runtime.HarnessClock.new
  let s ← connectSupervisor e p (optionsFor hc)
  let _ ← expectHandshake p 1 1 false
  let hRecv ← LeanIn.Task.MonadAsync.spawn
    (captureSup (AmqpLeanIn.Supervisor.receive s))
  let _ ← supAccounting s
  pSendLine p "RESET"
  expectPeerExact p "RESET_DONE"
  let p0 ← waitPending hc (fun n => n == 1) "SC9 single retry timer"
  require (p0 == 1) s!"SC9 expected pending == 1 before close, got {p0}"
  requireNow hc 0 "SC9 before close"
  let closed ← supClose s
  requireNow hc 0 "SC9 immediately after close"
  let p1 ← clockPending hc
  require (p1 == 0) s!"SC9 expected pending == 0 after close, got {p1}"
  let closedError : SError := .closed
  match ← LeanIn.Task.MonadAwait.await hRecv with
  | .error e =>
      require (e == closedError) s!"SC9 pending receive returned {repr e}"
  | .ok _ => failAssert "SC9 pending receive returned a message instead of .closed"
  require (closed.epoch == 1 && accountingEmpty closed)
    s!"SC9 close accounting differs: {repr closed}"
  scheduleMarker hc 150000000
  advanceClock hc
  requireNow hc 150000000 "SC9 after 150 ms marker"
  let _ ← probeExpectStats p 1 1 "SC9 after close and advance"
  let closed2 ← supClose s
  require (settledEq closed2 closed) s!"SC9 second close differs: {repr closed2}"
  expectClosed (← captureSup (AmqpLeanIn.Supervisor.accounting s)) "SC9 post-close accounting"
  expectClosed (← captureSup (AmqpLeanIn.Supervisor.send s (dataMessage (payloadOf "S2C9:closed"))))
    "SC9 post-close send"
  expectClosed (← captureSup (AmqpLeanIn.Supervisor.receive s)) "SC9 post-close receive"

/-! ## SC10 — retained protocol failure is terminal and returned by close -/

private def scenarioSC10 (e : Exec) (p : Peer) : EA Unit := do
  let hc ← ioA Runtime.HarnessClock.new
  let s ← connectSupervisor e p (optionsFor hc)
  let _ ← expectHandshake p 1 1 false
  let hRecv ← LeanIn.Task.MonadAsync.spawn
    (captureSup (AmqpLeanIn.Supervisor.receive s))
  let _ ← supAccounting s
  pSendLine p "FAULT"
  expectPeerExact p "FAULT_SENT"
  let recvRes ← LeanIn.Task.MonadAwait.await hRecv
  let err ← match recvRes with
    | .error e => pure e
    | .ok _ => failAssert "SC10 pending receive returned a message instead of a protocol failure"
  let framing := SpecAMQP.Spec.Connection.framingError
  require (match err with
      | .client (.protocol c r _) => c == framing && r == "malformed"
      | _ => false)
    s!"SC10 pending receive expected .client (.protocol framingError malformed), got {repr err}"
  scheduleMarker hc 150000000
  advanceClock hc
  requireNow hc 150000000 "SC10 after 150 ms marker"
  let pendingAfter ← clockPending hc
  require (pendingAfter == 0)
    s!"SC10 expected no retry timer after terminal failure, pending={pendingAfter}"
  let _ ← probeExpectStats p 1 1 "SC10 after terminal failure"
  let closeRes1 ← awaitWithin 10000 "SC10 first close"
    (captureSup (AmqpLeanIn.Supervisor.close s))
  match closeRes1 with
  | .error e => require (e == err) s!"SC10 close returned {repr e}, expected {repr err}"
  | .ok _ => failAssert "SC10 close returned success instead of the retained failure"
  let closeRes2 ← awaitWithin 10000 "SC10 second close"
    (captureSup (AmqpLeanIn.Supervisor.close s))
  match closeRes2 with
  | .error e => require (e == err) s!"SC10 second close returned {repr e}, expected {repr err}"
  | .ok _ => failAssert "SC10 second close returned success instead of the retained failure"
  let _ ← probeExpectStats p 1 1 "SC10 after closes"
  expectClosed (← captureSup (AmqpLeanIn.Supervisor.accounting s)) "SC10 post-close accounting"

/-! ## SC11 — clean peer episode end reconnects at 100 ms -/

private def scenarioSC11 (e : Exec) (p : Peer) : EA Unit := do
  let hc ← ioA Runtime.HarnessClock.new
  let s ← connectSupervisor e p (optionsFor hc)
  let _ ← expectHandshake p 1 1 false
  let hRecv ← LeanIn.Task.MonadAsync.spawn
    (captureSup (AmqpLeanIn.Supervisor.receive s))
  let _ ← supAccounting s
  expectPeerExact p "CLEAN_CLOSE_SENT"
  let p0 ← waitPending hc (fun n => n >= 1) "SC11 retry timer"
  require (p0 >= 1) s!"SC11 expected armed retry timer after clean close, pending={p0}"
  requireNow hc 0 "SC11 after clean close"
  scheduleMarker hc 99000000
  advanceClock hc
  requireNow hc 99000000 "SC11 99 ms marker"
  let _ ← probeExpectStats p 1 1 "SC11 at 99 ms"
  advanceClock hc
  requireNow hc 100000000 "SC11 100 ms deadline"
  let _ ← expectHandshake p 2 2 false
  let replacement := payloadOf "S2C11:replacement"
  let _ ← expectInbound p 0 (be32Tag 0) replacement "SC11 replacement"
  let recvRes ← LeanIn.Task.MonadAwait.await hRecv
  let received ← expectSupOk recvRes "SC11 pending receive"
  expectReceivedData received 0 (be32Tag 0) replacement 2 "SC11 pending receive"
  expectAcceptedClientDisposition p 0 "SC11 replacement auto-settle"
  let marker := payloadOf "S2C11:marker"
  let id ← supSend s marker
  expectOutbound p id marker "SC11 marker"

/-! ## SC12 — authentication refusal on a replacement is terminal -/

private def scenarioSC12 (e : Exec) (p : Peer) : EA Unit := do
  let hc ← ioA Runtime.HarnessClock.new
  let opts := optionsFor hc .autoSettle (some AmqpLeanIn.Auth.handler)
  let s ← connectSupervisor e p opts
  let hs1 ← expectHandshake p 1 1 true
  match hs1.saslInit with
  | some line =>
      require (!containsSub line "S2-SYNTHETIC")
        "SC12 peer SASL_INIT report contains a synthetic credential value"
  | none => failAssert "SC12 initial handshake carried no SASL_INIT report"
  let hRecv ← LeanIn.Task.MonadAsync.spawn
    (captureSup (AmqpLeanIn.Supervisor.receive s))
  let _ ← supAccounting s
  pSendLine p "RESET"
  expectPeerExact p "RESET_DONE"
  let p0 ← waitPending hc (fun n => n >= 1) "SC12 retry timer"
  require (p0 >= 1) s!"SC12 expected armed retry timer, pending={p0}"
  requireNow hc 0 "SC12 after reset"
  scheduleMarker hc 99000000
  advanceClock hc
  requireNow hc 99000000 "SC12 99 ms marker"
  let _ ← probeExpectStats p 1 1 "SC12 at 99 ms"
  advanceClock hc
  requireNow hc 100000000 "SC12 100 ms deadline"
  expectPeerExact p "ATTEMPT 2 TLS"
  let saslLine ← peerLine p "SASL_INIT"
  match parseSaslInit saslLine with
  | some (mech, n) =>
      require (mech == "PLAIN" && n > 0)
        s!"SC12 replacement SASL_INIT differs: '{saslLine}'"
  | none => failSetup s!"malformed SASL_INIT line: {saslLine}"
  require (!containsSub saslLine "S2-SYNTHETIC")
    "SC12 peer SASL_INIT report contains a synthetic credential value"
  expectPeerExact p "AUTH_REFUSED"
  let _ ← probeExpectStats p 2 1 "SC12 after refusal"
  let recvRes ← LeanIn.Task.MonadAwait.await hRecv
  let authError : SError := .client (.authentication "PLAIN" "auth")
  match recvRes with
  | .error e =>
      require (e == authError)
        s!"SC12 pending receive returned {repr e}, expected .client (.authentication PLAIN auth)"
  | .ok _ => failAssert "SC12 pending receive returned a message instead of an authentication failure"
  scheduleMarker hc 1100000000
  advanceClock hc
  requireNow hc 1100000000 "SC12 after 1000 ms marker"
  let pendingAfter ← clockPending hc
  require (pendingAfter == 0)
    s!"SC12 expected no timer after terminal refusal, pending={pendingAfter}"
  let _ ← probeExpectStats p 2 1 "SC12 after further advance"
  match ← captureSup (AmqpLeanIn.Supervisor.close s) with
  | .error e =>
      require (e == authError)
        s!"SC12 close returned {repr e}, expected .client (.authentication PLAIN auth)"
  | .ok _ => failAssert "SC12 close returned success instead of the retained authentication failure"
  match ← captureSup (AmqpLeanIn.Supervisor.close s) with
  | .error e =>
      require (e == authError)
        s!"SC12 second close returned {repr e}, expected .client (.authentication PLAIN auth)"
  | .ok _ => failAssert "SC12 second close returned success instead of the retained authentication failure"

/-! ## SC13 — initial configuration refusal returns typed .client .config -/

private def scenarioSC13 (e : Exec) (p : Peer) : EA Unit := do
  let hc ← ioA Runtime.HarnessClock.new
  let opts := optionsFor hc .autoSettle (some AmqpLeanIn.Auth.handler)
  let port ← peerPort p
  let res ← captureSup
    (AmqpLeanIn.Supervisor.connect e (Runtime.loopback port.toUInt16) "localhost" opts)
  match res with
  | .error err =>
      require (match err with | .client .config => true | _ => false)
        s!"SC13 connect expected .client .config, got {repr err}"
  | .ok _ => failAssert "SC13 connect returned a supervisor despite one policy variable"
  expectPeerExact p "ATTEMPT 1 TLS"
  expectPeerExact p "ATTEMPT 1 NO-AMQP"
  let _ ← probeExpectStats p 1 0 "SC13 after refusal"
  let pendingAfter ← clockPending hc
  require (pendingAfter == 0)
    s!"SC13 expected no retry timer after config refusal, pending={pendingAfter}"
  scheduleMarker hc 100000000
  advanceClock hc
  requireNow hc 100000000 "SC13 after 100 ms marker"
  let _ ← probeExpectStats p 1 0 "SC13 after further advance"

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

end SupervisorContract

open SupervisorContract

public def main (args : List String) : IO UInt32 := do
  let id := match args with
    | [id] => id
    | _ => ""
  let runOne (id : String) : IO Unit :=
    match id with
    | "SC1" => runScenario "sc1" scenarioSC1
    | "SC2" => runScenario "sc2" scenarioSC2
    | "SC3" => runScenario "sc3" scenarioSC3
    | "SC4" => runScenario "sc4" scenarioSC4
    | "SC5" => runScenario "sc5" scenarioSC5
    | "SC6" => runScenario "sc6" scenarioSC6
    | "SC7" => runScenario "sc7" scenarioSC7
    | "SC8" => runScenario "sc8" scenarioSC8
    | "SC9" => runScenario "sc9" scenarioSC9
    | "SC10" => runScenario "sc10" scenarioSC10
    | "SC11" => runScenario "sc11" scenarioSC11
    | "SC12" => runScenario "sc12" scenarioSC12
    | "SC13" => runScenario "sc13" scenarioSC13
    | _ => throw (IO.userError s!"SETUP: unknown scenario '{id}'")
  let status ←
    try
      if id.isEmpty then
        throw (IO.userError "SETUP: usage: amqp-leanin-supervisor-contract SC1..SC13")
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
