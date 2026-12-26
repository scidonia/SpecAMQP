import LeanIn
import LeanIn.Runtime.Net
import LeanIn.Runtime.Clock
import LeanIn.Async
import Tls
import AmqpLeanIn.Channel
import AmqpLeanIn.Error
import AmqpLeanIn.Client
import AmqpLeanIn.Auth
import Client.Profile.ServiceBus

/-!
# Authentication behavior-contract driver

Compiled caller for the `AmqpLeanIn.Auth` contracts AUTH1–AUTH9. The scenario
identifier is the single command-line argument. Exit status 0 means the
scenario's own assertion holds, 1 means its own assertion failed, and 2 means a
setup failure that never reached the assertion.

Every scenario drives the public `AmqpLeanIn.Auth` and `AmqpLeanIn.Client`
boundary and the independent loopback peer `peer.py`. Fixed synthetic values,
the fixed PEM fixtures under `../channel/fixtures/`, and peer report lines are
stated in the contract. No assertion reads elapsed time or random input;
`HarnessClock` supplies virtual time. Failure output carries fixed relation
labels and structural counts only, never credential bytes or peer hex lines.
-/

open LeanIn
open AmqpLeanIn

namespace AuthContract

private abbrev Exec := LeanIn.Sched.Executor LeanIn.Task.Item 256

private abbrev ClientHandle := AmqpLeanIn.Client.Client
private abbrev ClientError := AmqpLeanIn.Client.Error
private abbrev COptions := AmqpLeanIn.Client.Options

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

private def assertIO (cond : Bool) (msg : String) : IO Unit :=
  if cond then pure () else throw (IO.userError ("ASSERT: " ++ msg))

private def setupIO (cond : Bool) (msg : String) : IO Unit :=
  if cond then pure () else throw (IO.userError ("SETUP: " ++ msg))

/-! ## Fixed synthetic operands and fixtures -/

private def policyName : String := "A2-TEST-POLICY"
private def ordinaryKey : String := "A2-SYNTHETIC-KEY"
private def qujdKey : String := "QUJD"
private def sentinelKey : String := "A2-SENTINEL-KEY-9F3C"
private def challengeText : String := "A2-CHALLENGE"

private def trustedLeaf : String := "../channel/fixtures/trusted-leaf.pem"
private def trustedLeafKey : String := "../channel/fixtures/trusted-leaf-key.pem"
private def untrustedLeaf : String := "../channel/fixtures/untrusted-leaf.pem"
private def untrustedLeafKey : String := "../channel/fixtures/untrusted-leaf-key.pem"
private def trustedCa : String := "../channel/fixtures/trusted-ca.pem"

private def amqpHeaderBytes : ByteArray :=
  let xs : List UInt8 :=
    "AMQP".toUTF8.data.toList ++
      [UInt8.ofNat 0, UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0]
  ByteArray.mk xs.toArray

/-! ## Byte, hex, base64, and string helpers -/

private def bytesOfList (xs : List UInt8) : ByteArray :=
  ByteArray.mk xs.toArray

private def utf8List (s : String) : List UInt8 :=
  s.toUTF8.data.toList

private def derivedPlain (name key : String) : ByteArray :=
  bytesOfList ([0] ++ utf8List name ++ [0] ++ utf8List key)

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

private def hexCharLower (n : Nat) : Char :=
  if n < 10 then Char.ofNat (n + '0'.toNat)
  else Char.ofNat (n - 10 + 'a'.toNat)

private def hexCharUpper (n : Nat) : Char :=
  if n < 10 then Char.ofNat (n + '0'.toNat)
  else Char.ofNat (n - 10 + 'A'.toNat)

private def toHexWith (upper : Bool) (bytes : ByteArray) : String :=
  let ch := if upper then hexCharUpper else hexCharLower
  String.join (bytes.data.toList.map fun b =>
    String.ofList [ch (b.toNat / 16), ch (b.toNat % 16)])

private def toHex (bytes : ByteArray) : String := toHexWith false bytes

private def containsSub (hay needle : String) : Bool :=
  if needle.isEmpty then true else (hay.splitOn needle).length > 1

private def hitSentinel (text sentinel : String) : Bool :=
  containsSub text sentinel ||
    containsSub text (toHexWith false sentinel.toUTF8) ||
    containsSub text (toHexWith true sentinel.toUTF8)

private def b64Value (c : Char) : Option Nat :=
  if 'A' ≤ c && c ≤ 'Z' then some (c.toNat - 'A'.toNat)
  else if 'a' ≤ c && c ≤ 'z' then some (c.toNat - 'a'.toNat + 26)
  else if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat + 52)
  else if c == '+' || c == '-' then some 62
  else if c == '/' || c == '_' then some 63
  else if c == '=' then some 0
  else none

private def stripTrailingEq (cs : List Char) : List Char :=
  (cs.reverse.dropWhile (fun c => c == '=')).reverse

private def b64DecodeList : List Char → Option (List UInt8)
  | [] => some []
  | [_] => none
  | [a, b] => do
      let va ← b64Value a
      let vb ← b64Value b
      let n := va * 64 + vb
      pure ([UInt8.ofNat (n / 4)] : List UInt8)
  | [a, b, c] => do
      let va ← b64Value a
      let vb ← b64Value b
      let vc ← b64Value c
      let n := (va * 64 + vb) * 64 + vc
      pure ([UInt8.ofNat (n / 16), UInt8.ofNat ((n / 4) % 256)] : List UInt8)
  | a :: b :: c :: d :: rest => do
      let va ← b64Value a
      let vb ← b64Value b
      let vc ← b64Value c
      let vd ← b64Value d
      let n := ((va * 64 + vb) * 64 + vc) * 64 + vd
      let tail ← b64DecodeList rest
      let b1 := UInt8.ofNat ((n / 65536) % 256)
      let b2 := UInt8.ofNat ((n / 256) % 256)
      let b3 := UInt8.ofNat (n % 256)
      pure (b1 :: b2 :: b3 :: tail)

private def base64Decode (s : String) : Option ByteArray := do
  let bytes ← b64DecodeList (stripTrailingEq s.toList)
  pure (bytesOfList bytes)

private def pairwiseDistinct : List ByteArray → Bool
  | [] => true
  | x :: xs => xs.all (fun y => x != y) && pairwiseDistinct xs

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

private def parsePort (line : String) : Option Nat :=
  match stripPrefix "READY " line with
  | some rest => (chomp rest).toNat?
  | none => none

private def parseTwoPorts (line : String) : Option (Nat × Nat) :=
  match afterWord "READY" line with
  | some [a, b] => do
      let pa ← a.toNat?
      let pb ← b.toNat?
      pure (pa, pb)
  | _ => none

private def parseSaslInitHex (line : String) : Option (String × ByteArray) :=
  match afterWord "SASL_INIT" line with
  | some [mech, respHex] => do
      let bytes ← hexDecode respHex
      pure (mech, bytes)
  | _ => none

private def parseInitLength (line : String) : Option (String × Nat) :=
  match afterWord "SASL_INIT" line with
  | some [mech, lenTok] => do
      let nS ← stripPrefix "bytes=" lenTok
      let n ← nS.toNat?
      pure (mech, n)
  | _ => none

private def parseAfterLine (line : String) : Option (Nat × Nat × Nat) :=
  let kvs := kvsAfter "AMQP_AFTER" line
  match kv? kvs "octets", kv? kvs "amqp_header", kv? kvs "amqp_open" with
  | some o, some h, some p =>
      match o.toNat?, h.toNat?, p.toNat? with
      | some on, some hn, some pn => some (on, hn, pn)
      | _, _, _ => none
  | _, _, _ => none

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

private def nextPeerIO (p : Peer) (what : String) : IO String := do
  let line ← p.expectSomeLine what
  if line.startsWith "ERROR" || line.startsWith "PEER " then
    throw (IO.userError s!"SETUP: peer reported an error before {what}")
  pure line

private partial def readUntilPrefix (p : Peer) (pre what : String) (fuel : Nat) :
    IO (List String × String) := do
  if fuel == 0 then
    throw (IO.userError s!"SETUP: peer did not report {what}")
  else
    let line ← nextPeerIO p what
    if line.startsWith pre then
      pure ([], line)
    else
      let (rest, found) ← readUntilPrefix p pre what (fuel - 1)
      pure (line :: rest, found)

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
    failSetup s!"peer reported an error before {what}"
  else pure line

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

private def newClockIO : IO Runtime.Clock := do
  let hc ← Runtime.HarnessClock.new
  pure (Runtime.HarnessClock.clock hc)

private def baseOptions (clock : Runtime.Clock) : COptions :=
  { clock := clock
    caFile := some trustedCa }

private inductive ConnectOutcome where
  | connected (closed : Bool)
  | refused (error : ClientError)

private def runConnectCloseInFresh (addr : Std.Net.SocketAddress)
    (opts : COptions) : IO ConnectOutcome := do
  let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
  let cell ← Std.Mutex.new (none : Option ConnectOutcome)
  let prog : EA Unit := do
    let res ← capture (AmqpLeanIn.Client.connect e addr "localhost" opts)
    let outcome : ConnectOutcome ← match res with
      | .ok client =>
          let closedRes ← capture (AmqpLeanIn.Client.close client)
          match closedRes with
          | .ok _ => pure (.connected true)
          | .error _ => pure (.connected false)
      | .error err => pure (.refused err)
    ioA (cell.atomically do set (some outcome))
  match ← runProgramOn e prog with
  | .ok () =>
      let o? ← cell.atomically do pure (← get)
      match o? with
      | some o => pure o
      | none => throw (IO.userError "SETUP: connect episode produced no outcome")
  | .error err => throw err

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

private def tlsConfig (host caFile : String) : Tls.Config :=
  { host := host, caFile := some caFile }

/-! ## Shared SASL frame log helpers -/

private def checkSaslInitEquals (line : String) (expected : ByteArray)
    (what : String) : EA Unit := do
  match parseSaslInitHex line with
  | some (mech, bytes) => do
      require (mech == "PLAIN") s!"{what}: peer mechanism is not PLAIN"
      require (bytes == expected)
        s!"{what}: initial-response differs (peer bytes {bytes.size}, expected {expected.size})"
  | none => failSetup s!"{what}: malformed SASL_INIT report"

private def checkTraceOrder (line : String) (what : String) : EA Unit := do
  require (line == "TRACE sasl-header,sasl-mechanisms,sasl-init,sasl-outcome,amqp-header,amqp-open")
    s!"{what}: trace differs from SASL-then-AMQP order"

private def checkTeardown (line : String) (what : String) : EA Unit := do
  require (line.startsWith "TEARDOWN eof" || line.startsWith "TEARDOWN closed")
    s!"{what}: peer did not observe clean teardown"

/-! ## AUTH1 — load and PLAIN response observed at the peer -/

private def scenarioAUTH1 : IO Unit :=
  withPeer #["auth-plain", trustedLeaf, trustedLeafKey] fun peer => do
    let portLine ← nextPeerIO peer "READY"
    let port ← match parsePort portLine with
      | some p => pure p
      | none => throw (IO.userError "SETUP: expected READY <port>")
    let clock ← newClockIO
    let name := policyName
    let key := qujdKey
    let lookup : String → Option String := fun v =>
      if v == AmqpLeanIn.Auth.nameVariable then some name
      else if v == AmqpLeanIn.Auth.keyVariable then some key
      else none
    let creds ← match AmqpLeanIn.Auth.load lookup with
      | .ok (some c) => pure c
      | .ok none => throw (IO.userError "ASSERT: AUTH1 load returned .ok none")
      | .error _ => throw (IO.userError "ASSERT: AUTH1 load returned an error")
    let opts := { baseOptions clock with sasl := some (AmqpLeanIn.Auth.plainHandler creds) }
    let addr := Runtime.loopback port.toUInt16
    let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
    let prog : EA Unit := do
      let res ← capture (AmqpLeanIn.Client.connect e addr "localhost" opts)
      let client ← match res with
        | .ok c => pure c
        | .error _ => failAssert "AUTH1 connect did not return a client"
      let lConn ← peerLine peer "CONNECTION"
      require (lConn == "CONNECTION accepted") "AUTH1 expected CONNECTION accepted"
      let lHs ← peerLine peer "HANDSHAKE"
      require (lHs == "HANDSHAKE ok") "AUTH1 expected HANDSHAKE ok"
      let lInit ← peerLine peer "SASL_INIT"
      checkSaslInitEquals lInit (derivedPlain name key) "AUTH1"
      let b ← match parseSaslInitHex lInit with
        | some (_, bytes) => pure bytes
        | none => failSetup "AUTH1 malformed SASL_INIT report"
      let nm := utf8List name
      let ky := utf8List key
      let nearAuthz := bytesOfList (nm ++ [0] ++ nm ++ [0] ++ ky)
      let decodedKey ← match base64Decode key with
        | some d => pure d
        | none => failSetup "AUTH1 base64 decode of fixed operand failed"
      let nearDecoded := bytesOfList ([0] ++ nm ++ [0] ++ decodedKey.data.toList)
      let nearSwap := bytesOfList ([0] ++ ky ++ [0] ++ nm)
      let nearName := bytesOfList ([0] ++ nm ++ [0])
      require (b != nearAuthz) "AUTH1 initial-response equals non-empty-authzid near miss"
      require (b != nearDecoded) "AUTH1 initial-response equals base64-decoded-key near miss"
      require (b != nearSwap) "AUTH1 initial-response equals swapped-fields near miss"
      require (b != nearName) "AUTH1 initial-response equals name-only near miss"
      let lTrace ← peerLine peer "TRACE"
      checkTraceOrder lTrace "AUTH1"
      let closeRes ← capture (AmqpLeanIn.Client.close client)
      match closeRes with
      | .ok _ => pure ()
      | .error _ => failAssert "AUTH1 close returned an error"
      let lTd ← peerLine peer "TEARDOWN"
      checkTeardown lTd "AUTH1"
    match ← runProgramOn e prog with
    | .ok () => pure ()
    | .error err => throw err

/-! ## AUTH2 — inline owner-lane ordering over verified TLS -/

private def scenarioAUTH2 : IO Unit :=
  withPeer #["auth-plain", trustedLeaf, trustedLeafKey] fun peer => do
    let portLine ← nextPeerIO peer "READY"
    let port ← match parsePort portLine with
      | some p => pure p
      | none => throw (IO.userError "SETUP: expected READY <port>")
    let name? ← IO.getEnv AmqpLeanIn.Auth.nameVariable
    let key? ← IO.getEnv AmqpLeanIn.Auth.keyVariable
    let name ← match name? with
      | some n => pure n
      | none => throw (IO.userError "SETUP: AUTH2 policy name variable unset")
    let key ← match key? with
      | some k => pure k
      | none => throw (IO.userError "SETUP: AUTH2 policy key variable unset")
    let clock ← newClockIO
    let opts := { baseOptions clock with sasl := some AmqpLeanIn.Auth.handler }
    let addr := Runtime.loopback port.toUInt16
    let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
    let prog : EA Unit := do
      let res ← capture (AmqpLeanIn.Client.connect e addr "localhost" opts)
      let client ← match res with
        | .ok c => pure c
        | .error _ => failAssert "AUTH2 connect did not return a client"
      let lConn ← peerLine peer "CONNECTION"
      require (lConn == "CONNECTION accepted") "AUTH2 expected exactly one CONNECTION accepted first"
      let lHs ← peerLine peer "HANDSHAKE"
      require (lHs == "HANDSHAKE ok") "AUTH2 expected HANDSHAKE ok before SASL"
      let lInit ← peerLine peer "SASL_INIT"
      checkSaslInitEquals lInit (derivedPlain name key) "AUTH2"
      let lTrace ← peerLine peer "TRACE"
      checkTraceOrder lTrace "AUTH2"
      let closeRes ← capture (AmqpLeanIn.Client.close client)
      match closeRes with
      | .ok _ => pure ()
      | .error _ => failAssert "AUTH2 close returned an error"
      let lTd ← peerLine peer "TEARDOWN"
      checkTeardown lTd "AUTH2"
    match ← runProgramOn e prog with
    | .ok () => pure ()
    | .error err => throw err

/-! ## AUTH3 — challenge after PLAIN initial response is refused -/

private def scenarioAUTH3 : IO Unit :=
  withPeer #["auth-challenge", trustedLeaf, trustedLeafKey] fun peer => do
    let portLine ← nextPeerIO peer "READY"
    let port ← match parsePort portLine with
      | some p => pure p
      | none => throw (IO.userError "SETUP: expected READY <port>")
    let clock ← newClockIO
    let opts := { baseOptions clock with sasl := some AmqpLeanIn.Auth.handler }
    let addr := Runtime.loopback port.toUInt16
    let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
    let prog : EA Unit := do
      let res ← capture (AmqpLeanIn.Client.connect e addr "localhost" opts)
      match res with
      | .error (.authentication mech outcome) =>
          require (mech == "PLAIN" && outcome == "challenge")
            "AUTH3 expected .error (.authentication \"PLAIN\" \"challenge\")"
      | .error _ => failAssert "AUTH3 expected authentication challenge error"
      | .ok _ => failAssert "AUTH3 expected an error, got a client"
    match ← runProgramOn e prog with
    | .ok () => pure ()
    | .error err => throw err
    let lConn ← nextPeerIO peer "CONNECTION"
    assertIO (lConn == "CONNECTION accepted") "AUTH3 expected CONNECTION accepted"
    let lHs ← nextPeerIO peer "HANDSHAKE"
    assertIO (lHs == "HANDSHAKE ok") "AUTH3 expected HANDSHAKE ok"
    let lInit ← nextPeerIO peer "SASL_INIT"
    let initOk := match parseInitLength lInit with
      | some (mech, n) => mech == "PLAIN" && n > 0
      | none => false
    assertIO initOk "AUTH3 SASL_INIT length report differs"
    let lChallenge ← nextPeerIO peer "CHALLENGE_SENT"
    assertIO (lChallenge == "CHALLENGE_SENT " ++ toHex challengeText.toUTF8)
      "AUTH3 challenge report differs"
    let lFrames ← nextPeerIO peer "SASL_FRAMES"
    assertIO (lFrames == "SASL_FRAMES init=1 response=0 amqp=no")
      "AUTH3 expected exactly one sasl-init and zero sasl-response"
    let lAfter ← nextPeerIO peer "AMQP_AFTER"
    assertIO (lAfter == "AMQP_AFTER octets=0 amqp_header=0 amqp_open=0")
      "AUTH3 observed AMQP bytes after the challenge"
    let lTd ← nextPeerIO peer "TEARDOWN"
    assertIO (lTd.startsWith "TEARDOWN eof" || lTd.startsWith "TEARDOWN closed")
      "AUTH3 peer did not observe clean teardown"

/-! ## AUTH4 — four non-ok sasl-code outcomes, no reconnect -/

private def scenarioAUTH4 : IO Unit :=
  withPeer #["auth-reject-matrix", trustedLeaf, trustedLeafKey] fun peer => do
    let portLine ← nextPeerIO peer "READY"
    let port ← match parsePort portLine with
      | some p => pure p
      | none => throw (IO.userError "SETUP: expected READY <port>")
    let clock ← newClockIO
    let opts := { baseOptions clock with sasl := some AmqpLeanIn.Auth.handler }
    let addr := Runtime.loopback port.toUInt16
    let rows : List (Nat × String) :=
      [(1, "auth"), (2, "sys"), (3, "sys-perm"), (4, "sys-temp")]
    let mut failures : List String := []
    for (row, expectedName) in rows do
      let connRes ← runConnectCloseInFresh addr opts
      peer.sendLine s!"CONNECT_RETURNED {row}"
      let acceptedLine ← nextPeerIO peer "ACCEPTED"
      let connLine ← nextPeerIO peer "CONNECTION"
      let hsLine ← nextPeerIO peer "HANDSHAKE"
      let initLine ← nextPeerIO peer "SASL_INIT"
      let outcomeLine ← nextPeerIO peer "OUTCOME_SENT"
      let afterLine ← nextPeerIO peer "AMQP_AFTER"
      let tdLine ← nextPeerIO peer "TEARDOWN"
      let barrierLine ← nextPeerIO peer "BARRIER"
      let secondLine ← nextPeerIO peer "SECOND_ACCEPT"
      let reportLine ← nextPeerIO peer "REPORT"
      let (peerName, peerCode) ← match afterWord "OUTCOME_SENT" outcomeLine with
        | some [n, cS] =>
            match cS.toNat? with
            | some c => pure (n, c)
            | none => throw (IO.userError "SETUP: AUTH4 malformed OUTCOME_SENT code")
        | _ => throw (IO.userError "SETUP: AUTH4 malformed OUTCOME_SENT report")
      if peerName != expectedName || peerCode != row then
        throw (IO.userError "SETUP: AUTH4 OUTCOME_SENT order differs")
      let initOk := match parseInitLength initLine with
        | some (mech, n) => mech == "PLAIN" && n > 0
        | none => false
      if !initOk then
        failures := failures ++ [s!"AUTH4 row {row}: SASL_INIT length report differs"]
      if acceptedLine != s!"ACCEPTED {row}" then
        failures := failures ++ [s!"AUTH4 row {row}: first-accept control missing"]
      if connLine != "CONNECTION accepted" then
        failures := failures ++ [s!"AUTH4 row {row}: CONNECTION observation differs"]
      if hsLine != "HANDSHAKE ok" then
        failures := failures ++ [s!"AUTH4 row {row}: HANDSHAKE observation differs"]
      if afterLine != "AMQP_AFTER octets=0 amqp_header=0 amqp_open=0" then
        failures := failures ++ [s!"AUTH4 row {row}: AMQP_AFTER observation differs"]
      if !(tdLine.startsWith "TEARDOWN eof" || tdLine.startsWith "TEARDOWN closed") then
        failures := failures ++ [s!"AUTH4 row {row}: teardown not clean"]
      if barrierLine != "BARRIER ok" then
        failures := failures ++ [s!"AUTH4 row {row}: barrier report differs"]
      if secondLine != "SECOND_ACCEPT none" then
        failures := failures ++ [s!"AUTH4 row {row}: second connection observed"]
      match connRes with
      | .refused (.authentication mech outcome) =>
          if mech != "PLAIN" then
            failures := failures ++ [s!"AUTH4 row {row}: mechanism differs"]
          if outcome != peerName then
            failures := failures ++ [s!"AUTH4 row {row}: authentication outcome differs from peer-reported name"]
      | .refused _ =>
          failures := failures ++ [s!"AUTH4 row {row}: error is not a typed authentication failure"]
      | .connected _ =>
          failures := failures ++ [s!"AUTH4 row {row}: unexpected client returned"]
      let reportKvs := kvsAfter "REPORT" reportLine
      let reportOk :=
        kv? reportKvs "index" == some (toString row) &&
        kv? reportKvs "accepted" == some "1" &&
        kv? reportKvs "second" == some "none" &&
        kv? reportKvs "init" == some "1" &&
        kv? reportKvs "response" == some "0" &&
        kv? reportKvs "outcome" == some peerName
      if !reportOk then
        failures := failures ++ [s!"AUTH4 row {row}: REPORT fields differ"]
    if !failures.isEmpty then
      throw (IO.userError ("ASSERT: " ++ String.intercalate " | " failures))

/-! ## AUTH5 — nine-row environment matrix with control route detector -/

private def runControlEpisode (addr : Std.Net.SocketAddress) : IO Unit := do
  let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
  let clock ← newClockIO
  let res ← runPinnedEpisodeOn e addr fun pc => do
    match ← AmqpLeanIn.Channel.client pc
        (tlsConfig "localhost" trustedCa) { clock := clock } with
    | .error _ =>
        let _ ← Runtime.PinnedConn.close pc
        pure (.error (IO.userError "SETUP: control TLS channel refused"))
    | .ok ch =>
        match ← AmqpLeanIn.Channel.write ch amqpHeaderBytes with
        | .error _ =>
            AmqpLeanIn.Channel.close ch
            pure (.error (IO.userError "SETUP: control channel write refused"))
        | .ok () =>
            AmqpLeanIn.Channel.close ch
            pure (.ok ())
  match res with
  | .ok () => pure ()
  | .error err => throw err

private def scenarioAUTH5 : IO Unit :=
  withPeer #["auth-route", trustedLeaf, trustedLeafKey] fun peer => do
    let row? ← IO.getEnv "A2_AUTH_ROW"
    let row ← match row? with
      | some r => pure r
      | none => throw (IO.userError "SETUP: A2_AUTH_ROW unset")
    let validRows := ["R1", "R2", "R3", "R4", "R5", "R6", "R7", "R8", "R9"]
    if !validRows.contains row then
      throw (IO.userError "SETUP: unknown A2_AUTH_ROW value")
    let portLine ← nextPeerIO peer "READY"
    let port ← match parsePort portLine with
      | some p => pure p
      | none => throw (IO.userError "SETUP: expected READY <port>")
    let clock ← newClockIO
    let addr := Runtime.loopback port.toUInt16
    runControlEpisode addr
    let controlHeader ← nextPeerIO peer "CONTROL"
    assertIO (controlHeader == "CONTROL header=" ++ toHex amqpHeaderBytes ++ " ok")
      "AUTH5 control connection header observation differs"
    let controlClosed ← nextPeerIO peer "CONTROL"
    let controlClosedOk := match afterWord "CONTROL" controlClosed with
      | some ["closed", tok] =>
          match parseKV tok with
          | some ("extra", _) => true
          | _ => false
      | _ => false
    if !controlClosedOk then
      throw (IO.userError "SETUP: AUTH5 malformed CONTROL closed report")
    let opts := { baseOptions clock with sasl := some AmqpLeanIn.Auth.handler }
    let outcome ← runConnectCloseInFresh addr opts
    let subjConn ← nextPeerIO peer "SUBJECT_CONNECTION"
    let subjHs ← nextPeerIO peer "SUBJECT_HANDSHAKE"
    let (prior, matrixLine) ← readUntilPrefix peer "MATRIX " "MATRIX" 8
    let tdLine ← nextPeerIO peer "TEARDOWN"
    assertIO (subjConn == "SUBJECT_CONNECTION accepted")
      "AUTH5 subject connection was not accepted"
    assertIO (subjHs == "SUBJECT_HANDSHAKE ok")
      "AUTH5 subject TLS handshake did not complete"
    let matrixKvs := kvsAfter "MATRIX" matrixLine
    let matrixOk := kv? matrixKvs "control" == some "ok"
    let route := (kv? matrixKvs "route").getD ""
    let bytesS := (kv? matrixKvs "bytes").getD ""
    let initS := (kv? matrixKvs "init").getD ""
    let openS := (kv? matrixKvs "amqp_open").getD ""
    let tdOk := tdLine.startsWith "TEARDOWN "
    if !matrixOk then
      throw (IO.userError "ASSERT: AUTH5 MATRIX control detector was not affirmed")
    if !tdOk then
      throw (IO.userError "SETUP: AUTH5 malformed TEARDOWN report")
    if row == "R1" then do
      assertIO (prior == [])
        "AUTH5 R1 observed unexpected extra subject report lines"
      match outcome with
      | .connected true => pure ()
      | .connected false => throw (IO.userError "ASSERT: AUTH5 R1 close returned an error")
      | .refused _ => throw (IO.userError "ASSERT: AUTH5 R1 expected a returned client")
      assertIO (route == "amqp" && bytesS == "8" && initS == "-" && openS == "1")
        "AUTH5 R1 no-auth AMQP route observation differs"
    else if row == "R9" then do
      match prior with
      | [initLine] => do
          let name? ← IO.getEnv AmqpLeanIn.Auth.nameVariable
          let key? ← IO.getEnv AmqpLeanIn.Auth.keyVariable
          let name ← match name? with
            | some n => pure n
            | none => throw (IO.userError "SETUP: AUTH5 R9 name variable unset")
          let key ← match key? with
            | some k => pure k
            | none => throw (IO.userError "SETUP: AUTH5 R9 key variable unset")
          if name.isEmpty || key.isEmpty then
            throw (IO.userError "SETUP: AUTH5 R9 variables are empty")
          let (initMechanism, initHex, initBytes) ←
            match afterWord "SASL_INIT" initLine with
            | some [mech, hex] =>
                match hexDecode hex with
                | some bytes => pure (mech, hex, bytes)
                | none => throw (IO.userError "SETUP: AUTH5 R9 malformed SASL_INIT hex")
            | _ => throw (IO.userError "SETUP: AUTH5 R9 malformed SASL_INIT report")
          assertIO (initMechanism == "PLAIN") "AUTH5 R9 mechanism differs"
          let expected := derivedPlain name key
          assertIO (initBytes == expected)
            "AUTH5 R9 initial-response differs from environment-derived bytes"
          let nm := utf8List name
          let ky := utf8List key
          let decodedKey ← match base64Decode key with
            | some d => pure d
            | none => throw (IO.userError "SETUP: AUTH5 R9 base64 decode failed")
          let nearDecoded := bytesOfList ([0] ++ nm ++ [0] ++ decodedKey.data.toList)
          let nearSwap := bytesOfList ([0] ++ ky ++ [0] ++ nm)
          assertIO (initBytes != nearDecoded && initBytes != nearSwap)
            "AUTH5 R9 initial-response equals a near-miss sequence"
          assertIO (route == "sasl" && bytesS == "8" && openS == "1" && initS == initHex)
            "AUTH5 R9 SASL route observation differs"
          match outcome with
          | .connected true => pure ()
          | .connected false => throw (IO.userError "ASSERT: AUTH5 R9 close returned an error")
          | .refused _ => throw (IO.userError "ASSERT: AUTH5 R9 expected a returned client")
      | _ => throw (IO.userError "ASSERT: AUTH5 R9 subject report line sequence differs")
    else do
      assertIO (prior == [])
        "AUTH5 config row observed unexpected extra subject report lines"
      match outcome with
      | .refused .config => pure ()
      | .refused _ => throw (IO.userError s!"ASSERT: AUTH5 {row} expected .error .config")
      | .connected _ => throw (IO.userError s!"ASSERT: AUTH5 {row} returned a client")
      assertIO (route == "none" && bytesS == "0" && initS == "-" && openS == "0")
        "AUTH5 config row observed application bytes or a route"

/-! ## AUTH6 — trusted PLAIN peer and zero-application-byte untrusted peer -/

private def scenarioAUTH6 : IO Unit :=
  withPeer #["auth-tls-gate", trustedLeaf, trustedLeafKey,
      untrustedLeaf, untrustedLeafKey] fun peer => do
    let readyLine ← nextPeerIO peer "READY"
    let (trustedPort, untrustedPort) ← match parseTwoPorts readyLine with
      | some pair => pure pair
      | none => throw (IO.userError "SETUP: expected READY <trusted-port> <untrusted-port>")
    let name? ← IO.getEnv AmqpLeanIn.Auth.nameVariable
    let key? ← IO.getEnv AmqpLeanIn.Auth.keyVariable
    let name ← match name? with
      | some n => pure n
      | none => throw (IO.userError "SETUP: AUTH6 name variable unset")
    let key ← match key? with
      | some k => pure k
      | none => throw (IO.userError "SETUP: AUTH6 key variable unset")
    let clock ← newClockIO
    let opts := { baseOptions clock with sasl := some AmqpLeanIn.Auth.handler }
    -- Trusted leg: read its lines before closing the returned client.
    let eTrusted ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
    let trustedAddr := Runtime.loopback trustedPort.toUInt16
    let trustedProg : EA Unit := do
      let res ← capture (AmqpLeanIn.Client.connect eTrusted trustedAddr "localhost" opts)
      let client ← match res with
        | .ok c => pure c
        | .error _ => failAssert "AUTH6 trusted connect did not return a client"
      let lConn ← peerLine peer "TRUSTED_CONNECTION"
      require (lConn == "TRUSTED_CONNECTION accepted")
        "AUTH6 trusted connection was not accepted"
      let lHs ← peerLine peer "TRUSTED_HANDSHAKE"
      require (lHs == "TRUSTED_HANDSHAKE ok") "AUTH6 trusted handshake did not complete"
      let lInit ← peerLine peer "SASL_INIT"
      checkSaslInitEquals lInit (derivedPlain name key) "AUTH6 trusted"
      let lBytes ← peerLine peer "TRUSTED_APP_BYTES"
      let bytesOk := match afterWord "TRUSTED_APP_BYTES" lBytes with
        | some [nS] => match nS.toNat? with | some n => n > 0 | none => false
        | _ => false
      require bytesOk "AUTH6 trusted application-byte count was not positive"
      let closeRes ← capture (AmqpLeanIn.Client.close client)
      match closeRes with
      | .ok _ => pure ()
      | .error _ => failAssert "AUTH6 trusted close returned an error"
    match ← runProgramOn eTrusted trustedProg with
    | .ok () => pure ()
    | .error err => throw err
    -- Untrusted leg: the TLS refusal is the outcome.
    let eUntrusted ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
    let untrustedAddr := Runtime.loopback untrustedPort.toUInt16
    let untrustedProg : EA Unit := do
      let res ← capture (AmqpLeanIn.Client.connect eUntrusted untrustedAddr "localhost" opts)
      match res with
      | .ok _ => failAssert "AUTH6 untrusted connect returned a client"
      | .error (.transport (.tls .untrustedCa)) => pure ()
      | .error _ => failAssert "AUTH6 untrusted error is not transport TLS untrustedCa"
    match ← runProgramOn eUntrusted untrustedProg with
    | .ok () => pure ()
    | .error err => throw err
    let lConn ← nextPeerIO peer "UNVERIFIED_CONNECTION"
    assertIO (lConn == "UNVERIFIED_CONNECTION accepted")
      "AUTH6 untrusted connection was not accepted"
    let lHs ← nextPeerIO peer "UNVERIFIED_HANDSHAKE"
    assertIO (lHs == "UNVERIFIED_HANDSHAKE ok" || lHs == "UNVERIFIED_HANDSHAKE fail")
      "AUTH6 untrusted handshake report differs"
    let lBytes ← nextPeerIO peer "UNVERIFIED_APP_BYTES"
    assertIO (lBytes == "UNVERIFIED_APP_BYTES 0")
      "AUTH6 untrusted peer observed TLS application bytes"
    let lTd ← nextPeerIO peer "TEARDOWN"
    assertIO (lTd.startsWith "TEARDOWN ")
      "AUTH6 malformed TEARDOWN report"

/-! ## AUTH7 — redaction with affirmative controls -/

private def scenarioAUTH7 : IO Unit :=
  withPeer #["auth-redact", trustedLeaf, trustedLeafKey] fun peer => do
    let portLine ← nextPeerIO peer "READY"
    let port ← match parsePort portLine with
      | some p => pure p
      | none => throw (IO.userError "SETUP: expected READY <port>")
    let name? ← IO.getEnv AmqpLeanIn.Auth.nameVariable
    let key? ← IO.getEnv AmqpLeanIn.Auth.keyVariable
    let name ← match name? with
      | some n => pure n
      | none => throw (IO.userError "SETUP: AUTH7 name variable unset")
    let sentinel ← match key? with
      | some k => pure k
      | none => throw (IO.userError "SETUP: AUTH7 key variable unset")
    if name != policyName || sentinel != sentinelKey then
      throw (IO.userError "SETUP: AUTH7 environment is not the fixed synthetic pair")
    -- (a)-(e) in-process detector controls and public renderings.
    assertIO (hitSentinel ("prefix " ++ sentinel ++ " suffix") sentinel)
      "AUTH7 raw-string detector control failed"
    assertIO (hitSentinel (toString (repr ([sentinel], (some sentinel)))) sentinel)
      "AUTH7 independently derived Repr detector control failed"
    let lookup : String → Option String := fun v =>
      if v == AmqpLeanIn.Auth.nameVariable then some sentinel
      else if v == AmqpLeanIn.Auth.keyVariable then some sentinel
      else none
    let creds ← match AmqpLeanIn.Auth.load lookup with
      | .ok (some c) => pure c
      | .ok none => throw (IO.userError "ASSERT: AUTH7 load returned .ok none")
      | .error _ => throw (IO.userError "ASSERT: AUTH7 load returned an error")
    assertIO (!(hitSentinel (toString (repr creds)) sentinel))
      "AUTH7 Credentials representation contains the sentinel"
    assertIO (!(hitSentinel (toString (repr (some creds))) sentinel))
      "AUTH7 Option Credentials representation contains the sentinel"
    assertIO (!(hitSentinel (toString (repr (some (AmqpLeanIn.Auth.load lookup)))) sentinel))
      "AUTH7 load result representation contains the sentinel"
    let configResult : Except AmqpLeanIn.Client.Error (Option AmqpLeanIn.Auth.Credentials) :=
      AmqpLeanIn.Auth.load (fun _ => some "")
    assertIO (!(hitSentinel (toString (repr configResult)) sentinel))
      "AUTH7 .config error representation contains the sentinel"
    let clock ← newClockIO
    let opts := { baseOptions clock with sasl := some AmqpLeanIn.Auth.handler }
    let addr := Runtime.loopback port.toUInt16
    -- Connection 1: success.
    let e1 ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
    let prog1 : EA Unit := do
      let res ← capture (AmqpLeanIn.Client.connect e1 addr "localhost" opts)
      let client ← match res with
        | .ok c => pure c
        | .error _ => failAssert "AUTH7 connection 1 did not return a client"
      let lConn ← peerLine peer "CONNECTION 1"
      require (lConn == "CONNECTION 1 accepted") "AUTH7 connection 1 not accepted"
      let lHs ← peerLine peer "HANDSHAKE 1"
      require (lHs == "HANDSHAKE 1 ok") "AUTH7 connection 1 handshake differs"
      let lInit ← peerLine peer "SASL_INIT 1"
      let initOk := match afterWord "SASL_INIT" lInit with
        | some ["1", mech, redacted] => mech == "PLAIN" && redacted == "redacted"
        | _ => false
      require initOk "AUTH7 connection 1 SASL_INIT report is not redacted"
      let lOutcome ← peerLine peer "OUTCOME 1"
      require (lOutcome == "OUTCOME 1 ok") "AUTH7 connection 1 outcome report differs"
      let closeRes ← capture (AmqpLeanIn.Client.close client)
      match closeRes with
      | .ok _ => pure ()
      | .error _ => failAssert "AUTH7 connection 1 close returned an error"
      let lTd ← peerLine peer "TEARDOWN 1"
      require (lTd.startsWith "TEARDOWN 1 eof" || lTd.startsWith "TEARDOWN 1 closed")
        "AUTH7 connection 1 teardown differs"
    match ← runProgramOn e1 prog1 with
    | .ok () => pure ()
    | .error err => throw err
    -- Connection 2: rejected credential.
    let e2 ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
    let prog2 : EA Unit := do
      let res ← capture (AmqpLeanIn.Client.connect e2 addr "localhost" opts)
      match res with
      | .ok _ => failAssert "AUTH7 connection 2 returned a client"
      | .error (.authentication mech outcome) => do
          require (mech == "PLAIN" && outcome == "auth")
            "AUTH7 connection 2 error is not authentication PLAIN auth"
          match res with
          | .error err =>
              require (!(hitSentinel (toString (repr err)) sentinel))
                "AUTH7 authentication error representation contains the sentinel"
          | .ok _ => pure ()
      | .error _ => failAssert "AUTH7 connection 2 error is not authentication PLAIN auth"
    match ← runProgramOn e2 prog2 with
    | .ok () => pure ()
    | .error err => throw err
    let lConn ← nextPeerIO peer "CONNECTION 2"
    assertIO (lConn == "CONNECTION 2 accepted") "AUTH7 connection 2 not accepted"
    let lHs ← nextPeerIO peer "HANDSHAKE 2"
    assertIO (lHs == "HANDSHAKE 2 ok") "AUTH7 connection 2 handshake differs"
    let lInit ← nextPeerIO peer "SASL_INIT 2"
    let initOk := match afterWord "SASL_INIT" lInit with
      | some ["2", mech, redacted] => mech == "PLAIN" && redacted == "redacted"
      | _ => false
    assertIO initOk "AUTH7 connection 2 SASL_INIT report is not redacted"
    let lOutcome ← nextPeerIO peer "OUTCOME 2"
    assertIO (lOutcome == "OUTCOME 2 auth") "AUTH7 connection 2 outcome report differs"
    let lTd ← nextPeerIO peer "TEARDOWN 2"
    assertIO (lTd.startsWith "TEARDOWN 2 eof" || lTd.startsWith "TEARDOWN 2 closed")
      "AUTH7 connection 2 teardown differs"

/-! ## AUTH8 — pure load and plainResponse with near-miss controls -/

private def scenarioAUTH8 : IO Unit := do
  let mut failures : List String := []
  if AmqpLeanIn.Auth.nameVariable != "AMQP_LEANIN_POLICY_NAME" then
    failures := failures ++ ["AUTH8 nameVariable differs"]
  if AmqpLeanIn.Auth.keyVariable != "AMQP_LEANIN_POLICY_KEY" then
    failures := failures ++ ["AUTH8 keyVariable differs"]
  let name := policyName
  let key := qujdKey
  let rows : List (String × Option String × Option String) :=
    [ ("R1", none, none)
    , ("R2", none, some "")
    , ("R3", none, some key)
    , ("R4", some "", none)
    , ("R5", some "", some "")
    , ("R6", some "", some key)
    , ("R7", some name, none)
    , ("R8", some name, some "")
    , ("R9", some name, some key) ]
  let mkLookup (n? k? : Option String) : String → Option String := fun v =>
    if v == AmqpLeanIn.Auth.nameVariable then n?
    else if v == AmqpLeanIn.Auth.keyVariable then k?
    else none
  for (row, n?, k?) in rows do
    let lookup := mkLookup n? k?
    if row == "R1" then
      match AmqpLeanIn.Auth.load lookup with
      | .ok none => pure ()
      | .ok (some _) => failures := failures ++ ["AUTH8 R1 expected .ok none"]
      | .error _ => failures := failures ++ ["AUTH8 R1 expected .ok none"]
    else if row == "R9" then
      match AmqpLeanIn.Auth.load lookup with
      | .ok (some creds) => do
          let b := AmqpLeanIn.Auth.plainResponse creds
          let expected := derivedPlain name key
          if b != expected then
            failures := failures ++
              [s!"AUTH8 R9 plainResponse differs (got {b.size} bytes, expected {expected.size})"]
          let nm := utf8List name
          let ky := utf8List key
          let decodedKey ← match base64Decode key with
            | some d => pure d
            | none => throw (IO.userError "SETUP: AUTH8 base64 decode of fixed operand failed")
          let nearAuthz := bytesOfList (nm ++ [0] ++ nm ++ [0] ++ ky)
          let nearDecoded := bytesOfList ([0] ++ nm ++ [0] ++ decodedKey.data.toList)
          let nearSwap := bytesOfList ([0] ++ ky ++ [0] ++ nm)
          let nearName := bytesOfList ([0] ++ nm ++ [0])
          if b == nearAuthz then
            failures := failures ++ ["AUTH8 R9 equals non-empty-authzid near miss"]
          if b == nearDecoded then
            failures := failures ++ ["AUTH8 R9 equals base64-decoded-key near miss"]
          if b == nearSwap then
            failures := failures ++ ["AUTH8 R9 equals swapped-fields near miss"]
          if b == nearName then
            failures := failures ++ ["AUTH8 R9 equals name-only near miss"]
          let candidates := [nearAuthz, nearDecoded, nearSwap, nearName]
          if !pairwiseDistinct candidates then
            failures := failures ++ ["AUTH8 near-miss candidates are not pairwise distinct"]
      | .ok none => failures := failures ++ ["AUTH8 R9 expected .ok (some _)"]
      | .error _ => failures := failures ++ ["AUTH8 R9 expected .ok (some _)"]
    else
      match AmqpLeanIn.Auth.load lookup with
      | .error .config => pure ()
      | .error _ => failures := failures ++ [s!"AUTH8 {row} expected .error .config"]
      | .ok _ => failures := failures ++ [s!"AUTH8 {row} expected .error .config"]
  if !failures.isEmpty then
    throw (IO.userError ("ASSERT: " ++ String.intercalate " | " failures))

/-! ## AUTH9 — Service Bus profile handler runs PLAIN over its offered mechanisms -/

private def scenarioAUTH9 : IO Unit :=
  withPeer #["auth-sb-plain", trustedLeaf, trustedLeafKey] fun peer => do
    let portLine ← nextPeerIO peer "READY"
    let port ← match parsePort portLine with
      | some p => pure p
      | none => throw (IO.userError "SETUP: expected READY <port>")
    let name? ← IO.getEnv AmqpLeanIn.Auth.nameVariable
    let key? ← IO.getEnv AmqpLeanIn.Auth.keyVariable
    let name ← match name? with
      | some n => pure n
      | none => throw (IO.userError "SETUP: AUTH9 policy name variable unset")
    let key ← match key? with
      | some k => pure k
      | none => throw (IO.userError "SETUP: AUTH9 policy key variable unset")
    let clock ← newClockIO
    let opts := { baseOptions clock with
      sasl := some (AmqpLeanIn.Auth.handlerWith
        SpecAMQP.Client.Profile.ServiceBus.serviceBus) }
    let addr := Runtime.loopback port.toUInt16
    let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
    let prog : EA Unit := do
      let res ← capture (AmqpLeanIn.Client.connect e addr "localhost" opts)
      let client ← match res with
        | .ok c => pure c
        | .error _ => failAssert "AUTH9 connect did not return a client"
      let lConn ← peerLine peer "CONNECTION"
      require (lConn == "CONNECTION accepted") "AUTH9 expected CONNECTION accepted"
      let lHs ← peerLine peer "HANDSHAKE"
      require (lHs == "HANDSHAKE ok") "AUTH9 expected HANDSHAKE ok before SASL"
      let lMechs ← peerLine peer "MECHANISMS"
      require (lMechs == "MECHANISMS MSSBCBS,PLAIN,ANONYMOUS,EXTERNAL")
        "AUTH9 peer mechanism offer differs from the Service Bus offer"
      let lInit ← peerLine peer "SASL_INIT"
      checkSaslInitEquals lInit (derivedPlain name key) "AUTH9"
      let b ← match parseSaslInitHex lInit with
        | some (_, bytes) => pure bytes
        | none => failSetup "AUTH9 malformed SASL_INIT report"
      let nm := utf8List name
      let ky := utf8List key
      let nearAuthz := bytesOfList (nm ++ [0] ++ nm ++ [0] ++ ky)
      let decodedKey ← match base64Decode key with
        | some d => pure d
        | none => failSetup "AUTH9 base64 decode of fixed operand failed"
      let nearDecoded := bytesOfList ([0] ++ nm ++ [0] ++ decodedKey.data.toList)
      let nearSwap := bytesOfList ([0] ++ ky ++ [0] ++ nm)
      let nearName := bytesOfList ([0] ++ nm ++ [0])
      require (b != nearAuthz) "AUTH9 initial-response equals non-empty-authzid near miss"
      require (b != nearDecoded) "AUTH9 initial-response equals base64-decoded-key near miss"
      require (b != nearSwap) "AUTH9 initial-response equals swapped-fields near miss"
      require (b != nearName) "AUTH9 initial-response equals name-only near miss"
      let lTrace ← peerLine peer "TRACE"
      checkTraceOrder lTrace "AUTH9"
      let closeRes ← capture (AmqpLeanIn.Client.close client)
      match closeRes with
      | .ok _ => pure ()
      | .error _ => failAssert "AUTH9 close returned an error"
      let lTd ← peerLine peer "TEARDOWN"
      checkTeardown lTd "AUTH9"
    match ← runProgramOn e prog with
    | .ok () => pure ()
    | .error err => throw err

end AuthContract

open AuthContract

public def main (args : List String) : IO UInt32 := do
  let runOne (id : String) : IO Unit :=
    match id with
    | "AUTH1" => scenarioAUTH1
    | "AUTH2" => scenarioAUTH2
    | "AUTH3" => scenarioAUTH3
    | "AUTH4" => scenarioAUTH4
    | "AUTH5" => scenarioAUTH5
    | "AUTH6" => scenarioAUTH6
    | "AUTH7" => scenarioAUTH7
    | "AUTH8" => scenarioAUTH8
    | "AUTH9" => scenarioAUTH9
    | _ => throw (IO.userError s!"SETUP: unknown scenario '{id}'")
  let id := match args with
    | [id] => id
    | _ => ""
  let status ←
    try
      if id.isEmpty then
        throw (IO.userError "SETUP: usage: amqp-leanin-auth-contract AUTH1..AUTH9")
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
