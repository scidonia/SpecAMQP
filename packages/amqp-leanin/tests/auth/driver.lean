import AmqpLeanIn.Client
import LeanIn.Runtime.Net

/-!
# Authentication contract caller for the base behaviour

`A2_CASE` selects one scenario: `AUTH1` (the PLAIN initial response's bytes),
`AUTH3` (the verified-TLS gate at the public client, with one trusted and one
unverified loopback peer), or `AUTH7` (the SASL exchange's place before the AMQP
header and Open). The driver starts the independent loopback peer from
`peer.py`, waits for its `READY` line, drives the public `AmqpLeanIn.Client`
boundary, and asserts the scenario's `Then`. Exit status 0 is the scenario
holding, 1 is its own `Then` failing, and 2 is a setup failure that never
reached the assertion.

`AUTH3` starts one peer process with two listeners: the first presents the
trusted certificate and parses the caller's SASL fields, the second presents an
untrusted chain and counts the TLS application bytes it receives. Both legs run
before the caller reports, so a trusted-half failure still says whether the
unverified half refused before an application byte.

This caller uses only the public surface present before the A2 slice: it names
no authentication or configuration error constructor and no SASL request
beyond the client's own `connect`. That is what lets the same bytes run against
the exact base revision, where the peer sees the AMQP-first path and reports no
SASL initial response; the caller then reaches its `Then` and fails there.

The peer owns no assertion. It reports the mechanism and initial response it
parsed from the caller's `sasl-init`, and the ordered events it observed; the
caller binds those reports to the environment-supplied identity and to the
exchange's required order.
-/

open LeanIn

namespace A2Driver

private abbrev Exe := Runtime.Executor 256

private def sayA (line : String) : Task.Async Unit :=
  Task.Async.ofIO (IO.println line)

private def capture {ε α : Type} (a : Task.EAsync ε α) : Task.Async (Except ε α) := a

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

private def hexOf (bytes : SpecAMQP.Harness.Octets) : String :=
  bytes.toList.foldl
    (fun (s : String) (b : UInt8) =>
      s.push (hexDigit (b.toNat / 16)) |>.push (hexDigit (b.toNat % 16)))
    ""

private def hexNibble? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- Decode the lowercase hex the peer reported, so the caller compares the
parsed byte sequence rather than the text of a token. -/
private def octetsOfHex (text : String) : Option SpecAMQP.Harness.Octets :=
  let rec go (chars : List Char) (acc : List UInt8) : Option (List UInt8) :=
    match chars with
    | [] => some acc.reverse
    | high :: low :: rest =>
        match hexNibble? high, hexNibble? low with
        | some h, some l => go rest (UInt8.ofNat (h * 16 + l) :: acc)
        | _, _ => none
    | [_] => none
  go text.toList [] |>.map (fun bytes => bytes.toArray)

/-- The fixed PEM set the Channel and Client contracts already use, read-only. -/
private def caFile : System.FilePath := "../channel/fixtures/trusted-ca.pem"
private def peerCert : String := "../channel/fixtures/trusted-leaf.pem"
private def peerKey : String := "../channel/fixtures/trusted-leaf-key.pem"
/-- The unverified peer's leaf and key are signed by a CA outside the caller's
configured trust root. -/
private def unverifiedCert : String := "../channel/fixtures/untrusted-leaf.pem"
private def unverifiedKey : String := "../channel/fixtures/untrusted-leaf-key.pem"

private def closeClientQuietly (client : AmqpLeanIn.Client.Client) : Task.Async Unit := do
  let _ ← capture (AmqpLeanIn.Client.close client)
  pure ()

/-- The PLAIN initial response the scenario's given environment requires: an
empty authorization identity, NUL, the policy name as UTF-8, NUL, and the key
text exactly as supplied. The environment is the given state; the caller reads
the same variables the implementation does and derives the expected bytes from
their rule rather than retyping the synthetic values. -/
private def expectedInitialResponse : IO (Option SpecAMQP.Harness.Octets) := do
  let name? ← IO.getEnv "AMQP_LEANIN_POLICY_NAME"
  let key? ← IO.getEnv "AMQP_LEANIN_POLICY_KEY"
  match name?, key? with
  | some name, some key =>
      let expected : SpecAMQP.Harness.Octets :=
        #[0] ++ name.toUTF8.data ++ #[0] ++ key.toUTF8.data
      pure (some expected)
  | _, _ => pure none

/-- Read peer lines until one starts with `prefix`, keeping what was seen. -/
private partial def awaitLine (out : IO.FS.Handle) (tag : String) (fuel : Nat)
    (seen : Array String) : IO (Option String × Array String) := do
  if fuel == 0 then
    return (none, seen)
  let line := (← out.getLine).trimAscii.toString
  if line.isEmpty then
    return (none, seen.push "<eof>")
  if line.startsWith tag then
    return (some line, seen.push line)
  awaitLine out tag (fuel - 1) (seen.push line)

private def lineFields (line : String) : List String := line.splitOn " "

private def parseReady (line : String) : Option UInt16 :=
  match line.trimAscii.toString.splitOn " " with
  | "READY" :: port :: _ => port.toNat?.map UInt16.ofNat
  | _ => none

private def showSeen (seen : Array String) : String :=
  String.intercalate ";" seen.toList

/-- Read a peer line without blocking the carrier: the blocking read runs on a
stock thread and its completion resumes the computation through the leaf seam,
so the client's owner, reader, and writer keep running while the caller waits. -/
private def awaitPeerLine (hooks : Runtime.Hooks) (out : IO.FS.Handle)
    (tag : String) (fuel : Nat) (seen : Array String) :
    Task.Async (Option String × Array String) := do
  let t ← IO.asTask (awaitLine out tag fuel seen) _root_.Task.Priority.dedicated
  Runtime.awaitTask hooks t

/-- The first `SASL_INIT` report among the lines the peer wrote before its
`TRACE`, if any. -/
private def findInit (seen : Array String) : Option String :=
  seen.toList.findSome? (fun line =>
    if line.startsWith "SASL_INIT " then some line else none)

/-- The events a `TRACE` line names, in the order the peer observed them. -/
private def traceEvents (line : String) : List String :=
  ((line.drop "TRACE ".length).toString).splitOn ","

private def indexOfEvent (event : String) : List String → Option Nat
  | [] => none
  | head :: rest =>
      if head == event then some 0 else (indexOfEvent event rest).map (· + 1)

private def allPresent (events required : List String) : Bool :=
  required.all (fun event => (indexOfEvent event events).isSome)

/-- AUTH7's relation: the SASL header, mechanisms, init, and outcome all
appear, in that order, before both the AMQP protocol header and the AMQP Open.
Reports the first broken clause, or `none` when the trace holds. -/
private def saslBeforeAmqp (events : List String) : Option String :=
  let sasl := ["sasl-header", "sasl-mechanisms", "sasl-init", "sasl-outcome"]
  if !allPresent events sasl then
    some "sasl-exchange-missing"
  else if !allPresent events ["amqp-header", "amqp-open"] then
    some "amqp-exchange-missing"
  else
    match sasl.mapM (indexOfEvent · events) with
    | none => some "sasl-exchange-missing"
    | some indices =>
        let ordered := indices.zip indices.tail |>.all (fun (a, b) => a < b)
        if !ordered then
          some "sasl-exchange-out-of-order"
        else
          let lastSasl := indices.foldl (fun worst index => max worst index) 0
          let firstAmqp :=
            ["amqp-header", "amqp-open"].filterMap (indexOfEvent · events)
              |>.foldl (fun best index => min best index) (events.length)
          if lastSasl < firstAmqp then none else some "amqp-before-sasl"

private def authProgram (caseId : String) (hooks : Runtime.Hooks) (peer : IO.FS.Handle)
    (_peerIn : IO.FS.Handle) (port : UInt16) (_hc : Runtime.HarnessClock) :
    Task.Async UInt32 := do
  let expected? ← if caseId == "AUTH1" then expectedInitialResponse else pure none
  match ← capture (AmqpLeanIn.Client.connect "127.0.0.1" port
      ({ caFile := some caFile } : AmqpLeanIn.Client.Options)) with
  | .error _ =>
      sayA s!"{caseId}|setup-failed|connect=error"
      pure 2
  | .ok client =>
      closeClientQuietly client
      let (trace?, seen) ← awaitPeerLine hooks peer "TRACE " 40 #[]
      match trace? with
      | none =>
          sayA s!"{caseId}|setup-failed|peer-did-not-report-trace|seen={showSeen seen}"
          pure 2
      | some traceLine =>
          if caseId == "AUTH1" then
            match expected? with
            | none =>
                sayA "AUTH1|setup-failed|environment-pair-not-supplied"
                pure 2
            | some expected =>
                match findInit seen with
                | none =>
                    sayA s!"AUTH1|assertion-failed|sasl-init-initial-response|peer=none|expected={hexOf expected}"
                    pure 1
                | some line =>
                    match lineFields line with
                    | ["SASL_INIT", mechanism, payloadHex] =>
                        match octetsOfHex payloadHex with
                        | none =>
                            sayA s!"AUTH1|setup-failed|peer-reported-an-unparsable-response|line={line}"
                            pure 2
                        | some actual =>
                            if mechanism != "PLAIN" then
                              sayA s!"AUTH1|assertion-failed|mechanism|expected=PLAIN|peer={mechanism}"
                              pure 1
                            else if actual != expected then
                              sayA s!"AUTH1|assertion-failed|sasl-init-initial-response|peer={hexOf actual}|expected={hexOf expected}"
                              pure 1
                            else
                              sayA s!"AUTH1|ok|mechanism=PLAIN|initial-response={hexOf actual}"
                              pure 0
                    | _ =>
                        sayA s!"AUTH1|setup-failed|peer-reported-an-unexpected-line|line={line}"
                        pure 2
          else
            let events := traceEvents traceLine
            match saslBeforeAmqp events with
            | some reason =>
                sayA s!"AUTH7|assertion-failed|{reason}|trace={traceLine}"
                pure 1
            | none =>
                sayA s!"AUTH7|ok|trace={traceLine}"
                pure 0

/-- The two ports one gate peer reports: the trusted listener and the
unverified one. -/
private def parseGateReady (line : String) : Option (UInt16 × UInt16) :=
  match line.trimAscii.toString.splitOn " " with
  | "READY" :: trusted :: unverified :: _ =>
      match trusted.toNat?, unverified.toNat? with
      | some trustedPort, some unverifiedPort =>
          some (UInt16.ofNat trustedPort, UInt16.ofNat unverifiedPort)
      | _, _ => none
  | _ => none

/-- The count a report line such as `TRUSTED_APP_BYTES 42` carries. -/
private def countOfLine (tag : String) (line : String) : Option Nat :=
  match line.splitOn " " with
  | [name, value] => if name == tag then value.toNat? else none
  | _ => none

/-- The typed refusal the unverified leg must produce: the public client's
transport carrier around the TLS connection failure. -/
private def isTlsConnectRefusal :
    Except AmqpLeanIn.Client.Error AmqpLeanIn.Client.Client → Bool
  | .error (.transport (.tls (.connect _))) => true
  | _ => false

/-- A short word for a returned client error, so the report distinguishes the
expected typed refusal from any other outcome without depending on diagnostics. -/
private def resultWord : AmqpLeanIn.Client.Error → String
  | .transport (.tls (.connect _)) => "transport(tls.connect)"
  | .transport _ => "transport(other)"
  | .closed => "closed"
  | _ => "other"

/-- AUTH3's conjunction. The trusted leg's parsed initial response is bound to
the environment; the unverified leg must return the typed TLS refusal and no
application bytes; and the trusted leg's own byte count is the affirmative
control for that detector. Both legs are observed before any verdict, so a
trusted-half failure still reports the unverified half. -/
private def gateProgram (hooks : Runtime.Hooks) (peer : IO.FS.Handle)
    (_peerIn : IO.FS.Handle) (trustedPort unverifiedPort : UInt16)
    (_hc : Runtime.HarnessClock) : Task.Async UInt32 := do
  let expected? ← expectedInitialResponse
  let options : AmqpLeanIn.Client.Options := { caFile := some caFile }
  match ← capture (AmqpLeanIn.Client.connect "127.0.0.1" trustedPort options) with
  | .error error =>
      sayA s!"AUTH3|setup-failed|trusted-connect|{resultWord error}"
      pure 2
  | .ok client =>
      closeClientQuietly client
      let (trustedReport?, seen1) ← awaitPeerLine hooks peer "TRUSTED_APP_BYTES " 80 #[]
      let unverifiedResult ←
        capture (AmqpLeanIn.Client.connect "127.0.0.1" unverifiedPort options)
      let (unverifiedReport?, seen2) ←
        match unverifiedResult with
        | .ok unverifiedClient =>
            closeClientQuietly unverifiedClient
            awaitPeerLine hooks peer "UNVERIFIED_APP_BYTES " 80 seen1
        | .error _ =>
            awaitPeerLine hooks peer "UNVERIFIED_APP_BYTES " 80 seen1
      let traceSeen := seen2.any (fun line => line.startsWith "TRACE ")
      let initLine? := findInit seen2
      let trustedBytes? := trustedReport?.bind (countOfLine "TRUSTED_APP_BYTES")
      let unverifiedBytes? := unverifiedReport?.bind (countOfLine "UNVERIFIED_APP_BYTES")
      let unverifiedState :=
        match unverifiedResult with
        | .ok _ => "client"
        | .error error => resultWord error
      let observations :=
        s!"trusted-bytes={trustedBytes?.getD 0}|unverified={unverifiedState}" ++
        s!"|unverified-bytes={unverifiedBytes?.getD 0}"
      let setup? : Option String :=
        if !traceSeen then some "peer-did-not-report-trace"
        else if trustedReport?.isNone then some "peer-did-not-report-trusted-bytes"
        else if trustedBytes?.isNone then some "trusted-application-bytes-unparsable"
        else if unverifiedReport?.isNone then some "peer-did-not-report-unverified-bytes"
        else if unverifiedBytes?.isNone then some "unverified-application-bytes-unparsable"
        else if expected?.isNone then some "environment-pair-not-supplied"
        else
          match initLine? with
          | none => none
          | some line =>
              match lineFields line with
              | ["SASL_INIT", _, payloadHex] =>
                  if (octetsOfHex payloadHex).isNone then
                    some "trusted-initial-response-unparsable"
                  else none
              | _ => some "trusted-report-unexpected"
      match setup? with
      | some reason =>
          sayA s!"AUTH3|setup-failed|{reason}|seen={showSeen seen2}"
          pure 2
      | none =>
          let trustedClause : Option String :=
            match expected?, initLine? with
            | some expected, some line =>
                match lineFields line with
                | ["SASL_INIT", mechanism, payloadHex] =>
                    match octetsOfHex payloadHex with
                    | some actual =>
                        if mechanism != "PLAIN" then
                          some s!"trusted-mechanism|peer={mechanism}"
                        else if actual != expected then
                          some s!"trusted-initial-response|peer={hexOf actual}|expected={hexOf expected}"
                        else none
                    | none => some "trusted-initial-response-unparsable"
                | _ => some "trusted-report-unexpected"
            | _, none => some "trusted-initial-response-absent"
            | none, _ => some "environment-pair-not-supplied"
          let typedClause :=
            if isTlsConnectRefusal unverifiedResult then none
            else some s!"unverified-result|peer={unverifiedState}"
          let bytesClause :=
            if unverifiedBytes?.getD 1 == 0 then none
            else some "unverified-application-bytes"
          let controlClause :=
            if trustedBytes?.getD 0 > 0 then none
            else some "trusted-application-byte-control"
          let failure? :=
            match trustedClause, typedClause, bytesClause, controlClause with
            | some reason, _, _, _ => some reason
            | none, some reason, _, _ => some reason
            | none, none, some reason, _ => some reason
            | none, none, none, some reason => some reason
            | none, none, none, none => none
          match failure? with
          | some reason =>
              sayA s!"AUTH3|assertion-failed|{reason}|{observations}"
              pure 1
          | none =>
              sayA s!"AUTH3|ok|{observations}"
              pure 0

private def spawnPeer (args : Array String) : IO (IO.Process.Child
    { stdin := .piped, stdout := .piped, stderr := .inherit }) :=
  IO.Process.spawn {
    cmd := "python3"
    args := args
    stdin := .piped
    stdout := .piped
    stderr := .inherit : IO.Process.SpawnArgs }

private def stopPeer (child : IO.Process.Child
    { stdin := .piped, stdout := .piped, stderr := .inherit }) : IO Unit := do
  child.kill
  let _ ← child.wait
  pure ()

private abbrev PeerProgram :=
  Runtime.Hooks → IO.FS.Handle → IO.FS.Handle → UInt16 → Runtime.HarnessClock →
    Task.Async UInt32

/-- Start one peer mode, run the caller's program against it, and stop the peer.
Both scenarios use the same mode: it reports either the AMQP-first path the base
revision takes or the SASL exchange the implemented client drives. -/
private def runPeer (e : Exe) (caseId mode : String) (program : PeerProgram) :
    IO UInt32 := do
  let child ← spawnPeer #["peer.py", mode, peerCert, peerKey]
  let ready ← child.stdout.getLine
  match parseReady ready with
  | none =>
      IO.println s!"{caseId}|setup-failed|peer-not-ready|line={ready}"
      stopPeer child
      return 2
  | some port =>
      let hooks ← Runtime.Hooks.new
      let hc ← Runtime.HarnessClock.new
      let _listener ← Runtime.Listener.bind (Runtime.loopback 0)
      let rc ← Runtime.run e (program hooks child.stdout child.stdin port hc)
      Runtime.Io.stop
      stopPeer child
      return rc

private abbrev GateProgram :=
  Runtime.Hooks → IO.FS.Handle → IO.FS.Handle → UInt16 → UInt16 →
    Runtime.HarnessClock → Task.Async UInt32

/-- Start the two-listener gate peer, run the AUTH3 caller against it, and stop
it. The trusted listener and the unverified listener are two independent TLS
endpoints in one peer process, so both ports are ready before the caller starts
and the trusted leg's reports are read before the unverified connection opens. -/
private def runTlsGate (e : Exe) (program : GateProgram) : IO UInt32 := do
  let child ← spawnPeer #["peer.py", "auth-tls-gate", peerCert, peerKey,
    unverifiedCert, unverifiedKey]
  let ready ← child.stdout.getLine
  match parseGateReady ready with
  | none =>
      IO.println s!"AUTH3|setup-failed|peer-not-ready|line={ready}"
      stopPeer child
      return 2
  | some (trustedPort, unverifiedPort) =>
      let hooks ← Runtime.Hooks.new
      let hc ← Runtime.HarnessClock.new
      let _listener ← Runtime.Listener.bind (Runtime.loopback 0)
      let rc ← Runtime.run e (program hooks child.stdout child.stdin trustedPort
        unverifiedPort hc)
      Runtime.Io.stop
      stopPeer child
      return rc

private def runCase (case : String) : IO UInt32 := do
  let e ← Sched.Executor.new LeanIn.Task.Item 256 1
  if case == "AUTH1" || case == "AUTH7" then
    runPeer e case "auth-plain" (authProgram case)
  else if case == "AUTH3" then
    runTlsGate e gateProgram
  else do
    IO.eprintln s!"driver|setup-failed|unknown-case|{case}"
    pure 2

end A2Driver

open A2Driver

def main : IO UInt32 := do
  match ← IO.getEnv "A2_CASE" with
  | none =>
      IO.eprintln "driver|setup-failed|A2_CASE is not set"
      return 2
  | some case =>
      try
        runCase case
      catch err =>
        IO.eprintln s!"driver|setup-failed|{err}"
        return 2
