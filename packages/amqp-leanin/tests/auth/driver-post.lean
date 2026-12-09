import AmqpLeanIn.Client
import AmqpLeanIn.Channel
import Client.Sasl
import LeanIn.Runtime.Net

/-!
# Authentication contract caller for the post-slice scenarios

`A2_CASE` selects one scenario: `AUTH2` (a post-initial PLAIN challenge is
refused without a second tuple), `AUTH4` (a rejected credential is the typed
authentication failure, the channel closes, and there is no retry), `AUTH5` (the
public request rendering carries no credential octets), `AUTH11` (the generic
`sasl-response` emitter writes exactly the caller's octets), or `AUTH12` (one
row of the environment-selection matrix). Exit status 0 is the scenario
holding, 1 is its own `Then` failing, and 2 is a setup failure that never
reached the assertion.

The callers of `connect` start the independent loopback peer from `peer.py`;
`AUTH5` and `AUTH11` exercise the public value surface directly, with no socket.
`AUTH12` runs the public `Channel.connect` control connection first, so the
peer's application-byte reader is affirmatively exercised in the same run
before the subject connection is judged.

The peer owns no assertion: it reports the frames it parsed and the bytes it
saw. The caller binds those reports to its own inputs and to the expected
selection rule.
-/

open LeanIn

namespace A2PostDriver

private abbrev Exe := Runtime.Executor 256

private def sayA (line : String) : Task.Async Unit :=
  Task.Async.ofIO (IO.println line)

private def capture {ε α : Type} (a : Task.EAsync ε α) : Task.Async (Except ε α) := a

private def netWord : LeanIn.Net.Error → String
  | .connect _ => "net.connect"
  | .dns _ => "net.dns"
  | .deadline => "net.deadline"
  | .cancelled => "net.cancelled"
  | .busy => "net.busy"
  | .closed => "net.closed"
  | .io _ => "net.io"

private def tlsWord : LeanIn.Net.Tls.Error → String
  | .connect _ => "tls.connect"
  | .timeout => "tls.timeout"
  | .io _ => "tls.io"

private def errorWord : AmqpLeanIn.Error → String
  | .net error => netWord error
  | .tls error => tlsWord error

private def clientErrorWord : AmqpLeanIn.Client.Error → String
  | .transport error => s!"transport({errorWord error})"
  | .closed => "closed"
  | .authentication mechanism outcome => s!"authentication({mechanism},{outcome})"
  | .config => "config"
  | .protocol condition reasonClass _ => s!"protocol({condition},{reasonClass})"

/-- The client's typed failure in full. `.config` is nullary and renders as the
fixed non-secret text; `.authentication` carries only the mechanism and the
outcome. -/
private def clientErrorText : AmqpLeanIn.Client.Error → String
  | .transport error => s!"transport({errorWord error})"
  | .closed => "closed"
  | .authentication mechanism outcome => s!"authentication({mechanism},{outcome})"
  | .config => "sasl plain credentials incomplete"
  | .protocol condition reasonClass message =>
      s!"protocol({condition},{reasonClass},{message})"

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

private def hexOf (bytes : Array UInt8) : String :=
  bytes.toList.foldl
    (fun (s : String) (b : UInt8) =>
      s.push (hexDigit (b.toNat / 16)) |>.push (hexDigit (b.toNat % 16)))
    ""

private def hexNibble? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

private def octetsOfHex (text : String) : Option (Array UInt8) :=
  let rec go (chars : List Char) (acc : List UInt8) : Option (List UInt8) :=
    match chars with
    | [] => some acc.reverse
    | high :: low :: rest =>
        match hexNibble? high, hexNibble? low with
        | some h, some l => go rest (UInt8.ofNat (h * 16 + l) :: acc)
        | _, _ => none
    | [_] => none
  go text.toList [] |>.map (fun bytes => bytes.toArray)

private def caFile : System.FilePath := "../channel/fixtures/trusted-ca.pem"
private def peerCert : String := "../channel/fixtures/trusted-leaf.pem"
private def peerKey : String := "../channel/fixtures/trusted-leaf-key.pem"

private def closeClientQuietly (client : AmqpLeanIn.Client.Client) : Task.Async Unit := do
  let _ ← capture (AmqpLeanIn.Client.close client)
  pure ()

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

private def awaitPeerLine (hooks : Runtime.Hooks) (out : IO.FS.Handle)
    (tag : String) (fuel : Nat) (seen : Array String) :
    Task.Async (Option String × Array String) := do
  let t ← IO.asTask (awaitLine out tag fuel seen) _root_.Task.Priority.dedicated
  Runtime.awaitTask hooks t

/-- The value of one `name=value` field in a peer report. -/
private def reportField (key : String) (fields : List String) : Option String :=
  fields.findSome? (fun item =>
    if item.startsWith key then some ((item.drop key.length).toString) else none)

private def reportNat (key : String) (fields : List String) : Option Nat :=
  (reportField key fields).bind (fun text => text.toNat?)

/-- The PLAIN initial response: empty authorization identity, NUL, the policy
name as UTF-8, NUL, the key text as supplied. -/
private def plainInitialResponse (name key : String) : Array UInt8 :=
  #[0] ++ name.toUTF8.data ++ #[0] ++ key.toUTF8.data

/-! ## AUTH2 — post-initial PLAIN challenge -/

private def auth2Program (hooks : Runtime.Hooks) (peer : IO.FS.Handle)
    (_peerIn : IO.FS.Handle) (port : UInt16) (_hc : Runtime.HarnessClock) :
    Task.Async UInt32 := do
  let result ← capture (AmqpLeanIn.Client.connect "127.0.0.1" port
    ({ caFile := some caFile } : AmqpLeanIn.Client.Options))
  match result with
  | .ok client => closeClientQuietly client
  | .error _ => pure ()
  let (report?, seen) ← awaitPeerLine hooks peer "SASL_FRAMES " 60 #[]
  match report? with
  | none =>
      sayA s!"AUTH2|setup-failed|peer-did-not-report-the-sasl-frames|seen={showSeen seen}"
      pure 2
  | some line =>
      let fields := ((line.drop "SASL_FRAMES ".length).toString).splitOn " "
      let initCount := reportNat "init=" fields
      let responseCount := reportNat "response=" fields
      let (errorPass, errorText) :=
        match result with
        | .error (.authentication mechanism outcome) =>
            (mechanism == "PLAIN", s!"authentication({mechanism},{outcome})")
        | .error err => (false, clientErrorWord err)
        | .ok _ => (false, "ok(client)")
      let framesPass := initCount == some 1 && responseCount == some 0
      if errorPass && framesPass then
        sayA s!"AUTH2|ok|result={errorText}|init={initCount.getD 0}|response={responseCount.getD 0}"
        pure 0
      else do
        if errorPass then
          sayA s!"AUTH2|result-pass|result={errorText}"
        else
          sayA s!"AUTH2|assertion-failed|result=expected=authentication(PLAIN,_)|observed={errorText}"
        if framesPass then
          sayA s!"AUTH2|frames-pass|init=1|response=0"
        else
          sayA s!"AUTH2|assertion-failed|frames=expected=init(1),response(0)|observed=init({initCount}),response({responseCount})"
        pure 1

/-! ## AUTH4 — typed rejection, close, and no retry -/

private def auth4Program (hooks : Runtime.Hooks) (peer : IO.FS.Handle)
    (peerIn : IO.FS.Handle) (port : UInt16) (_hc : Runtime.HarnessClock) :
    Task.Async UInt32 := do
  let result ← capture (AmqpLeanIn.Client.connect "127.0.0.1" port
    ({ caFile := some caFile } : AmqpLeanIn.Client.Options))
  match result with
  | .ok client => closeClientQuietly client
  | .error _ => pure ()
  let _ ← Task.Async.ofIO do
    peerIn.putStrLn "CONNECT_RETURNED"
    peerIn.flush
  let (teardown?, seen1) ← awaitPeerLine hooks peer "TEARDOWN " 60 #[]
  let (second?, seen2) ← awaitPeerLine hooks peer "SECOND_ACCEPT " 60 seen1
  let (report?, seen3) ← awaitPeerLine hooks peer "REPORT " 60 seen2
  match report? with
  | none =>
      sayA s!"AUTH4|setup-failed|peer-did-not-report-the-connection-outcome|seen={showSeen seen3}"
      pure 2
  | some line =>
      let fields := ((line.drop "REPORT ".length).toString).splitOn " "
      let peerOutcome := reportField "outcome=" fields
      let (authPass, authText) :=
        match result with
        | .error (.authentication mechanism outcome) =>
            (mechanism == "PLAIN" && some outcome == peerOutcome,
             s!"authentication({mechanism},{outcome})")
        | .error err => (false, clientErrorWord err)
        | .ok _ => (false, "ok(client)")
      let teardownPass := teardown? == some "TEARDOWN eof"
      let secondPass := second? == some "SECOND_ACCEPT none"
      let reportPass :=
        reportNat "accepted=" fields == some 1 &&
        reportField "second=" fields == some "none" &&
        reportNat "init=" fields == some 1 &&
        reportNat "response=" fields == some 0 &&
        peerOutcome == some "auth"
      if authPass && teardownPass && secondPass && reportPass then
        sayA s!"AUTH4|ok|result={authText}|peer={line}"
        pure 0
      else do
        if authPass then
          sayA s!"AUTH4|result-pass|result={authText}"
        else
          sayA s!"AUTH4|assertion-failed|result=expected=authentication(PLAIN,{peerOutcome})|observed={authText}"
        if teardownPass then
          sayA "AUTH4|teardown-pass|channel=eof"
        else
          sayA s!"AUTH4|assertion-failed|channel=expected=eof|observed={teardown?}"
        if secondPass then
          sayA "AUTH4|retry-pass|second-connection=none"
        else
          sayA s!"AUTH4|assertion-failed|retry=expected=none|observed={second?}"
        if reportPass then
          sayA "AUTH4|report-pass"
        else
          sayA s!"AUTH4|assertion-failed|report|peer={line}"
        pure 1

/-! ## AUTH5 — rendered request payload redaction -/

/-- A rendering probe carrying the same octets through a derived `Repr`, so the
detector's find of the octet rendering is established in this run by a value
the credential path did not render. -/
private structure PayloadProbe where
  bytes : Array UInt8
deriving Repr

private def sentinelKey : String := "A2-SYNTHETIC-KEY"
private def sentinelOctets : Array UInt8 := sentinelKey.toUTF8.data

private def renderRequest (request : SpecAMQP.Client.Sasl.Request) : String :=
  Std.Format.pretty (repr request)

private def auth5Program : IO UInt32 := do
  let rawControl := "policy-key:" ++ sentinelKey
  let octetNeedle := Std.Format.pretty (repr sentinelOctets)
  let octetControl := Std.Format.pretty (repr ({ bytes := sentinelOctets } : PayloadProbe))
  let initText := renderRequest (.initiateWithResponse sentinelOctets)
  let respText := renderRequest (.respond sentinelOctets)
  let rawDetectorFinds := rawControl.contains sentinelKey
  let octetDetectorFinds := octetControl.contains octetNeedle
  let initPass := !initText.contains sentinelKey && !initText.contains octetNeedle
  let respPass := !respText.contains sentinelKey && !respText.contains octetNeedle
  if rawDetectorFinds && octetDetectorFinds && initPass && respPass then
    IO.println "AUTH5|ok|raw-control=found|octet-control=found|initiate=redacted|respond=redacted"
    return 0
  else do
    if rawDetectorFinds then
      IO.println "AUTH5|raw-control-pass"
    else
      IO.println "AUTH5|assertion-failed|raw-control=expected=found|observed=missing"
    if octetDetectorFinds then
      IO.println "AUTH5|octet-control-pass"
    else
      IO.println "AUTH5|assertion-failed|octet-control=expected=found|observed=missing"
    if initPass then
      IO.println "AUTH5|initiate-pass|rendering=redacted"
    else
      IO.println s!"AUTH5|assertion-failed|initiate-rendering|observed={initText}"
    if respPass then
      IO.println "AUTH5|respond-pass|rendering=redacted"
    else
      IO.println s!"AUTH5|assertion-failed|respond-rendering|observed={respText}"
    return 1

/-! ## AUTH11 — the generic `sasl-response` emitter -/

private structure PlainProfile where

private def plainMechanism : String := "PLAIN"

private instance : SpecAMQP.Client.BrokerProfile.BrokerProfile PlainProfile where
  name _ := plainMechanism
  renderAddress _ _ _ :=
    .error ⟨"the PLAIN test profile renders no address"⟩
  selectAuthentication _ mechanisms :=
    if mechanisms.contains ⟨plainMechanism⟩ then .sasl ⟨plainMechanism⟩ else .none
  annotate _ annotations := annotations
  mapOutcome _ outcome := outcome
  capabilities _ := SpecAMQP.Client.BrokerProfile.Capabilities.empty

private def plainProfile : PlainProfile := {}

private def descriptorOf (typeName : String) : Option SpecAMQP.Spec.Codec.Value :=
  match (SpecAMQP.Generated.Oasis.types.find?
      (fun declaration => declaration.name == typeName)).bind
      (fun declaration => declaration.descriptor) with
  | some descriptor => some (.ulong (descriptor.domain * 2 ^ 32 + descriptor.code))
  | none => none

private def saslFrameOctets (body : SpecAMQP.Spec.Codec.Value) : Option (Array UInt8) :=
  match SpecAMQP.Spec.Frame.writeFrame
      { doff := SpecAMQP.Spec.Frame.minDoff
        frameType := .sasl
        channel := 0
        extended := #[]
        body := some body
        payload := #[] } with
  | .ok octets => some octets
  | .error _ => none

private def protocolHeaderOctets (layer : SpecAMQP.Spec.Connection.Layer) :
    Option (Array UInt8) :=
  (SpecAMQP.Spec.Connection.Layer.version layer).map (fun version =>
    (SpecAMQP.Spec.Connection.ProtocolHeader.mk
      (SpecAMQP.Spec.Connection.Layer.protocolId layer) version).octets)

private def stepOne (engine : SpecAMQP.Client.Sasl.Engine)
    (event : SpecAMQP.Client.State.Event SpecAMQP.Client.Sasl.Request) :
    Option (SpecAMQP.Client.Sasl.Engine × List (SpecAMQP.Client.State.Effect Empty)) :=
  match SpecAMQP.Client.Sasl.step plainProfile engine event with
  | .ok pair => some pair
  | .error _ => none

private def mechanismsOctets : Option (Array UInt8) :=
  match descriptorOf "sasl-mechanisms" with
  | some descriptor =>
      saslFrameOctets (.described descriptor (.list [.symbol plainMechanism]))
  | none => none

/-- The in-memory peer: parse the emitted octets as the frame layer reads a
frame, require the `sasl-response` performative, and return its mandatory
`response` field exactly. No assertion here; the caller compares. -/
private def peerParsedResponse (octets : Array UInt8) : Option (Array UInt8) :=
  match SpecAMQP.Spec.Frame.readFrame octets with
  | .error _ => none
  | .ok (frame, consumed) =>
      if consumed != octets.size || frame.frameType != .sasl then
        none
      else
        match frame.body with
        | none => none
        | some body =>
            if SpecAMQP.Spec.Connection.SaslFrame.ofBody body != .response then
              none
            else
              match body with
              | .described _ (.list [.binary payload]) => some payload
              | _ => none

private def auth11Program : IO UInt32 := do
  let responseOctets : Array UInt8 := "A2:C11:response".toUTF8.data
  let initialState : Array UInt8 := "A2:C11:initial".toUTF8.data
  match protocolHeaderOctets .sasl, mechanismsOctets with
  | some serverHeader, some mechanisms =>
      match stepOne SpecAMQP.Client.Sasl.Engine.initial (.request .sendHeader) with
      | none =>
          IO.println "AUTH11|setup-failed|engine-refused-the-protocol-header"
          return 2
      | some (afterHeader, _) =>
          match stepOne afterHeader (.octets serverHeader) with
          | none =>
              IO.println "AUTH11|setup-failed|engine-refused-the-server-header"
              return 2
          | some (afterServerHeader, _) =>
              match stepOne afterServerHeader (.octets mechanisms) with
              | none =>
                  IO.println "AUTH11|setup-failed|engine-refused-the-mechanisms"
                  return 2
              | some (afterMechanisms, _) =>
                  match stepOne afterMechanisms
                      (.request (.initiateWithResponse initialState)) with
                  | none =>
                      IO.println "AUTH11|setup-failed|engine-refused-the-initiation"
                      return 2
                  | some (afterInitiation, _) =>
                      match stepOne afterInitiation (.request (.respond responseOctets)) with
                      | none =>
                          IO.println "AUTH11|assertion-failed|respond=refused-by-the-engine|expected=sasl-response"
                          return 1
                      | some (_, effects) =>
                          let emitted := effects.filterMap (fun effect =>
                            match effect with
                            | .octets data => some data
                            | _ => none)
                          match emitted with
                          | [only] =>
                              match peerParsedResponse only with
                              | some parsed =>
                                  if parsed == responseOctets then do
                                    IO.println s!"AUTH11|ok|response={hexOf parsed}"
                                    return 0
                                  else do
                                    IO.println s!"AUTH11|assertion-failed|response|peer={hexOf parsed}|requested={hexOf responseOctets}"
                                    return 1
                              | none =>
                                  IO.println s!"AUTH11|assertion-failed|peer-parse|emitted={hexOf only}"
                                  return 1
                          | _ =>
                              IO.println s!"AUTH11|assertion-failed|emitted-frames|expected=1|observed={emitted.length}"
                              return 1
  | _, _ =>
      IO.println "AUTH11|setup-failed|the-declared-surface-lacks-the-sasl-version-or-mechanisms-type"
      return 2

/-! ## AUTH12 — environment selection matrix -/

private inductive Expected where
  | amqp
  | sasl
  | config
deriving Repr, BEq

private def expectedName : Expected → String
  | .amqp => "amqp"
  | .sasl => "sasl"
  | .config => "config"

/-- The selection rule the contract states: neither variable set keeps the
no-auth path, both present and non-empty select PLAIN, and every other
absent/empty combination is the incomplete configuration. -/
private def expectedRoute (name? key? : Option String) : Expected :=
  match name?, key? with
  | none, none => .amqp
  | some name, some key =>
      if name.isEmpty || key.isEmpty then .config else .sasl
  | _, _ => .config

private def auth12Program (hooks : Runtime.Hooks) (peer : IO.FS.Handle)
    (_peerIn : IO.FS.Handle) (port : UInt16) (_hc : Runtime.HarnessClock) :
    Task.Async UInt32 := do
  let name? ← IO.getEnv "AMQP_LEANIN_POLICY_NAME"
  let key? ← IO.getEnv "AMQP_LEANIN_POLICY_KEY"
  let expected := expectedRoute name? key?
  match protocolHeaderOctets .amqp with
  | none =>
      sayA "AUTH12|setup-failed|the-declared-surface-lacks-the-amqp-version"
      pure 2
  | some controlHeader =>
      match ← capture (AmqpLeanIn.Channel.connect "127.0.0.1" port
          ({ caFile := some caFile } : AmqpLeanIn.Channel.ConnectOptions)) with
      | .error err =>
          sayA s!"AUTH12|setup-failed|control-connect=error({errorWord err})"
          pure 2
      | .ok control =>
          match ← capture (AmqpLeanIn.Channel.write control
              (ByteArray.mk controlHeader) {}) with
          | .error err =>
              let _ ← capture (AmqpLeanIn.Channel.close control)
              sayA s!"AUTH12|setup-failed|control-write=error({errorWord err})"
              pure 2
          | .ok _ =>
              let _ ← capture (AmqpLeanIn.Channel.close control)
              let result ← capture (AmqpLeanIn.Client.connect "127.0.0.1" port
                ({ caFile := some caFile } : AmqpLeanIn.Client.Options))
              match result with
              | .ok client => closeClientQuietly client
              | .error _ => pure ()
              let (matrix?, seen) ← awaitPeerLine hooks peer "MATRIX " 60 #[]
              match matrix? with
              | none =>
                  sayA s!"AUTH12|setup-failed|peer-did-not-report-the-matrix|seen={showSeen seen}"
                  pure 2
              | some line =>
                  let fields := ((line.drop "MATRIX ".length).toString).splitOn " "
                  let control := reportField "control=" fields
                  let route := reportField "route=" fields
                  let bytes := reportNat "bytes=" fields
                  let init := reportField "init=" fields
                  if control != some "ok" then
                    sayA s!"AUTH12|setup-failed|application-byte-detector-not-affirmed|matrix={line}"
                    pure 2
                  else
                    let describe : String := s!"expected={expectedName expected}|route={route}|bytes={bytes}|init={init}"
                    match expected with
                    | .amqp =>
                        let connectPass :=
                          match result with
                          | .ok _ => true
                          | .error _ => false
                        let observed :=
                          match result with
                          | .ok _ => "ok(client)"
                          | .error err => s!"error({clientErrorWord err})"
                        let routePass := route == some "amqp" && bytes == some 8
                          && init == some "-"
                        if connectPass && routePass then do
                          sayA s!"AUTH12|ok|{describe}|connect={observed}"
                          pure 0
                        else do
                          if !connectPass then
                            sayA s!"AUTH12|assertion-failed|connect=expected=ok(client)|observed={observed}"
                          if !routePass then
                            sayA s!"AUTH12|assertion-failed|route=expected=amqp,bytes(8),init(-)|observed=route({route}),bytes({bytes}),init({init})"
                          pure 1
                    | .sasl =>
                        match name?, key? with
                        | some name, some key =>
                            let expectedBytes := plainInitialResponse name key
                            let connectPass :=
                              match result with
                              | .ok _ => true
                              | .error _ => false
                            let observed :=
                              match result with
                              | .ok _ => "ok(client)"
                              | .error err => s!"error({clientErrorWord err})"
                            let routePass := route == some "sasl" && bytes == some 8
                              && init == some (hexOf expectedBytes)
                            if connectPass && routePass then do
                              sayA s!"AUTH12|ok|{describe}|connect={observed}"
                              pure 0
                            else do
                              if !connectPass then
                                sayA s!"AUTH12|assertion-failed|connect=expected=ok(client)|observed={observed}"
                              if !routePass then
                                sayA s!"AUTH12|assertion-failed|route=expected=sasl,bytes(8),init({hexOf expectedBytes})|observed=route({route}),bytes({bytes}),init({init})"
                              pure 1
                        | _, _ =>
                            sayA "AUTH12|setup-failed|the-sasl-row-needs-both-assignments"
                            pure 2
                    | .config =>
                        let (errorPass, observed) :=
                          match result with
                          | .error err => (clientErrorText err == "sasl plain credentials incomplete",
                                           s!"error({clientErrorText err})")
                          | .ok _ => (false, "ok(client)")
                        let routePass := route == some "none" && bytes == some 0
                          && init == some "-"
                        if errorPass && routePass then do
                          sayA s!"AUTH12|ok|{describe}|connect={observed}"
                          pure 0
                        else do
                          if errorPass then
                            sayA s!"AUTH12|error-pass|connect={observed}"
                          else
                            sayA s!"AUTH12|assertion-failed|connect=expected=error(sasl plain credentials incomplete)|observed={observed}"
                          if routePass then
                            sayA "AUTH12|route-pass|no-application-byte"
                          else
                            sayA s!"AUTH12|assertion-failed|route=expected=none,bytes(0),init(-)|observed=route({route}),bytes({bytes}),init({init})"
                          pure 1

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

private def runCase (case : String) : IO UInt32 := do
  if case == "AUTH5" then
    auth5Program
  else if case == "AUTH11" then
    auth11Program
  else if case == "AUTH2" then
    let e ← Sched.Executor.new LeanIn.Task.Item 256 1
    runPeer e case "auth-challenge" auth2Program
  else if case == "AUTH4" then
    let e ← Sched.Executor.new LeanIn.Task.Item 256 1
    runPeer e case "auth-reject" auth4Program
  else if case == "AUTH12" then
    let e ← Sched.Executor.new LeanIn.Task.Item 256 1
    runPeer e case "auth-matrix" auth12Program
  else do
    IO.eprintln s!"driver|setup-failed|unknown-case|{case}"
    pure 2

end A2PostDriver

open A2PostDriver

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
