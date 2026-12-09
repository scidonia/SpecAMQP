import AmqpLeanIn.Supervisor
import LeanIn.Runtime.Net

/-!
# Supervisor contract caller

`S2_CASE` selects one scenario. The driver starts the independent loopback peer
from `peer.py`, waits for its `READY` line, drives the public
`AmqpLeanIn.Supervisor` boundary through `Runtime.withCarrierLoop`/`runOn`, and
asserts the scenario's `Then`. Exit status 0 is the scenario holding, 1 is its
own `Then` failing, and 2 is a setup failure that never reached the assertion.

The actor is a Lean caller holding one opaque `AmqpLeanIn.Supervisor` value. It
drives the supplied `HarnessClock` from outside the carrier: every advance runs
on a stock thread through `IO.asTask` and is awaited back on the carrier, so the
off-wheel retry deadlines resume on the shared route while the carrier loop
remains the only owner of the connection's live-wheel timers.

The peer owns no assertion. It reports the parsed protocol header, Open, Begin,
Attach, Credit, Transfer, Disposition, Clean Close, SASL frames, and connection
counters it observed; the caller binds those reports to its own message values
and to the injected clock's instants.

The supervisor's retry delays and the caller's own markers live in the
`HarnessClock`'s list: the supervisor's adapter registers them with
`HarnessClock.scheduleId` and never arms the carrier wheel. A marker placed one
millisecond before a retry deadline therefore proves, by the virtual instant the
advance stopped at, that no deadline could have fired earlier; the advance that
follows reaches the deadline itself.

No scenario asserts elapsed host time. A host bound appears only as a watchdog
around the carrier's own IO completion (a failed receive or a close), and the
peer's `WAIT` window bounds how long a missing connection event is observed.
When such a bound expires the run reports a setup failure, never a scenario
outcome.
-/

open LeanIn

namespace S2Driver

private abbrev Exe := Runtime.Executor 256

private def sayA (line : String) : Task.Async Unit :=
  Task.Async.ofIO (IO.println line)

/-- The underlying `Except` of a supervisor computation, so the caller can
branch on the constructor it observed without inspecting diagnostics. -/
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

/-- The client's typed failure, rendered by constructor. -/
private def clientErrorWord : AmqpLeanIn.Client.Error → String
  | .transport error => s!"transport({errorWord error})"
  | .closed => "closed"
  | .authentication mechanism outcome => s!"authentication({mechanism},{outcome})"
  | .config => "config"
  | .protocol condition reasonClass _ =>
      s!"protocol({condition},{reasonClass})"

private def isTransport : AmqpLeanIn.Client.Error → Bool
  | .transport _ => true
  | _ => false

private def isLimitRefusal : AmqpLeanIn.Client.Error → Bool
  | .protocol condition reasonClass _ =>
      reasonClass == "limit" &&
        condition == SpecAMQP.Client.Session.illegalStateCondition
  | _ => false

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

/-- Decode the lowercase hex payload the peer reported, so the caller compares
byte sequences it parsed rather than the text of a token. -/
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

/-- The Data-section descriptor the declared surface names, so a message the
caller builds is the format-0 Data section the peer parses. -/
private def dataDescriptor : SpecAMQP.Spec.Codec.Value :=
  match SpecAMQP.Generated.Oasis.descriptorOf "data" with
  | some declaration => .ulong (declaration.domain * 2 ^ 32 + declaration.code)
  | none => .null

private def dataSection (payload : SpecAMQP.Harness.Octets) :
    SpecAMQP.Spec.Codec.Value :=
  .described dataDescriptor (.binary payload)

private def dataMessage (payload : SpecAMQP.Harness.Octets) :
    AmqpLeanIn.Client.Message :=
  { sections := [dataSection payload] }

/-- A message whose only section is not a described value. Encoding refuses it
before any write or credit state changes, so a probe with it observes the
client's current phase without consuming a delivered message. -/
private def encodingRefusalMessage : AmqpLeanIn.Client.Message :=
  { sections := [.string "s2-probe"] }

private def sectionText : SpecAMQP.Spec.Codec.Value → String
  | .described _ (.binary payload) => s!"data({hexOf payload})"
  | .described _ _ => "described"
  | _ => "other"

private def sectionsText (sections : List SpecAMQP.Spec.Codec.Value) : String :=
  match sections with
  | [] => "<empty>"
  | _ => String.intercalate "," (sections.map sectionText)

/-- The fixed PEM set the Channel, Client, and Auth contracts use, read-only. -/
private def caFile : System.FilePath := "../channel/fixtures/trusted-ca.pem"
private def peerCert : String := "../channel/fixtures/trusted-leaf.pem"
private def peerKey : String := "../channel/fixtures/trusted-leaf-key.pem"

/-- The scenario messages. Each request, response, fill, and replacement differs
from every other in the same scenario, so an echo or a misrouted message cannot
satisfy a relation. -/
private def c1Request : SpecAMQP.Harness.Octets := "S2:C1:request".toUTF8.data
private def c1Response : SpecAMQP.Harness.Octets := "S2:C1:response".toUTF8.data
private def c1aReplacement : SpecAMQP.Harness.Octets :=
  "S2:C1a:replacement".toUTF8.data
private def c2aRecovered : SpecAMQP.Harness.Octets :=
  "S2:C2a:recovered".toUTF8.data
private def c2dBlocked : SpecAMQP.Harness.Octets := "S2:C2d:blocked".toUTF8.data
private def c2dSecond : SpecAMQP.Harness.Octets := "S2:C2d:second".toUTF8.data
private def c2dBarrier : SpecAMQP.Harness.Octets := "S2:C2d:barrier".toUTF8.data
private def c3Request : SpecAMQP.Harness.Octets := "S2:C3:request".toUTF8.data
private def c3Replacement : SpecAMQP.Harness.Octets :=
  "S2:C3:replacement".toUTF8.data
private def c4Request : SpecAMQP.Harness.Octets := "S2:C4:request".toUTF8.data
private def c4Barrier : SpecAMQP.Harness.Octets := "S2:C4:barrier".toUTF8.data
private def c4Replacement : SpecAMQP.Harness.Octets :=
  "S2:C4:replacement".toUTF8.data

private def fillPayload (index : Nat) : SpecAMQP.Harness.Octets :=
  s!"S2:C1a:fill-{index}".toUTF8.data

private def closeSupervisor (supervisor : AmqpLeanIn.Supervisor.Supervisor) :
    Task.Async Unit := do
  let _ ← capture (AmqpLeanIn.Supervisor.close supervisor)
  pure ()

/-! ## Peer lines -/

/-- Read peer lines until one starts with `prefix`, keeping what was seen for a
setup diagnostic. `getLine` returns the empty string at end of stream. -/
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
stock thread and its completion resumes the computation through the leaf seam. -/
private def awaitPeerLine (hooks : Runtime.Hooks) (out : IO.FS.Handle)
    (tag : String) (fuel : Nat) (seen : Array String) :
    Task.Async (Option String × Array String) := do
  let t ← IO.asTask (awaitLine out tag fuel seen) _root_.Task.Priority.dedicated
  Runtime.awaitTask hooks t

private def peerCommand (hooks : Runtime.Hooks) (peer peerIn : IO.FS.Handle)
    (command tag : String) (fuel : Nat) (seen : Array String) :
    Task.Async (Option String × Array String) := do
  Task.Async.ofIO do
    peerIn.putStrLn command
    peerIn.flush
  awaitPeerLine hooks peer tag fuel seen

private def fieldText (key : String) (line : String) : Option String :=
  let fieldPrefix := key ++ "="
  let found := (line.splitOn " ").find? (fun f => f.startsWith fieldPrefix)
  match found with
  | some f => (f.splitOn "=").getLast?
  | none => none

private def fieldNat (key : String) (line : String) : Option Nat :=
  (fieldText key line).bind (fun value => value.toNat?)

/-- One `WAIT` reply: what the peer observed beyond the caller's baseline and
the counters after it. -/
private structure PeerWait where
  observed : String
  conns : Nat
  attempts : Nat

private def parseWait (line : String) : Option PeerWait :=
  match fieldText "observed" line, fieldNat "conns" line,
      fieldNat "attempts" line with
  | some observed, some conns, some attempts =>
      some { observed, conns, attempts }
  | _, _, _ => none

/-- Ask the peer how many attempts and parsed connections it has seen. -/
private def probePeer (hooks : Runtime.Hooks) (peer peerIn : IO.FS.Handle)
    (seen : Array String) : Task.Async (Option String × Array String) :=
  peerCommand hooks peer peerIn "PROBE" "STATS " 40 seen

/-- Wait until the peer sees an attempt or parsed connection beyond `attempts`
and `conns`, or `millis` elapses; the window is a liveness bound, never an
assertion. -/
private def waitPeer (hooks : Runtime.Hooks) (peer peerIn : IO.FS.Handle)
    (attempts conns millis : Nat) (seen : Array String) :
    Task.Async (Option PeerWait × Array String) := do
  let (reply?, seen') ← peerCommand hooks peer peerIn
    s!"WAIT {attempts} {conns} {millis}" "WAIT " 80 seen
  match reply? with
  | none => pure (none, seen')
  | some line => pure (parseWait line, seen')

/-- One `PROBE` reply's counters. -/
private structure PeerStats where
  conns : Nat
  attempts : Nat

private def peerStats? (line : Option String) : Option PeerStats :=
  match line with
  | some reply =>
      some { conns := (fieldNat "conns" reply).getD 0
             attempts := (fieldNat "attempts" reply).getD 0 }
  | none => none

/-- The lines after the first occurrence of `marker`, so a session's Attach
records can be read separately from the sessions before it. -/
private partial def afterFirstMarker (marker : String) (lines : List String) :
    List String :=
  match lines with
  | [] => []
  | line :: rest => if line == marker then rest else afterFirstMarker marker rest

private def linesAfterFirst (marker : String) (lines : Array String) : Array String :=
  (afterFirstMarker marker lines.toList).toArray

/-- The client Attach records the peer parsed, as name/role pairs. The peer
reports the name and role bool of each client Attach it read. -/
private def attachRecords (lines : Array String) : List (String × String) :=
  lines.toList.filterMap fun line =>
    match lineFields line with
    | ["ATTACH", name, _handle, role] => some (name, role)
    | _ => none

/-- Whether the session carries exactly the two client links the contract
requires: one `send` sender and one `receive` receiver, and nothing else. -/
private def attachSessionOk (lines : Array String) : Bool :=
  let records := attachRecords lines
  records.length == 2 &&
    records.countP (fun record => record == ("send", "False")) == 1 &&
    records.countP (fun record => record == ("receive", "True")) == 1

private def attachText (lines : Array String) : String :=
  let records := attachRecords lines
  if records.isEmpty then "none"
  else String.intercalate "," (records.map fun record => s!"{record.1}:{record.2}")

/-- Whether a ledger entry is the delivery the caller sent, matching both the
delivery-number the client returned and the tag the peer parsed from the wire. -/
private def entryMatches (deliveryId : Nat) (tag : SpecAMQP.Harness.Octets)
    (entry : AmqpLeanIn.Client.AccountingEntry) : Bool :=
  entry.deliveryId == deliveryId && entry.deliveryTag == tag

private def entriesText (entries : List AmqpLeanIn.Client.AccountingEntry) : String :=
  if entries.isEmpty then "none"
  else String.intercalate "," (entries.map fun entry =>
    s!"{entry.deliveryId}:{hexOf entry.deliveryTag}")

private def accountingText (accounting : AmqpLeanIn.Client.Accounting) : String :=
  s!"settled={entriesText accounting.settled}/outstanding={entriesText accounting.outstanding}"

/-- One scheduling turn: a no-op enqueued behind the work already queued and
awaited. It is a carrier flush, not a clock, so the absence checks that use it
never depend on host time. -/
private def settleTurn : Task.Async Unit := do
  let turn ← Task.Async.spawn (pure ())
  Task.Async.await turn

private def firstClause : List (Option String) → Option String
  | [] => none
  | some reason :: _ => some reason
  | none :: rest => firstClause rest

private def clause (ok : Bool) (reason : String) : Option String :=
  if ok then none else some reason

/-! ## Carrier and clock helpers -/

private def newGate : IO (Task.Task Unit) := do
  let cell ← Task.Join.new (α := Unit)
  let token ← Task.Cancel.new
  return ⟨cell, token⟩

/-- Yield one host instant on the live carrier wheel. The waiter parks, and the
carrier's own loop is free to service socket completions while it waits; the
instant is a setup pacing bound, never a scenario outcome. -/
private def waitTurn (hooks : Runtime.Hooks) : Task.Async Unit :=
  Runtime.sleep (Runtime.Clock.live hooks)
    (Std.Time.Millisecond.Offset.ofNat 2)

/-- One virtual instant as a marker. The fire is a no-op: the advance returns
after running it, and the caller reads the resulting instant. -/
private def scheduleMarker (hc : Runtime.HarnessClock) (offsetMs : Nat) :
    Task.Async Unit := do
  let now ← Task.Async.ofIO (Runtime.HarnessClock.now hc)
  let _ ← Task.Async.ofIO
    (Runtime.HarnessClock.scheduleId hc (now + offsetMs * 1000000) (pure ()))
  pure ()

private def harnessNow (hc : Runtime.HarnessClock) : Task.Async Nat :=
  Task.Async.ofIO (Runtime.HarnessClock.now hc)

private def harnessPending (hc : Runtime.HarnessClock) : Task.Async Nat :=
  Task.Async.ofIO (Runtime.HarnessClock.pending hc)

/-- Advance the harness clock to its earliest pending deadline on a stock
thread, leaving the carrier free to resume the woken computation on the shared
route. -/
private def advanceExternal (hooks : Runtime.Hooks)
    (hc : Runtime.HarnessClock) : Task.Async Bool := do
  let t ← IO.asTask (Runtime.HarnessClock.advance hc)
    _root_.Task.Priority.dedicated
  Runtime.awaitTask hooks t

private def taskValue? {α : Type} (t : Task.Task α) : Task.Async (Option α) :=
  Task.Async.ofIO (Task.Join.value? t.cell)

/-- Poll a task until it completes or the host watchdog bound expires. The bound
is a setup watchdog around the carrier's IO; no scenario outcome reads it. -/
private partial def awaitTaskWithin {α : Type} (hooks : Runtime.Hooks)
    (t : Task.Task α) (deadline : Nat) : Task.Async (Option α × Bool) := do
  match ← taskValue? t with
  | some value => pure (some value, false)
  | none =>
      let now ← Task.Async.ofIO IO.monoNanosNow
      if now ≥ deadline then pure (none, true)
      else do waitTurn hooks; awaitTaskWithin hooks t deadline

/-- Poll until a supervisor backoff timer is pending, or the setup watchdog
expires. -/
private partial def awaitPending (hooks : Runtime.Hooks)
    (hc : Runtime.HarnessClock) (deadline : Nat) : Task.Async (Bool × Bool) := do
  let pending ← harnessPending hc
  if pending > 0 then pure (true, false)
  else
    let now ← Task.Async.ofIO IO.monoNanosNow
    if now ≥ deadline then pure (false, true)
    else do waitTurn hooks; awaitPending hooks hc deadline

/-- Poll a receive computation until it completes or a supervisor retry timer
is armed, within the setup watchdog. The arm is what a recovering supervisor does
after surfacing a transport failure; the completion is what a terminal receive does. -/
private partial def awaitRecoveryOrArm {α : Type} (hooks : Runtime.Hooks)
    (hc : Runtime.HarnessClock) (t : Task.Task α) (deadline : Nat) :
    Task.Async (Option α × Nat × Bool) := do
  match ← taskValue? t with
  | some value => pure (some value, ← harnessPending hc, false)
  | none =>
      let pending ← harnessPending hc
      if pending > 0 then pure (none, pending, false)
      else
        let now ← Task.Async.ofIO IO.monoNanosNow
        if now ≥ deadline then pure (none, 0, true)
        else do waitTurn hooks; awaitRecoveryOrArm hooks hc t deadline

/-- The number the deliveries mailbox is created with, read out of the driver
source the run is built from, so the fixture is the production capacity rather
than a constant copied beside it. -/
private partial def lastDigitRun (chars : List Char) (current : String)
    (last : Option String) : Option String :=
  match chars with
  | [] => if current.isEmpty then last else some current
  | c :: rest =>
      if '0' ≤ c && c ≤ '9' then
        lastDigitRun rest (current.push c) last
      else if current.isEmpty then
        lastDigitRun rest "" last
      else
        lastDigitRun rest "" (some current)

private def readMailboxCapacity : IO (Except String Nat) := do
  let path : System.FilePath := "../../AmqpLeanIn/Driver.lean"
  try
    let text ← IO.FS.readFile path
    let lines := text.splitOn "\n"
    match lines.find? (fun line =>
        (line.splitOn "Channel.new").length > 1 &&
          (line.splitOn "(Except Error Received)").length > 1) with
    | none => pure (.error s!"no deliveries-mailbox line in {path}")
    | some line =>
        match (lastDigitRun line.toList "" none).bind (fun s => s.toNat?) with
        | some capacity => pure (.ok capacity)
        | none =>
            pure (.error s!"no capacity number on the deliveries-mailbox line: {line}")
  catch err => pure (.error s!"cannot read {path}: {err}")

/-- The clean-close scenario's own clock marker: one millisecond past the first
retry interval, so an implementation that recovers from `closed` would have
connected by then and an implementation that treats it as terminal has not. -/
private def closeRetryMarker : Nat := 101

/-- A millisecond count as the nanoseconds the harness instant reports. -/
private def ms (millis : Nat) : Nat := millis * 1000000

/-! ## S2C1 — a surfaced read-side transport loss recovers at 100 ms -/

private def c1Program (e : Exe) (hooks : Runtime.Hooks) (peer peerIn : IO.FS.Handle)
    (port : UInt16) (hc : Runtime.HarnessClock) : Task.Async UInt32 := do
  let options : AmqpLeanIn.Supervisor.Options :=
    { caFile := some caFile, clock := hc }
  match ← capture (AmqpLeanIn.Supervisor.connect "127.0.0.1" port options) with
  | .error err =>
      sayA s!"S2C1|setup-failed|connect=error({clientErrorWord err})"
      pure 2
  | .ok supervisor =>
      let gate ← newGate
      let recvTask ← Task.Async.spawn do
        let push ← Task.Async.push
        Task.Join.resolve gate.cell push ()
        capture (AmqpLeanIn.Supervisor.receive supervisor)
      let _ ← Task.Async.await gate
      let (reset?, seen1) ← peerCommand hooks peer peerIn "RESET" "RESET_DONE" 60 #[]
      match reset? with
      | none =>
          closeSupervisor supervisor
          sayA s!"S2C1|setup-failed|peer-did-not-reset|seen={showSeen seen1}"
          pure 2
      | some _ =>
          let deadline ← Task.Async.ofIO IO.monoNanosNow
          let deadline := deadline + 5000000000
          let (early?, pending, timedOut) ←
            awaitRecoveryOrArm hooks hc recvTask deadline
          match early? with
          | some (.error err) =>
              let (stats?, _) ← probePeer hooks peer peerIn seen1
              closeSupervisor supervisor
              sayA s!"S2C1|assertion-failed|receive=expected=ok(S2:C1:response)|observed=error({clientErrorWord err})|peer={stats?.getD "unavailable"}"
              pure 1
          | some (.ok received) =>
              closeSupervisor supervisor
              sayA s!"S2C1|assertion-failed|receive=expected=ok(S2:C1:response)|observed=delivered-before-recovery|delivery={received.deliveryId}"
              pure 1
          | none =>
              if pending == 0 then do
                closeSupervisor supervisor
                sayA s!"S2C1|setup-failed|no-recovery-timer-was-armed|timeout={timedOut}|seen={showSeen seen1}"
                pure 2
              else do
                let base ← harnessNow hc
                scheduleMarker hc 99
                let _ ← advanceExternal hooks hc
                let now99 ← harnessNow hc
                let (stats99?, seen2) ← probePeer hooks peer peerIn seen1
                let beforeStats := peerStats? stats99?
                let _ ← advanceExternal hooks hc
                let now100 ← harnessNow hc
                let (after?, seen3) ← waitPeer hooks peer peerIn 1 1 3000 seen2
                let recvResult ← Task.Async.await recvTask
                -- The replacement message has resolved through the same handle;
                -- read the parsed-connection count from a probe taken after that,
                -- not from the WAIT reply that returns on the attempt alone.
                let (parsed?, seen5) ← probePeer hooks peer peerIn seen3
                let parsedStats := peerStats? parsed?
                let absentBefore : Bool :=
                  now99 == base + ms 99 &&
                    (match beforeStats with
                     | some s => s.conns == 1 && s.attempts == 1
                     | none => false)
                let deadlineReached : Bool := now100 == base + ms 100
                let replacementParsed : Bool :=
                  deadlineReached && (match parsedStats with
                     | some s => s.conns >= 2
                     | none => false)
                match recvResult with
                | .error err =>
                    closeSupervisor supervisor
                    sayA s!"S2C1|assertion-failed|receive=expected=ok(S2:C1:response)|observed=error({clientErrorWord err})"
                    pure 1
                | .ok received =>
                    if received.message.sections != [dataSection c1Response] then do
                      closeSupervisor supervisor
                      sayA s!"S2C1|assertion-failed|receive-message|caller={sectionsText received.message.sections}|peer=data({hexOf c1Response})"
                      pure 1
                    else if beforeStats.isNone then do
                      closeSupervisor supervisor
                      sayA s!"S2C1|setup-failed|probe-after-the-99ms-marker|seen={showSeen seen2}"
                      pure 2
                    else if !absentBefore then do
                      closeSupervisor supervisor
                      sayA s!"S2C1|assertion-failed|replacement-before-deadline|clock={now99}|expected={base + ms 99}|peer={beforeStats.map (fun s => s!"{s.conns}/{s.attempts}") |>.getD "none"}"
                      pure 1
                    else if !deadlineReached then do
                      closeSupervisor supervisor
                      sayA s!"S2C1|assertion-failed|deadline|clock={now100}|expected={base + ms 100}"
                      pure 1
                    else if !replacementParsed then do
                      closeSupervisor supervisor
                      sayA s!"S2C1|setup-failed|no-replacement-parsed-at-the-deadline|clock={now100}|probe={parsedStats.map (fun s => s!"{s.conns}/{s.attempts}") |>.getD "none"}|wait={after?.map (fun w => s!"{w.observed}/{w.conns}/{w.attempts}") |>.getD "none"}"
                      pure 2
                    else do
                      let sendResult ← capture
                        (AmqpLeanIn.Supervisor.send supervisor
                          (dataMessage c1Request))
                      match sendResult with
                      | .error err =>
                          closeSupervisor supervisor
                          sayA s!"S2C1|assertion-failed|send=ok|observed=error({clientErrorWord err})"
                          pure 1
                      | .ok sentId =>
                        let (outbound?, seen4) ← awaitPeerLine hooks peer "OUTBOUND " 60 seen5
                        closeSupervisor supervisor
                        match outbound? with
                        | none =>
                            sayA s!"S2C1|assertion-failed|peer-did-not-report-the-send|seen={showSeen seen4}"
                            pure 1
                        | some line =>
                            match lineFields line with
                            | _ :: id :: _tag :: format :: data :: others :: _ =>
                                match id.toNat? with
                                | none =>
                                    sayA s!"S2C1|assertion-failed|peer-delivery-id-unparsable|line={line}"
                                    pure 1
                                | some peerId =>
                                    if peerId != sentId then do
                                      sayA s!"S2C1|assertion-failed|delivery-id|peer={peerId}|caller={sentId}"
                                      pure 1
                                    else if format != "0" then do
                                      sayA s!"S2C1|assertion-failed|message-format|peer={format}|expected=0"
                                      pure 1
                                    else if data != hexOf c1Request then do
                                      sayA s!"S2C1|assertion-failed|message|peer={data}|caller={hexOf c1Request}"
                                      pure 1
                                    else if others != "0" then do
                                      sayA s!"S2C1|assertion-failed|message-shape|peer-other-sections={others}|expected=0"
                                      pure 1
                                    else do
                                      sayA s!"S2C1|ok|replacement-at={now100 - base}|response=data({hexOf c1Response})|sent={peerId}"
                                      pure 0
                            | _ =>
                                sayA s!"S2C1|assertion-failed|peer-line-shape|line={line}"
                                pure 1

/-! ## S2C1a — a full deliveries mailbox preserves the transport cause -/

/-- The settled disposition the peer must have parsed for one filled delivery. -/
private def dispositionLineOk (index : Nat) (line : String) : Bool :=
  match lineFields line with
  | ["DISPOSITION_SENT", role, first, last, settled] =>
      role == "True" && first.toNat? == some index
        && last.toNat? == some index && settled == "True"
  | _ => false

private def c1aProgram (e : Exe) (hooks : Runtime.Hooks) (peer peerIn : IO.FS.Handle)
    (port : UInt16) (hc : Runtime.HarnessClock) : Task.Async UInt32 := do
  match ← Task.Async.ofIO readMailboxCapacity with
  | .error reason =>
      sayA s!"S2C1a|setup-failed|deliveries-mailbox-capacity|{reason}"
      pure 2
  | .ok capacity =>
      let options : AmqpLeanIn.Supervisor.Options :=
        { caFile := some caFile, clock := hc }
      match ← capture (AmqpLeanIn.Supervisor.connect "127.0.0.1" port options) with
      | .error err =>
          sayA s!"S2C1a|setup-failed|connect=error({clientErrorWord err})"
          pure 2
      | .ok supervisor =>
          let (fill?, seen1) ← peerCommand hooks peer peerIn
            s!"FILL {capacity}" "FILL_READY " 80 #[]
          match fill? with
          | none =>
              closeSupervisor supervisor
              sayA s!"S2C1a|setup-failed|peer-did-not-fill|seen={showSeen seen1}"
              pure 2
          | some line =>
              let dispositions :=
                seen1.filter (fun l => l.startsWith "DISPOSITION_SENT ")
              let allSettled :=
                dispositions.size == capacity &&
                  (List.range capacity).all (fun index =>
                    dispositions.getD index "" |> dispositionLineOk index)
              let (reset?, seen2) ← peerCommand hooks peer peerIn
                "RESET" "RESET_DONE" 60 seen1
              if !allSettled then do
                closeSupervisor supervisor
                sayA s!"S2C1a|setup-failed|peer-did-not-settle-every-filled-delivery|expected={capacity}|dispositions={dispositions.size}|line={line}"
                pure 2
              else match reset? with
              | none =>
                  closeSupervisor supervisor
                  sayA s!"S2C1a|setup-failed|peer-did-not-reset|seen={showSeen seen2}"
                  pure 2
              | some _ =>
                  -- Wait until the client has recorded the read-side failure.
                  -- The probe is refused by the encoder while the connection is
                  -- open and reports the stored transport cause once the
                  -- failure is recorded; it never reads the deliveries mailbox,
                  -- so the mailbox is still full when the failure is stored.
                  let deadline ← Task.Async.ofIO IO.monoNanosNow
                  let deadline := deadline + 5000000000
                  let probe : Task.Async (Option String) := do
                    let outcome ← capture
                      (AmqpLeanIn.Supervisor.send supervisor
                        encodingRefusalMessage)
                    match outcome with
                    | .error err =>
                        if isTransport err then pure (some "transport")
                        else match err with
                          | .protocol _ _ _ => pure none
                          | _ => pure (some s!"unexpected-error({clientErrorWord err})")
                    | .ok id => pure (some s!"unexpected-send({id})")
                  let rec awaitRecorded (fuel : Nat) : Task.Async (Option String) := do
                    match fuel with
                    | 0 => pure none
                    | fuel + 1 =>
                        let now ← Task.Async.ofIO IO.monoNanosNow
                        if now ≥ deadline then pure none
                        else do
                          let probed ← probe
                          match probed with
                          | some "transport" => pure (some "transport")
                          | some reason => pure (some reason)
                          | none =>
                              -- the probe may park on the client's owner; yield
                              -- and retry without touching the deliveries mailbox
                              waitTurn hooks
                              awaitRecorded fuel
                  match ← awaitRecorded 100000 with
                  | some "transport" =>
                      -- Drain every already-queued message; the mailbox is
                      -- closed but still holds them, FIFO.
                      let rec drain (index : Nat) : Task.Async (Option String) := do
                        if index >= capacity then pure none
                        else do
                          let received ← capture
                            (AmqpLeanIn.Supervisor.receive supervisor)
                          match received with
                          | .ok message =>
                              if message.message.sections
                                  != [dataSection (fillPayload index)] then
                                pure (some s!"message-{index}={sectionsText message.message.sections}")
                              else drain (index + 1)
                          | .error err =>
                              pure (some s!"receive-{index}=error({clientErrorWord err})")
                      match ← drain 0 with
                      | some reason =>
                          closeSupervisor supervisor
                          sayA s!"S2C1a|assertion-failed|queued-messages-drain|{reason}"
                          pure 1
                      | none =>
                          let gate ← newGate
                          let pendingRecv ← Task.Async.spawn do
                            let push ← Task.Async.push
                            Task.Join.resolve gate.cell push ()
                            capture (AmqpLeanIn.Supervisor.receive supervisor)
                          let _ ← Task.Async.await gate
                          let deadline ← Task.Async.ofIO IO.monoNanosNow
                          let deadline := deadline + 5000000000
                          let (early?, pending2, timedOut) ←
                            awaitRecoveryOrArm hooks hc pendingRecv deadline
                          match early? with
                          | some (.error err) =>
                              let (stats?, _) ← probePeer hooks peer peerIn seen2
                              closeSupervisor supervisor
                              sayA s!"S2C1a|assertion-failed|pending-receive=expected=ok(S2:C1a:replacement)|observed=error({clientErrorWord err})|queued={capacity}|peer={stats?.getD "unavailable"}"
                              pure 1
                          | some (.ok received) =>
                              closeSupervisor supervisor
                              sayA s!"S2C1a|assertion-failed|pending-receive=expected=ok(replacement)|observed=delivered({sectionsText received.message.sections})"
                              pure 1
                          | none =>
                              if pending2 == 0 then do
                                closeSupervisor supervisor
                                sayA s!"S2C1a|setup-failed|no-recovery-timer-after-drain|timeout={timedOut}"
                                pure 2
                              else do
                                let base ← harnessNow hc
                                scheduleMarker hc 99
                                let _ ← advanceExternal hooks hc
                                let now99 ← harnessNow hc
                                let (stats99?, seen3) ← probePeer hooks peer peerIn seen2
                                let beforeStats := peerStats? stats99?
                                let _ ← advanceExternal hooks hc
                                let now100 ← harnessNow hc
                                let (after?, seen4) ← waitPeer hooks peer peerIn
                                  1 1 3000 seen3
                                let recvResult ← Task.Async.await pendingRecv
                                -- The replacement message has resolved through
                                -- the same handle; probe after it so the parsed
                                -- count is read once the parse has happened.
                                let (parsed?, _seen5) ← probePeer hooks peer peerIn seen4
                                let parsedStats := peerStats? parsed?
                                let absentBefore : Bool :=
                                  now99 == base + ms 99 &&
                                    (match beforeStats with
                                     | some s => s.conns == 1 && s.attempts == 1
                                     | none => false)
                                let deadlineReached : Bool :=
                                  now100 == base + ms 100
                                let replacementParsed : Bool :=
                                  deadlineReached && (match parsedStats with
                                     | some s => s.conns >= 2
                                     | none => false)
                                match recvResult with
                                | .error err =>
                                    closeSupervisor supervisor
                                    sayA s!"S2C1a|assertion-failed|pending-receive=expected=ok(replacement)|observed=error({clientErrorWord err})"
                                    pure 1
                                | .ok received =>
                                    if received.message.sections
                                        != [dataSection c1aReplacement] then do
                                      closeSupervisor supervisor
                                      sayA s!"S2C1a|assertion-failed|replacement-message|caller={sectionsText received.message.sections}|peer=data({hexOf c1aReplacement})"
                                      pure 1
                                    else if beforeStats.isNone then do
                                      closeSupervisor supervisor
                                      sayA s!"S2C1a|setup-failed|probe-after-the-99ms-marker|seen={showSeen seen3}"
                                      pure 2
                                    else if !absentBefore then do
                                      closeSupervisor supervisor
                                      sayA s!"S2C1a|assertion-failed|replacement-before-deadline|clock={now99}|expected={base + ms 99}|peer={beforeStats.map (fun s => s!"{s.conns}/{s.attempts}") |>.getD "none"}"
                                      pure 1
                                    else if !deadlineReached then do
                                      closeSupervisor supervisor
                                      sayA s!"S2C1a|assertion-failed|deadline|clock={now100}|expected={base + ms 100}"
                                      pure 1
                                    else if !replacementParsed then do
                                      closeSupervisor supervisor
                                      sayA s!"S2C1a|setup-failed|no-replacement-parsed-at-the-deadline|clock={now100}|probe={parsedStats.map (fun s => s!"{s.conns}/{s.attempts}") |>.getD "none"}|wait={after?.map (fun w => s!"{w.observed}/{w.conns}/{w.attempts}") |>.getD "none"}"
                                      pure 2
                                    else do
                                      sayA s!"S2C1a|ok|queued={capacity}|replacement-at={now100 - base}|message=data({hexOf c1aReplacement})"
                                      pure 0
                  | some reason =>
                      closeSupervisor supervisor
                      sayA s!"S2C1a|setup-failed|outstanding-failure-was-not-recorded|observed={reason}|drained=0"
                      pure 2
                  | none =>
                      closeSupervisor supervisor
                      sayA s!"S2C1a|setup-failed|outstanding-failure-was-not-recorded|timeout=true|drained=0"
                      pure 2

/-! ## S2C1b — a clean peer close remains terminal -/

private def c1bProgram (e : Exe) (hooks : Runtime.Hooks) (peer peerIn : IO.FS.Handle)
    (port : UInt16) (hc : Runtime.HarnessClock) : Task.Async UInt32 := do
  let options : AmqpLeanIn.Supervisor.Options :=
    { caFile := some caFile, clock := hc }
  match ← capture (AmqpLeanIn.Supervisor.connect "127.0.0.1" port options) with
  | .error err =>
      sayA s!"S2C1b|setup-failed|connect=error({clientErrorWord err})"
      pure 2
  | .ok supervisor =>
      let gate ← newGate
      let recvTask ← Task.Async.spawn do
        let push ← Task.Async.push
        Task.Join.resolve gate.cell push ()
        capture (AmqpLeanIn.Supervisor.receive supervisor)
      let _ ← Task.Async.await gate
      let deadline ← Task.Async.ofIO IO.monoNanosNow
      let deadline := deadline + 5000000000
      let (early?, pending, timedOut) ←
        awaitRecoveryOrArm hooks hc recvTask deadline
      let base ← harnessNow hc
      match early? with
      | some (.error err) =>
          if isTransport err then do
            closeSupervisor supervisor
            sayA s!"S2C1b|assertion-failed|receive=expected=error(closed)|observed=error({clientErrorWord err})"
            pure 1
          else if (match err with | .closed => true | _ => false) then do
            scheduleMarker hc closeRetryMarker
            let _ ← advanceExternal hooks hc
            let nowAfter ← harnessNow hc
            let (stats?, seen) ← probePeer hooks peer peerIn #[]
            let stats := peerStats? stats?
            let noReplacement : Bool :=
              nowAfter == base + ms closeRetryMarker &&
                (match stats with
                 | some s => s.conns == 1 && s.attempts == 1
                 | none => false)
            if stats.isNone then do
              closeSupervisor supervisor
              sayA s!"S2C1b|setup-failed|probe-after-the-marker|seen={showSeen seen}"
              pure 2
            else if noReplacement then do
              sayA s!"S2C1b|ok|receive=error(closed)|peer=only-initial-connection|clock={nowAfter}"
              pure 0
            else do
              closeSupervisor supervisor
              sayA s!"S2C1b|assertion-failed|closed-was-not-terminal|clock={nowAfter}|expected={base + ms closeRetryMarker}|peer={stats.map (fun s => s!"{s.conns}/{s.attempts}") |>.getD "none"}"
              pure 1
          else do
            closeSupervisor supervisor
            sayA s!"S2C1b|assertion-failed|receive=expected=error(closed)|observed=error({clientErrorWord err})"
            pure 1
      | some (.ok received) =>
          closeSupervisor supervisor
          sayA s!"S2C1b|assertion-failed|receive=expected=error(closed)|observed=delivered({sectionsText received.message.sections})"
          pure 1
      | none =>
          if pending == 0 then do
            closeSupervisor supervisor
            sayA s!"S2C1b|setup-failed|neither-terminal-result-nor-retry-timer|timeout={timedOut}"
            pure 2
          else do
            scheduleMarker hc closeRetryMarker
            let _ ← advanceExternal hooks hc
            let nowAfter ← harnessNow hc
            let (first?, seen) ← waitPeer hooks peer peerIn 1 1 2000 #[]
            let (parsed?, seen2) ←
              match first? with
              | some w =>
                  if w.conns >= 2 then pure (first?, seen)
                  else waitPeer hooks peer peerIn 2 1 3000 seen
              | none => pure (none, seen)
            closeSupervisor supervisor
            match parsed? with
            | some w =>
                if w.conns >= 2 then do
                  sayA s!"S2C1b|assertion-failed|receive=expected=error(closed)|observed=pending-recovery|clock={nowAfter}|peer={w.observed}/{w.conns}/{w.attempts}"
                  pure 1
                else do
                  sayA s!"S2C1b|setup-failed|replacement-attempt-not-parsed|clock={nowAfter}|peer={w.observed}/{w.conns}/{w.attempts}|seen={showSeen seen2}"
                  pure 2
            | none => do
                sayA s!"S2C1b|setup-failed|no-replacement-observed|clock={nowAfter}|seen={showSeen seen2}"
                pure 2

/-! ## S2C1c — a close after a clean peer close reports the retained teardown failure -/

private def c1cProgram (e : Exe) (hooks : Runtime.Hooks) (peer peerIn : IO.FS.Handle)
    (port : UInt16) (hc : Runtime.HarnessClock) : Task.Async UInt32 := do
  let options : AmqpLeanIn.Supervisor.Options :=
    { caFile := some caFile, clock := hc }
  match ← capture (AmqpLeanIn.Supervisor.connect "127.0.0.1" port options) with
  | .error err =>
      sayA s!"S2C1c|setup-failed|connect=error({clientErrorWord err})"
      pure 2
  | .ok supervisor =>
      let gate ← newGate
      let recvTask ← Task.Async.spawn do
        let push ← Task.Async.push
        Task.Join.resolve gate.cell push ()
        capture (AmqpLeanIn.Supervisor.receive supervisor)
      let _ ← Task.Async.await gate
      let deadline ← Task.Async.ofIO IO.monoNanosNow
      let deadline := deadline + 5000000000
      let (early?, pending, timedOut) ←
        awaitRecoveryOrArm hooks hc recvTask deadline
      let base ← harnessNow hc
      match early? with
      | some (.error err) =>
          if (match err with | .closed => true | _ => false) then do
            -- The receive side held: the clean close stayed terminal. Advance
            -- past the first retry interval and prove no replacement appeared.
            scheduleMarker hc closeRetryMarker
            let _ ← advanceExternal hooks hc
            let nowAfter ← harnessNow hc
            let (stats?, seen) ← probePeer hooks peer peerIn #[]
            let stats := peerStats? stats?
            let noReplacement : Bool :=
              nowAfter == base + ms closeRetryMarker &&
                (match stats with
                 | some s => s.conns == 1 && s.attempts == 1
                 | none => false)
            if stats.isNone then do
              closeSupervisor supervisor
              sayA s!"S2C1c|setup-failed|probe-after-the-marker|seen={showSeen seen}"
              pure 2
            else if !noReplacement then do
              closeSupervisor supervisor
              sayA s!"S2C1c|assertion-failed|receive=expected=error(closed)|observed=pending-recovery|clock={nowAfter}|expected={base + ms closeRetryMarker}|peer={stats.map (fun s => s!"{s.conns}/{s.attempts}") |>.getD "none"}"
              pure 1
            else
              -- The public close after the terminal receive must report the
              -- retained teardown failure, not the ledger the close reached.
              match ← capture (AmqpLeanIn.Supervisor.close supervisor) with
              | .error (.transport (.tls (.io _))) =>
                  sayA s!"S2C1c|ok|receive=error(closed)|peer=only-initial-connection|clock={nowAfter}|close=error(transport(tls(io)))"
                  pure 0
              | .error err =>
                  sayA s!"S2C1c|assertion-failed|close=expected=error(transport(tls(io)))|observed=error({clientErrorWord err})"
                  pure 1
              | .ok accounting =>
                  sayA s!"S2C1c|assertion-failed|close=expected=error(transport(tls(io)))|observed=accounting({accountingText accounting})"
                  pure 1
          else do
            closeSupervisor supervisor
            sayA s!"S2C1c|assertion-failed|receive=expected=error(closed)|observed=error({clientErrorWord err})"
            pure 1
      | some (.ok received) =>
          closeSupervisor supervisor
          sayA s!"S2C1c|assertion-failed|receive=expected=error(closed)|observed=delivered({sectionsText received.message.sections})"
          pure 1
      | none =>
          if pending == 0 then do
            closeSupervisor supervisor
            sayA s!"S2C1c|setup-failed|neither-terminal-result-nor-retry-timer|timeout={timedOut}"
            pure 2
          else do
            closeSupervisor supervisor
            sayA s!"S2C1c|assertion-failed|receive=expected=error(closed)|observed=pending-recovery|arm={pending}"
            pure 1

/-! ## S2C2a — consecutive transient failures use the capped schedule -/

private def c2aProgram (e : Exe) (hooks : Runtime.Hooks) (peer peerIn : IO.FS.Handle)
    (port : UInt16) (hc : Runtime.HarnessClock) : Task.Async UInt32 := do
  let options : AmqpLeanIn.Supervisor.Options :=
    { caFile := some caFile, clock := hc }
  match ← capture (AmqpLeanIn.Supervisor.connect "127.0.0.1" port options) with
  | .error err =>
      sayA s!"S2C2a|setup-failed|connect=error({clientErrorWord err})"
      pure 2
  | .ok supervisor =>
      let gate ← newGate
      let recvTask ← Task.Async.spawn do
        let push ← Task.Async.push
        Task.Join.resolve gate.cell push ()
        capture (AmqpLeanIn.Supervisor.receive supervisor)
      let _ ← Task.Async.await gate
      let (reset?, seen0) ← peerCommand hooks peer peerIn "RESET" "RESET_DONE" 60 #[]
      match reset? with
      | none =>
          closeSupervisor supervisor
          sayA s!"S2C2a|setup-failed|peer-did-not-reset|seen={showSeen seen0}"
          pure 2
      | some _ =>
          let delays : List Nat := [100, 200, 400, 800, 1000, 1000]
          let rec steps (delays : List Nat) (attempts conns : Nat)
              (seen : Array String) : Task.Async UInt32 := do
            match delays with
            | [] =>
                match ← Task.Async.await recvTask with
                | .error err =>
                    sayA s!"S2C2a|assertion-failed|receive=expected=ok(recovered)|observed=error({clientErrorWord err})"
                    pure 1
                | .ok received =>
                    if received.message.sections != [dataSection c2aRecovered] then
                      sayA s!"S2C2a|assertion-failed|recovered-message|caller={sectionsText received.message.sections}|peer=data({hexOf c2aRecovered})"
                      pure 1
                    else do
                      sayA s!"S2C2a|ok|delays=100,200,400,800,1000,1000|attempts={attempts}|conns={conns}"
                      pure 0
            | delay :: rest =>
                let deadline ← Task.Async.ofIO IO.monoNanosNow
                let deadline := deadline + 5000000000
                let (armed, _) ← awaitPending hooks hc deadline
                if !armed then do
                  closeSupervisor supervisor
                  sayA s!"S2C2a|setup-failed|no-retry-timer-before-delay|delay={delay}"
                  pure 2
                else do
                  let base ← harnessNow hc
                  scheduleMarker hc (delay - 1)
                  let _ ← advanceExternal hooks hc
                  let before ← harnessNow hc
                  let (stats?, seen1) ← probePeer hooks peer peerIn seen
                  let lowStats := peerStats? stats?
                  let _ ← advanceExternal hooks hc
                  let atDeadline ← harnessNow hc
                  let noEarly : Bool :=
                    before == base + ms (delay - 1) &&
                      (match lowStats with
                       | some s => s.conns == conns && s.attempts == attempts
                       | none => false)
                  let clockReached : Bool := atDeadline == base + ms delay
                  if lowStats.isNone then do
                    closeSupervisor supervisor
                    sayA s!"S2C2a|setup-failed|probe-after-the-marker|delay={delay}|seen={showSeen seen1}"
                    pure 2
                  else if !noEarly then do
                    closeSupervisor supervisor
                    sayA s!"S2C2a|assertion-failed|attempt-before-deadline|delay={delay}|clock={before}|expected={base + ms (delay - 1)}|peer={lowStats.map (fun s => s!"{s.conns}/{s.attempts}") |>.getD "none"}"
                    pure 1
                  else if !clockReached then do
                    closeSupervisor supervisor
                    sayA s!"S2C2a|assertion-failed|deadline|delay={delay}|clock={atDeadline}|expected={base + ms delay}"
                    pure 1
                  else do
                    let (high?, seen2) ← waitPeer hooks peer peerIn attempts conns 3000 seen1
                    let attemptSeen : Bool :=
                      match high? with
                      | some w => w.observed != "timeout" && w.attempts > attempts
                      | none => false
                    if !attemptSeen then do
                      closeSupervisor supervisor
                      sayA s!"S2C2a|setup-failed|no-attempt-at-the-deadline|delay={delay}|clock={atDeadline}|peer={high?.map (fun w => s!"{w.observed}/{w.conns}/{w.attempts}") |>.getD "none"}"
                      pure 2
                    else
                      let nextAttempts :=
                        match high? with
                        | some w => w.attempts
                        | none => attempts
                      let nextConns :=
                        match high? with
                        | some w => w.conns
                        | none => conns
                      steps rest nextAttempts nextConns seen2
          steps delays 1 1 seen0

/-! ## S2C2b — a refused authentication on a replacement is terminal -/

private def isAuthentication : AmqpLeanIn.Client.Error → Bool
  | .authentication _ _ => true
  | _ => false

/-- The static policy pair the scenario's focused command supplies. Both values
are synthetic, process-local, and never a live account identifier. -/
private def policyNameVariable : String := "AMQP_LEANIN_POLICY_NAME"
private def policyKeyVariable : String := "AMQP_LEANIN_POLICY_KEY"

private def c2bProgram (e : Exe) (hooks : Runtime.Hooks) (peer peerIn : IO.FS.Handle)
    (port : UInt16) (hc : Runtime.HarnessClock) : Task.Async UInt32 := do
  let name? ← Task.Async.ofIO (IO.getEnv policyNameVariable)
  let key? ← Task.Async.ofIO (IO.getEnv policyKeyVariable)
  match name?, key? with
  | some name, some key =>
      if name.isEmpty || key.isEmpty then do
        sayA "S2C2b|setup-failed|static-synthetic-policy-pair-incomplete"
        pure 2
      else do
        let options : AmqpLeanIn.Supervisor.Options :=
          { caFile := some caFile, clock := hc }
        match ← capture (AmqpLeanIn.Supervisor.connect "127.0.0.1" port options) with
        | .error err =>
            sayA s!"S2C2b|setup-failed|initial-connect=error({clientErrorWord err})"
            pure 2
        | .ok supervisor =>
            let gate ← newGate
            let recvTask ← Task.Async.spawn do
              let push ← Task.Async.push
              Task.Join.resolve gate.cell push ()
              capture (AmqpLeanIn.Supervisor.receive supervisor)
            let _ ← Task.Async.await gate
            let (reset?, seen0) ← peerCommand hooks peer peerIn
              "RESET" "RESET_DONE" 60 #[]
            match reset? with
            | none =>
                closeSupervisor supervisor
                sayA s!"S2C2b|setup-failed|peer-did-not-reset|seen={showSeen seen0}"
                pure 2
            | some _ =>
                let armDeadline ← Task.Async.ofIO IO.monoNanosNow
                let (armed, _) ← awaitPending hooks hc
                  (armDeadline + 5000000000)
                if !armed then do
                  closeSupervisor supervisor
                  sayA "S2C2b|setup-failed|no-retry-timer-was-armed"
                  pure 2
                else do
                  let base ← harnessNow hc
                  scheduleMarker hc 99
                  let _ ← advanceExternal hooks hc
                  let now99 ← harnessNow hc
                  let (stats99?, seen1) ← probePeer hooks peer peerIn seen0
                  let beforeStats := peerStats? stats99?
                  let _ ← advanceExternal hooks hc
                  let now100 ← harnessNow hc
                  let (high?, seen2) ← waitPeer hooks peer peerIn 1 1 3000 seen1
                  let noEarly : Bool :=
                    now99 == base + ms 99 &&
                      (match beforeStats with
                       | some s => s.conns == 1 && s.attempts == 1
                       | none => false)
                  let replacementAttempted : Bool :=
                    now100 == base + ms 100 &&
                      (match high? with
                       | some w => w.observed != "timeout" && w.attempts == 2
                       | none => false)
                  let (refused?, seen3) ← awaitPeerLine hooks peer
                    "AUTH_REFUSED" 80 seen2
                  match refused? with
                  | none =>
                      closeSupervisor supervisor
                      sayA s!"S2C2b|setup-failed|peer-did-not-refuse-the-replacement|no-early={noEarly}|attempted={replacementAttempted}|seen={showSeen seen3}"
                      pure 2
                  | some _ =>
                      -- The replacement's refusal is either terminal (the
                      -- contract) or retried and delivered by a transient-classifying
                      -- implementation.
                      let rec awaitOutcome (fuel : Nat) :
                          Task.Async (Option (Except AmqpLeanIn.Client.Error
                            AmqpLeanIn.Client.Received) × Nat) := do
                        match fuel with
                        | 0 => pure (none, 0)
                        | fuel + 1 =>
                            match ← taskValue? recvTask with
                            | some result => pure (some result, ← harnessPending hc)
                            | none =>
                                let pending ← harnessPending hc
                                if pending > 0 then pure (none, pending)
                                else do waitTurn hooks; awaitOutcome fuel
                      let (outcome?, pending) ← awaitOutcome 400000
                      match outcome? with
                      | some (.error err) =>
                          if isAuthentication err then do
                            if beforeStats.isNone then do
                              closeSupervisor supervisor
                              sayA s!"S2C2b|setup-failed|probe-after-the-99ms-marker|seen={showSeen seen1}"
                              pure 2
                            else if !noEarly then do
                              closeSupervisor supervisor
                              sayA s!"S2C2b|setup-failed|replacement-not-gated-by-the-first-deadline|clock={now99}|expected={base + ms 99}"
                              pure 2
                            else if !replacementAttempted then do
                              closeSupervisor supervisor
                              sayA s!"S2C2b|setup-failed|no-replacement-attempt-at-the-deadline|clock={now100}|expected={base + ms 100}"
                              pure 2
                            else do
                              let (stats?, seen4) ← probePeer hooks peer peerIn seen3
                              let stats := peerStats? stats?
                              let noThird : Bool :=
                                match stats with
                                | some s => s.attempts == 2 && s.conns == 1
                                | none => false
                              closeSupervisor supervisor
                              if stats.isNone then do
                                sayA s!"S2C2b|setup-failed|probe-after-the-refusal|seen={showSeen seen4}"
                                pure 2
                              else if noThird then do
                                sayA s!"S2C2b|ok|initial=PLAIN-accepted|replacement=refused|clock={now100 - base}"
                                pure 0
                              else do
                                sayA s!"S2C2b|assertion-failed|refused-replacement-was-retried|peer={stats.map (fun s => s!"{s.conns}/{s.attempts}") |>.getD "none"}"
                                pure 1
                          else do
                            closeSupervisor supervisor
                            sayA s!"S2C2b|assertion-failed|receive=expected=error(authentication(PLAIN,auth))|observed=error({clientErrorWord err})"
                            pure 1
                      | some (.ok received) =>
                          closeSupervisor supervisor
                          sayA s!"S2C2b|assertion-failed|receive=expected=error(authentication(PLAIN,auth))|observed=delivered({sectionsText received.message.sections})"
                          pure 1
                      | none =>
                          if pending == 0 then do
                            closeSupervisor supervisor
                            sayA "S2C2b|setup-failed|neither-terminal-result-nor-retry-timer"
                            pure 2
                          else do
                            -- A transient classification arms the next delay; let
                            -- it reach a parsed session and a delivered message.
                            let _ ← advanceExternal hooks hc
                            let (third?, seen4) ← waitPeer hooks peer peerIn
                              2 1 4000 seen3
                            let (final?, finalTimedOut) ← awaitTaskWithin hooks
                              recvTask
                              ((← Task.Async.ofIO IO.monoNanosNow) + 5000000000)
                            closeSupervisor supervisor
                            match final? with
                            | some (.ok received) =>
                                sayA s!"S2C2b|assertion-failed|receive=expected=error(authentication(PLAIN,auth))|observed=delivered({sectionsText received.message.sections})|third={third?.map (fun w => s!"{w.observed}/{w.conns}/{w.attempts}") |>.getD "none"}"
                                pure 1
                            | some (.error err) =>
                                sayA s!"S2C2b|assertion-failed|receive=expected=error(authentication(PLAIN,auth))|observed=error({clientErrorWord err})"
                                pure 1
                            | none =>
                                sayA s!"S2C2b|setup-failed|retried-attempt-did-not-deliver|timeout={finalTimedOut}|seen={showSeen seen4}"
                                pure 2

  | _, _ =>
      sayA s!"S2C2b|setup-failed|static-synthetic-policy-pair-not-supplied|name={name?.isSome}|key={key?.isSome}"
      pure 2

/-! ## S2C2c — an incomplete policy pair is refused before AMQP -/

/-- Whether the process environment is exactly the incomplete pair this
scenario's focused command supplies: one non-empty variable present and the
other absent. Any other shape is a setup failure, because the assertion is
about this exact configuration. -/
private def incompletePolicyPair (name? key? : Option String) : Bool :=
  match name?, key? with
  | some name, none => !name.isEmpty
  | none, some key => !key.isEmpty
  | _, _ => false

private def c2cProgram (_e : Exe) (hooks : Runtime.Hooks)
    (peer peerIn : IO.FS.Handle) (port : UInt16) (hc : Runtime.HarnessClock) :
    Task.Async UInt32 := do
  let name? ← Task.Async.ofIO (IO.getEnv policyNameVariable)
  let key? ← Task.Async.ofIO (IO.getEnv policyKeyVariable)
  if !incompletePolicyPair name? key? then do
    sayA s!"S2C2c|setup-failed|incomplete-policy-pair-not-supplied|name={name?.isSome}|key={key?.isSome}"
    pure 2
  else do
    let options : AmqpLeanIn.Supervisor.Options :=
      { caFile := some caFile, clock := hc }
    match ← capture (AmqpLeanIn.Supervisor.connect "127.0.0.1" port options) with
    | .error err =>
        if (match err with | .config => true | _ => false) then do
          let (tls?, seen1) ← awaitPeerLine hooks peer "TLS_CLOSED " 80 #[]
          match tls? with
          | none =>
              sayA s!"S2C2c|setup-failed|peer-did-not-report-the-configuration-tls-close|seen={showSeen seen1}"
              pure 2
          | some _ =>
              let (before?, seen2) ← probePeer hooks peer peerIn seen1
              let base ← harnessNow hc
              scheduleMarker hc 101
              let _ ← advanceExternal hooks hc
              let afterClock ← harnessNow hc
              let (after?, seen3) ← probePeer hooks peer peerIn seen2
              let beforeConns := before?.bind (fieldNat "conns") |>.getD 999
              let beforeAttempts := before?.bind (fieldNat "attempts") |>.getD 999
              let afterConns := after?.bind (fieldNat "conns") |>.getD 999
              let afterAttempts := after?.bind (fieldNat "attempts") |>.getD 999
              let parsedNothing := beforeConns == 0 && afterConns == 0
              let singleTlsAttempt := beforeAttempts == 1 && afterAttempts == 1
              let clockUnchangedByRefusal := afterClock == base + ms 101
              if parsedNothing && singleTlsAttempt && clockUnchangedByRefusal then do
                sayA s!"S2C2c|ok|connect=error(config)|parsed-connections=0|tls-attempts=1|clock={afterClock - base}"
                pure 0
              else do
                sayA s!"S2C2c|assertion-failed|config-refusal|parsed={beforeConns},{afterConns}|attempts={beforeAttempts},{afterAttempts}|clock={afterClock}|expected-conns=0|expected-attempts=1|seen={showSeen seen3}"
                pure 1
        else do
          sayA s!"S2C2c|assertion-failed|connect=expected=error(config)|observed=error({clientErrorWord err})"
          pure 1
    | .ok supervisor =>
        closeSupervisor supervisor
        sayA "S2C2c|assertion-failed|connect=expected=error(config)|observed=ok(client)"
        pure 1

/-! ## S2C2d — a failed public send does not start recovery -/

private def c2dProgram (e : Exe) (hooks : Runtime.Hooks) (peer peerIn : IO.FS.Handle)
    (port : UInt16) (hc : Runtime.HarnessClock) : Task.Async UInt32 := do
  let options : AmqpLeanIn.Supervisor.Options :=
    { caFile := some caFile, clock := hc }
  match ← capture (AmqpLeanIn.Supervisor.connect "127.0.0.1" port options) with
  | .error err =>
      sayA s!"S2C2d|setup-failed|connect=error({clientErrorWord err})"
      pure 2
  | .ok supervisor =>
      let gate ← newGate
      let firstSend ← Task.Async.spawn do
        let push ← Task.Async.push
        Task.Join.resolve gate.cell push ()
        capture (AmqpLeanIn.Supervisor.send supervisor (dataMessage c2dBlocked))
      let _ ← Task.Async.await gate
      -- A scheduler flush, not a clock: the public send either returns the
      -- refusal or parks with a retry timer armed.
      let rec awaitFirst (fuel : Nat) :
          Task.Async (Option (Except AmqpLeanIn.Client.Error Nat) × Bool) := do
        match fuel with
        | 0 => pure (none, false)
        | fuel + 1 =>
          match ← taskValue? firstSend with
          | some result => pure (some result, false)
          | none =>
              let pending ← harnessPending hc
              if pending > 0 then pure (none, true)
              else do waitTurn hooks; awaitFirst fuel
      let (result?, recoveryArmed) ← awaitFirst 5000
      match result? with
      | some (.ok id) =>
          closeSupervisor supervisor
          sayA s!"S2C2d|assertion-failed|first-send=expected=error(protocol(illegal-state,limit))|observed=ok({id})"
          pure 1
      | some (.error err) =>
          if !isLimitRefusal err then do
            closeSupervisor supervisor
            sayA s!"S2C2d|assertion-failed|first-send=expected=error(protocol(illegal-state,limit))|observed=error({clientErrorWord err})"
            pure 1
          else do
            let base ← harnessNow hc
            scheduleMarker hc 99
            let _ ← advanceExternal hooks hc
            let now99 ← harnessNow hc
            let (stats99?, seen1) ← probePeer hooks peer peerIn #[]
            let beforeStats := peerStats? stats99?
            scheduleMarker hc 1
            let _ ← advanceExternal hooks hc
            let now100 ← harnessNow hc
            let (stats100?, seen2) ← probePeer hooks peer peerIn seen1
            let afterStats := peerStats? stats100?
            let sameSession : Bool :=
              now99 == base + ms 99 && now100 == base + ms 100 &&
                (match beforeStats with
                 | some s => s.conns == 1 && s.attempts == 1
                 | none => false) &&
                (match afterStats with
                 | some s => s.conns == 1 && s.attempts == 1
                 | none => false)
            if beforeStats.isNone || afterStats.isNone then do
              closeSupervisor supervisor
              sayA s!"S2C2d|setup-failed|probe-after-a-marker|seen={showSeen seen2}"
              pure 2
            else if !sameSession then do
              closeSupervisor supervisor
              sayA s!"S2C2d|assertion-failed|failed-send-started-recovery|clock={now99},{now100}|peer={afterStats.map (fun s => s!"{s.conns}/{s.attempts}") |>.getD "none"}"
              pure 1
            else do
              let (reopen?, seen3) ← peerCommand hooks peer peerIn
                "REOPEN" "REOPEN_SENT " 60 seen2
              match reopen? with
              | none =>
                  closeSupervisor supervisor
                  sayA s!"S2C2d|setup-failed|peer-did-not-reopen|seen={showSeen seen3}"
                  pure 2
              | some _ =>
                  let barrierResult ← capture
                    (AmqpLeanIn.Supervisor.receive supervisor)
                  match barrierResult with
                  | .error err =>
                      closeSupervisor supervisor
                      sayA s!"S2C2d|setup-failed|barrier=error({clientErrorWord err})"
                      pure 2
                  | .ok barrier =>
                      if barrier.message.sections != [dataSection c2dBarrier] then do
                        closeSupervisor supervisor
                        sayA s!"S2C2d|setup-failed|barrier={sectionsText barrier.message.sections}"
                        pure 2
                      else do
                        let sendResult ← capture
                          (AmqpLeanIn.Supervisor.send supervisor
                            (dataMessage c2dSecond))
                        match sendResult with
                        | .error err =>
                            closeSupervisor supervisor
                            sayA s!"S2C2d|assertion-failed|second-send|observed=error({clientErrorWord err})"
                            pure 1
                        | .ok sentId =>
                          let (outbound?, seen4) ← awaitPeerLine hooks peer "OUTBOUND " 60 seen3
                          closeSupervisor supervisor
                          match outbound? with
                          | none =>
                              sayA s!"S2C2d|assertion-failed|peer-did-not-report-second-send|seen={showSeen seen4}"
                              pure 1
                          | some line =>
                              match lineFields line with
                              | _ :: id :: _tag :: format :: data :: others :: _ =>
                                  match id.toNat? with
                                  | none =>
                                      sayA s!"S2C2d|assertion-failed|peer-delivery-id-unparsable|line={line}"
                                      pure 1
                                  | some peerId =>
                                      if peerId != sentId then do
                                        sayA s!"S2C2d|assertion-failed|delivery-id|peer={peerId}|caller={sentId}"
                                        pure 1
                                      else if format != "0" then do
                                        sayA s!"S2C2d|assertion-failed|message-format|peer={format}|expected=0"
                                        pure 1
                                      else if data != hexOf c2dSecond then do
                                        sayA s!"S2C2d|assertion-failed|message|peer={data}|caller={hexOf c2dSecond}"
                                        pure 1
                                      else if others != "0" then do
                                        sayA s!"S2C2d|assertion-failed|message-shape|peer-other-sections={others}|expected=0"
                                        pure 1
                                      else do
                                        sayA s!"S2C2d|ok|first=error(protocol(illegal-state,limit))|second={peerId}"
                                        pure 0
                              | _ =>
                                  sayA s!"S2C2d|assertion-failed|peer-line-shape|line={line}"
                                  pure 1
      | none =>
          if !recoveryArmed then do
            closeSupervisor supervisor
            sayA "S2C2d|setup-failed|first-send-neither-returned-nor-armed-a-retry"
            pure 2
          else do
            -- The send is parked with a retry timer armed: the failure was
            -- routed through recovery. The virtual deadline is the decisive
            -- instant; the peer's parsed replacement is the affirmative event.
            let base ← harnessNow hc
            let _ ← advanceExternal hooks hc
            let nowAfter ← harnessNow hc
            let (first?, seen0) ← waitPeer hooks peer peerIn 1 1 2000 #[]
            let (after?, seen1) ←
              match first? with
              | some w =>
                  if w.conns >= 2 then pure (first?, seen0)
                  else waitPeer hooks peer peerIn 2 1 3000 seen0
              | none => pure (none, seen0)
            let replacementParsed : Bool :=
              nowAfter == base + ms 100 &&
                (match after? with
                 | some w => w.observed != "timeout" && w.conns >= 2
                 | none => false)
            closeSupervisor supervisor
            if !replacementParsed then do
              sayA s!"S2C2d|setup-failed|no-parsed-replacement-after-the-retry|clock={nowAfter}|expected={base + ms 100}|peer={after?.map (fun w => s!"{w.observed}/{w.conns}/{w.attempts}") |>.getD "none"}"
              pure 2
            else do
              sayA s!"S2C2d|assertion-failed|first-send=expected=error(protocol(illegal-state,limit))|observed=pending-recovery|timer=true|clock={nowAfter - base}|peer={after?.map (fun w => s!"{w.observed}/{w.conns}/{w.attempts}") |>.getD "none"}"
              pure 1

/-! ## S2C2e — closing a pending retry retires its timer -/

private def c2eProgram (e : Exe) (hooks : Runtime.Hooks) (peer peerIn : IO.FS.Handle)
    (port : UInt16) (hc : Runtime.HarnessClock) : Task.Async UInt32 := do
  let options : AmqpLeanIn.Supervisor.Options :=
    { caFile := some caFile, clock := hc }
  match ← capture (AmqpLeanIn.Supervisor.connect "127.0.0.1" port options) with
  | .error err =>
      sayA s!"S2C2e|setup-failed|connect=error({clientErrorWord err})"
      pure 2
  | .ok supervisor =>
      let gate ← newGate
      let recvTask ← Task.Async.spawn do
        let push ← Task.Async.push
        Task.Join.resolve gate.cell push ()
        capture (AmqpLeanIn.Supervisor.receive supervisor)
      let _ ← Task.Async.await gate
      let (reset?, seen0) ← peerCommand hooks peer peerIn "RESET" "RESET_DONE" 60 #[]
      match reset? with
      | none =>
          closeSupervisor supervisor
          sayA s!"S2C2e|setup-failed|peer-did-not-reset|seen={showSeen seen0}"
          pure 2
      | some _ =>
          let armDeadline ← Task.Async.ofIO IO.monoNanosNow
          let (armed, _) ← awaitPending hooks hc (armDeadline + 5000000000)
          if !armed then do
            closeSupervisor supervisor
            sayA "S2C2e|setup-failed|no-retry-timer-was-armed"
            pure 2
          else do
            let now0 ← harnessNow hc
            let closeTask ← Task.Async.spawn
              (capture (AmqpLeanIn.Supervisor.close supervisor))
            -- A scheduler flush, not a clock: the close retires the pending
            -- timer with the virtual instant unchanged.
            let rec settleRetired (fuel : Nat) : Task.Async Bool := do
              let pending ← harnessPending hc
              if pending == 0 then pure true
              else match ← taskValue? closeTask with
                | some _ => pure true
                | none =>
                    match fuel with
                    | 0 => pure false
                    | fuel + 1 => do settleTurn; settleRetired fuel
            let retired ← settleRetired 200000
            if retired then do
              let (closed?, closeTimedOut) ←
                awaitTaskWithin hooks closeTask
                  ((← Task.Async.ofIO IO.monoNanosNow) + 5000000000)
              let nowAfter ← harnessNow hc
              let pending ← harnessPending hc
              let completedBeforeDeadline : Bool :=
                nowAfter == now0 && pending == 0
              scheduleMarker hc closeRetryMarker
              let _ ← advanceExternal hooks hc
              let afterMarker ← harnessNow hc
              let (stats?, seen1) ← probePeer hooks peer peerIn seen0
              let statsValue := peerStats? stats?
              let noLaterConnection : Bool :=
                afterMarker == nowAfter + ms closeRetryMarker &&
                  (match statsValue with
                   | some s => s.conns == 1 && s.attempts == 1
                   | none => false)
              let cleanupDeadline ← Task.Async.ofIO IO.monoNanosNow
              let _ ← awaitTaskWithin hooks recvTask (cleanupDeadline + 5000000000)
              if closeTimedOut then do
                sayA "S2C2e|setup-failed|close-result-not-observable"
                pure 2
              else if !completedBeforeDeadline then do
                sayA s!"S2C2e|assertion-failed|close=expected=completed-with-virtual-time-unchanged|clock={nowAfter - now0}|pending-timers={pending}"
                pure 1
              else if stats?.isNone then do
                sayA s!"S2C2e|setup-failed|probe-after-the-marker|seen={showSeen seen1}"
                pure 2
              else if !noLaterConnection then do
                sayA s!"S2C2e|assertion-failed|canceled-retry-started-a-connection|clock={afterMarker}|peer={statsValue.map (fun s => s!"{s.conns}/{s.attempts}") |>.getD "none"}"
                pure 1
              else match closed? with
              | some (.ok _) =>
                  sayA s!"S2C2e|ok|close-before-deadline=true|pending=1->0|clock={nowAfter - now0}"
                  pure 0
              | some (.error err) =>
                  sayA s!"S2C2e|assertion-failed|close=ok|observed=error({clientErrorWord err})"
                  pure 1
              | none =>
                  sayA "S2C2e|setup-failed|close-result-missing"
                  pure 2
            else do
              -- The retry timer was not retired within the scheduler flush.
              -- The virtual 1 ms marker, before the 100 ms deadline, is the
              -- decisive instant.
              scheduleMarker hc 1
              let _ ← advanceExternal hooks hc
              let now1 ← harnessNow hc
              let pending ← harnessPending hc
              -- Cleanup: reach the retry deadline so the root can finalize.
              let _ ← advanceExternal hooks hc
              let cleanupDeadline ← Task.Async.ofIO IO.monoNanosNow
              let _ ← awaitTaskWithin hooks closeTask (cleanupDeadline + 5000000000)
              let _ ← awaitTaskWithin hooks recvTask (cleanupDeadline + 5000000000)
              if now1 == now0 + ms 1 && pending == 1 then do
                sayA s!"S2C2e|assertion-failed|close=expected=completed-before-deadline|observed=pending|clock={now1 - now0}|pending-timers={pending}"
                pure 1
              else do
                sayA s!"S2C2e|setup-failed|close-state-not-observable-at-the-virtual-marker|clock={now1}|pending={pending}"
                pure 2

/-! ## S2C3 — both links reattach on the replacement connection -/

private def c3Program (e : Exe) (hooks : Runtime.Hooks) (peer peerIn : IO.FS.Handle)
    (port : UInt16) (hc : Runtime.HarnessClock) : Task.Async UInt32 := do
  let options : AmqpLeanIn.Supervisor.Options :=
    { caFile := some caFile, clock := hc }
  match ← capture (AmqpLeanIn.Supervisor.connect "127.0.0.1" port options) with
  | .error err =>
      sayA s!"S2C3|setup-failed|connect=error({clientErrorWord err})"
      pure 2
  | .ok supervisor =>
      let (initial?, seen0) ← awaitPeerLine hooks peer "CONNECT 1" 80 #[]
      match initial? with
      | none =>
          closeSupervisor supervisor
          sayA s!"S2C3|setup-failed|peer-did-not-parse-the-initial-session|seen={showSeen seen0}"
          pure 2
      | some _ =>
          if !attachSessionOk seen0 then do
            closeSupervisor supervisor
            sayA s!"S2C3|assertion-failed|initial-attaches=send:False,receive:True|observed={attachText seen0}"
            pure 1
          else do
            let gate ← newGate
            let recvTask ← Task.Async.spawn do
              let push ← Task.Async.push
              Task.Join.resolve gate.cell push ()
              capture (AmqpLeanIn.Supervisor.receive supervisor)
            let _ ← Task.Async.await gate
            let (reset?, seen1) ← peerCommand hooks peer peerIn
              "RESET" "RESET_DONE" 60 seen0
            match reset? with
            | none =>
                closeSupervisor supervisor
                sayA s!"S2C3|setup-failed|peer-did-not-reset|seen={showSeen seen1}"
                pure 2
            | some _ =>
                let armDeadline ← Task.Async.ofIO IO.monoNanosNow
                let (armed, _) ← awaitPending hooks hc (armDeadline + 5000000000)
                if !armed then do
                  closeSupervisor supervisor
                  sayA "S2C3|setup-failed|no-retry-timer-was-armed"
                  pure 2
                else do
                  let base ← harnessNow hc
                  scheduleMarker hc 99
                  let _ ← advanceExternal hooks hc
                  let now99 ← harnessNow hc
                  let (stats99?, seen2) ← probePeer hooks peer peerIn seen1
                  let beforeStats := peerStats? stats99?
                  let _ ← advanceExternal hooks hc
                  let now100 ← harnessNow hc
                  let lineDeadline ← Task.Async.ofIO IO.monoNanosNow
                  let lineTask ← Task.Async.spawn
                    (awaitPeerLine hooks peer "CONNECT 2" 80 seen2)
                  let (conn2?, _) ← awaitTaskWithin hooks lineTask
                    (lineDeadline + 5000000000)
                  match conn2? with
                  | none =>
                      closeSupervisor supervisor
                      sayA "S2C3|setup-failed|no-parsed-replacement-session"
                      pure 2
                  | some (none, seen3) =>
                      closeSupervisor supervisor
                      sayA s!"S2C3|setup-failed|peer-stopped-before-the-replacement|seen={showSeen seen3}"
                      pure 2
                  | some (some _, seen3) =>
                      let replacementLines := linesAfterFirst "CONNECT 1" seen3
                      if !attachSessionOk replacementLines then do
                        closeSupervisor supervisor
                        sayA s!"S2C3|assertion-failed|replacement-attaches=send:False,receive:True|observed={attachText replacementLines}"
                        pure 1
                      else do
                        let recvDeadline ← Task.Async.ofIO IO.monoNanosNow
                        let (recvResult?, recvTimedOut) ← awaitTaskWithin hooks recvTask
                          (recvDeadline + 5000000000)
                        let absentBefore : Bool :=
                          now99 == base + ms 99 &&
                            (match beforeStats with
                             | some s => s.conns == 1 && s.attempts == 1
                             | none => false)
                        let deadlineReached : Bool := now100 == base + ms 100
                        if beforeStats.isNone then do
                          closeSupervisor supervisor
                          sayA s!"S2C3|setup-failed|probe-after-the-99ms-marker|seen={showSeen seen2}"
                          pure 2
                        else if !absentBefore then do
                          closeSupervisor supervisor
                          sayA s!"S2C3|assertion-failed|replacement-before-deadline|clock={now99}|expected={base + ms 99}|peer={beforeStats.map (fun s => s!"{s.conns}/{s.attempts}") |>.getD "none"}"
                          pure 1
                        else if !deadlineReached then do
                          closeSupervisor supervisor
                          sayA s!"S2C3|assertion-failed|deadline|clock={now100}|expected={base + ms 100}"
                          pure 1
                        else match recvResult? with
                        | none =>
                            closeSupervisor supervisor
                            sayA s!"S2C3|setup-failed|replacement-receive-not-observable|timeout={recvTimedOut}"
                            pure 2
                        | some (.error err) =>
                            closeSupervisor supervisor
                            sayA s!"S2C3|assertion-failed|receive=expected=ok(S2:C3:replacement)|observed=error({clientErrorWord err})"
                            pure 1
                        | some (.ok received) =>
                            if received.message.sections != [dataSection c3Replacement] then do
                              closeSupervisor supervisor
                              sayA s!"S2C3|assertion-failed|replacement-message|caller={sectionsText received.message.sections}|peer=data({hexOf c3Replacement})"
                              pure 1
                            else do
                              let sendResult ← capture
                                (AmqpLeanIn.Supervisor.send supervisor
                                  (dataMessage c3Request))
                              match sendResult with
                              | .error err =>
                                  closeSupervisor supervisor
                                  sayA s!"S2C3|assertion-failed|send=ok|observed=error({clientErrorWord err})"
                                  pure 1
                              | .ok sentId =>
                                  let (outbound?, seen4) ←
                                    awaitPeerLine hooks peer "OUTBOUND " 60 seen3
                                  closeSupervisor supervisor
                                  match outbound? with
                                  | none =>
                                      sayA s!"S2C3|assertion-failed|peer-did-not-report-the-send|seen={showSeen seen4}"
                                      pure 1
                                  | some line =>
                                      match lineFields line with
                                      | _ :: id :: _tag :: format :: data :: others :: _ =>
                                          match id.toNat? with
                                          | none =>
                                              sayA s!"S2C3|assertion-failed|peer-delivery-id-unparsable|line={line}"
                                              pure 1
                                          | some peerId =>
                                              if peerId != sentId then do
                                                sayA s!"S2C3|assertion-failed|delivery-id|peer={peerId}|caller={sentId}"
                                                pure 1
                                              else if format != "0" then do
                                                sayA s!"S2C3|assertion-failed|message-format|peer={format}|expected=0"
                                                pure 1
                                              else if data != hexOf c3Request then do
                                                sayA s!"S2C3|assertion-failed|message|peer={data}|caller={hexOf c3Request}"
                                                pure 1
                                              else if others != "0" then do
                                                sayA s!"S2C3|assertion-failed|message-shape|peer-other-sections={others}|expected=0"
                                                pure 1
                                              else do
                                                sayA s!"S2C3|ok|replacement-at={now100 - base}|response=data({hexOf c3Replacement})|sent={peerId}|attaches={attachText replacementLines}"
                                                pure 0
                                      | _ =>
                                          sayA s!"S2C3|assertion-failed|peer-line-shape|line={line}"
                                          pure 1

/-! ## S2C4 — a peer-settled delivery stays accounted for and is not replayed -/

private def c4Program (e : Exe) (hooks : Runtime.Hooks) (peer peerIn : IO.FS.Handle)
    (port : UInt16) (hc : Runtime.HarnessClock) : Task.Async UInt32 := do
  let options : AmqpLeanIn.Supervisor.Options :=
    { caFile := some caFile, clock := hc }
  match ← capture (AmqpLeanIn.Supervisor.connect "127.0.0.1" port options) with
  | .error err =>
      sayA s!"S2C4|setup-failed|connect=error({clientErrorWord err})"
      pure 2
  | .ok supervisor =>
      let sendResult ← capture
        (AmqpLeanIn.Supervisor.send supervisor (dataMessage c4Request))
      match sendResult with
      | .error err =>
          closeSupervisor supervisor
          sayA s!"S2C4|assertion-failed|send=ok|observed=error({clientErrorWord err})"
          pure 1
      | .ok sentId =>
          let (outbound?, seen0) ← awaitPeerLine hooks peer "OUTBOUND " 80 #[]
          match outbound? with
          | none =>
              closeSupervisor supervisor
              sayA s!"S2C4|setup-failed|peer-did-not-report-the-first-transfer|seen={showSeen seen0}"
              pure 2
          | some line =>
              match lineFields line with
              | _ :: id :: tagHex :: format :: data :: others :: _ =>
                  match id.toNat?, octetsOfHex tagHex with
                  | some peerId, some peerTag =>
                      if peerId != sentId || format != "0"
                          || data != hexOf c4Request || others != "0" then do
                        closeSupervisor supervisor
                        sayA s!"S2C4|assertion-failed|first-transfer-binding|peer={peerId}/{format}/{data}/{others}|caller={sentId}/{hexOf c4Request}"
                        pure 1
                      else do
                        let (disposition?, seen1) ← awaitPeerLine hooks peer
                          "DISPOSITION_SENT " 60 seen0
                        match disposition? with
                        | none =>
                            closeSupervisor supervisor
                            sayA s!"S2C4|setup-failed|peer-did-not-settle-the-delivery|seen={showSeen seen1}"
                            pure 2
                        | some dispositionLine =>
                            match lineFields dispositionLine with
                            | ["DISPOSITION_SENT", role, first, last, settled, _state] =>
                                if role != "receiver" || first.toNat? != some sentId
                                    || last.toNat? != some sentId
                                    || settled != "True" then do
                                  closeSupervisor supervisor
                                  sayA s!"S2C4|setup-failed|peer-settlement|line={dispositionLine}"
                                  pure 2
                                else do
                                  let barrierResult ← capture
                                    (AmqpLeanIn.Supervisor.receive supervisor)
                                  match barrierResult with
                                  | .error err =>
                                      closeSupervisor supervisor
                                      sayA s!"S2C4|setup-failed|barrier=error({clientErrorWord err})"
                                      pure 2
                                  | .ok barrier =>
                                      if barrier.message.sections
                                          != [dataSection c4Barrier] then do
                                        closeSupervisor supervisor
                                        sayA s!"S2C4|setup-failed|barrier={sectionsText barrier.message.sections}"
                                        pure 2
                                      else do
                                        let preResult ← capture
                                          (AmqpLeanIn.Supervisor.accounting supervisor)
                                        match preResult with
                                        | .error err =>
                                            closeSupervisor supervisor
                                            sayA s!"S2C4|setup-failed|pre-drop-accounting=error({clientErrorWord err})"
                                            pure 2
                                        | .ok pre =>
                                            let preSettled :=
                                              pre.settled.any (entryMatches sentId peerTag)
                                            let preOutstanding :=
                                              pre.outstanding.any (entryMatches sentId peerTag)
                                            if !preSettled || preOutstanding then do
                                              closeSupervisor supervisor
                                              sayA s!"S2C4|setup-failed|pre-drop-settlement|observed={accountingText pre}"
                                              pure 2
                                            else do
                                              let gate ← newGate
                                              let recvTask ← Task.Async.spawn do
                                                let push ← Task.Async.push
                                                Task.Join.resolve gate.cell push ()
                                                capture (AmqpLeanIn.Supervisor.receive supervisor)
                                              let _ ← Task.Async.await gate
                                              let (reset?, seen2) ← peerCommand hooks peer peerIn
                                                "RESET" "RESET_DONE" 60 seen1
                                              match reset? with
                                              | none =>
                                                  closeSupervisor supervisor
                                                  sayA s!"S2C4|setup-failed|peer-did-not-reset|seen={showSeen seen2}"
                                                  pure 2
                                              | some _ =>
                                                  let armDeadline ← Task.Async.ofIO IO.monoNanosNow
                                                  let (armed, _) ← awaitPending hooks hc
                                                    (armDeadline + 5000000000)
                                                  if !armed then do
                                                    closeSupervisor supervisor
                                                    sayA "S2C4|setup-failed|no-retry-timer-was-armed"
                                                    pure 2
                                                  else do
                                                    let base ← harnessNow hc
                                                    scheduleMarker hc 99
                                                    let _ ← advanceExternal hooks hc
                                                    let now99 ← harnessNow hc
                                                    let (stats99?, seen3) ←
                                                      probePeer hooks peer peerIn seen2
                                                    let beforeStats := peerStats? stats99?
                                                    let _ ← advanceExternal hooks hc
                                                    let now100 ← harnessNow hc
                                                    let (after?, seen4) ← waitPeer hooks peer
                                                      peerIn 1 1 3000 seen3
                                                    let recvDeadline ← Task.Async.ofIO IO.monoNanosNow
                                                    let (recvResult?, recvTimedOut) ←
                                                      awaitTaskWithin hooks recvTask
                                                        (recvDeadline + 5000000000)
                                                    let (parsed?, seen5) ←
                                                      probePeer hooks peer peerIn seen4
                                                    let parsedStats := peerStats? parsed?
                                                    let absentBefore : Bool :=
                                                      now99 == base + ms 99 &&
                                                        (match beforeStats with
                                                         | some s => s.conns == 1 && s.attempts == 1
                                                         | none => false)
                                                    let deadlineReached : Bool :=
                                                      now100 == base + ms 100
                                                    let replacementParsed : Bool :=
                                                      deadlineReached &&
                                                        (match parsedStats with
                                                         | some s => s.conns >= 2
                                                         | none => false)
                                                    if beforeStats.isNone then do
                                                      closeSupervisor supervisor
                                                      sayA s!"S2C4|setup-failed|probe-after-the-99ms-marker|seen={showSeen seen3}"
                                                      pure 2
                                                    else if !absentBefore then do
                                                      closeSupervisor supervisor
                                                      sayA s!"S2C4|assertion-failed|replacement-before-deadline|clock={now99}|expected={base + ms 99}|peer={beforeStats.map (fun s => s!"{s.conns}/{s.attempts}") |>.getD "none"}"
                                                      pure 1
                                                    else if !deadlineReached then do
                                                      closeSupervisor supervisor
                                                      sayA s!"S2C4|assertion-failed|deadline|clock={now100}|expected={base + ms 100}"
                                                      pure 1
                                                    else if !replacementParsed then do
                                                      closeSupervisor supervisor
                                                      sayA s!"S2C4|setup-failed|no-replacement-parsed-at-the-deadline|clock={now100}|probe={parsedStats.map (fun s => s!"{s.conns}/{s.attempts}") |>.getD "none"}|wait={after?.map (fun w => s!"{w.observed}/{w.conns}/{w.attempts}") |>.getD "none"}"
                                                      pure 2
                                                    else match recvResult? with
                                                    | none =>
                                                        closeSupervisor supervisor
                                                        sayA s!"S2C4|setup-failed|replacement-receive-not-observable|timeout={recvTimedOut}"
                                                        pure 2
                                                    | some (.error err) =>
                                                        closeSupervisor supervisor
                                                        sayA s!"S2C4|assertion-failed|receive=expected=ok(S2:C4:replacement)|observed=error({clientErrorWord err})"
                                                        pure 1
                                                    | some (.ok received) =>
                                                        if received.message.sections
                                                            != [dataSection c4Replacement] then do
                                                          closeSupervisor supervisor
                                                          sayA s!"S2C4|assertion-failed|replacement-message|caller={sectionsText received.message.sections}|peer=data({hexOf c4Replacement})"
                                                          pure 1
                                                        else do
                                                          let postResult ← capture
                                                            (AmqpLeanIn.Supervisor.accounting supervisor)
                                                          match postResult with
                                                          | .error err =>
                                                              closeSupervisor supervisor
                                                              sayA s!"S2C4|assertion-failed|accounting=expected=entry-in-settled|observed=error({clientErrorWord err})"
                                                              pure 1
                                                          | .ok post =>
                                                              let inSettled :=
                                                                post.settled.any
                                                                  (entryMatches sentId peerTag)
                                                              let inOutstanding :=
                                                                post.outstanding.any
                                                                  (entryMatches sentId peerTag)
                                                              if !inSettled || inOutstanding then do
                                                                closeSupervisor supervisor
                                                                sayA s!"S2C4|assertion-failed|settled-across-reconnect|expected=delivery-id={sentId},tag={hexOf peerTag}|observed={accountingText post}"
                                                                pure 1
                                                              else do
                                                                let (count?, seen6) ← peerCommand
                                                                  hooks peer peerIn
                                                                  s!"COUNT {hexOf c4Request}"
                                                                  "TRANSFER_COUNT " 60 seen5
                                                                match count? with
                                                                | none =>
                                                                    closeSupervisor supervisor
                                                                    sayA s!"S2C4|setup-failed|peer-did-not-report-the-transfer-count|seen={showSeen seen6}"
                                                                    pure 2
                                                                | some countLine =>
                                                                    match lineFields countLine with
                                                                    | ["TRANSFER_COUNT", countedHex, count] =>
                                                                        match count.toNat? with
                                                                        | none =>
                                                                            closeSupervisor supervisor
                                                                            sayA s!"S2C4|setup-failed|peer-transfer-count-unparsable|line={countLine}"
                                                                            pure 2
                                                                        | some transfers =>
                                                                            if countedHex != hexOf c4Request then do
                                                                              closeSupervisor supervisor
                                                                              sayA s!"S2C4|setup-failed|peer-transfer-count-payload|line={countLine}"
                                                                              pure 2
                                                                            else if transfers != 1 then do
                                                                              closeSupervisor supervisor
                                                                              sayA s!"S2C4|assertion-failed|replayed-settled-delivery|transfers={transfers}|expected=1"
                                                                              pure 1
                                                                            else do
                                                                              sayA s!"S2C4|ok|sent={sentId}|replacement-at={now100 - base}|settled={entriesText post.settled}|transfers={transfers}"
                                                                              pure 0
                                                                    | _ =>
                                                                        closeSupervisor supervisor
                                                                        sayA s!"S2C4|setup-failed|peer-count-line-shape|line={countLine}"
                                                                        pure 2
                            | _ =>
                                closeSupervisor supervisor
                                sayA s!"S2C4|setup-failed|peer-disposition-shape|line={dispositionLine}"
                                pure 2
                  | _, _ =>
                      closeSupervisor supervisor
                      sayA s!"S2C4|setup-failed|peer-delivery-binding-unparsable|line={line}"
                      pure 2
              | _ =>
                  closeSupervisor supervisor
                  sayA s!"S2C4|setup-failed|peer-line-shape|line={line}"
                  pure 2

/-! ## Process wiring -/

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

/-- Start one peer mode, run the caller against it on its own carrier loop, and
stop the peer. The loop is created here and driven only through `runOn`, so the
supervisor root, its owner, reader, and writer all submit on it, and the
external clock advance thread resumes the root through the shared route. -/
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
      let _listener ← Runtime.Listener.bind (Runtime.loopback 0)
      let hooks ← Runtime.Hooks.new
      let hc ← Runtime.HarnessClock.new
      let rc ← Runtime.withCarrierLoop fun lp =>
        Runtime.runOn lp e (program hooks child.stdout child.stdin port hc)
      Runtime.Io.stop
      stopPeer child
      return rc

private def runCase (case : String) : IO UInt32 := do
  let e ← Sched.Executor.new LeanIn.Task.Item 256 1
  if case == "S2C1" then
    runPeer e "S2C1" "s2-c1"
      (fun hooks peer peerIn port hc => c1Program e hooks peer peerIn port hc)
  else if case == "S2C1a" then
    runPeer e "S2C1a" "s2-c1a"
      (fun hooks peer peerIn port hc => c1aProgram e hooks peer peerIn port hc)
  else if case == "S2C1b" then
    runPeer e "S2C1b" "s2-c1b"
      (fun hooks peer peerIn port hc => c1bProgram e hooks peer peerIn port hc)
  else if case == "S2C1c" then
    runPeer e "S2C1c" "s2-c1b"
      (fun hooks peer peerIn port hc => c1cProgram e hooks peer peerIn port hc)
  else if case == "S2C2a" then
    runPeer e "S2C2a" "s2-c2a"
      (fun hooks peer peerIn port hc => c2aProgram e hooks peer peerIn port hc)
  else if case == "S2C2b" then
    runPeer e "S2C2b" "s2-c2b"
      (fun hooks peer peerIn port hc => c2bProgram e hooks peer peerIn port hc)
  else if case == "S2C2c" then
    runPeer e "S2C2c" "s2-c2c"
      (fun hooks peer peerIn port hc => c2cProgram e hooks peer peerIn port hc)
  else if case == "S2C2d" then
    runPeer e "S2C2d" "s2-c2d"
      (fun hooks peer peerIn port hc => c2dProgram e hooks peer peerIn port hc)
  else if case == "S2C2e" then
    runPeer e "S2C2e" "s2-c2e"
      (fun hooks peer peerIn port hc => c2eProgram e hooks peer peerIn port hc)
  else if case == "S2C3" then do
    -- The staged peer mode exists only for the reconstruction red: the
    -- uncut implementation's replacement writes both Attach frames, so the
    -- ordinary mode is what a real run uses.
    let mode ←
      match ← IO.getEnv "S2_C3_STAGED" with
      | some value => pure (if value == "1" then "s2-c3-staged" else "s2-c3")
      | none => pure "s2-c3"
    runPeer e "S2C3" mode
      (fun hooks peer peerIn port hc => c3Program e hooks peer peerIn port hc)
  else if case == "S2C4" then
    runPeer e "S2C4" "s2-c4"
      (fun hooks peer peerIn port hc => c4Program e hooks peer peerIn port hc)
  else do
    IO.eprintln s!"driver|setup-failed|unknown-case|{case}"
    pure 2

end S2Driver

open S2Driver

def main : IO UInt32 := do
  match ← IO.getEnv "S2_CASE" with
  | none =>
      IO.eprintln "driver|setup-failed|S2_CASE is not set"
      return 2
  | some case =>
      try
        runCase case
      catch err =>
        IO.eprintln s!"driver|setup-failed|{err}"
        return 2
