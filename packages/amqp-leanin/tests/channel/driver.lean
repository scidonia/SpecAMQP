import AmqpLeanIn.Channel
import LeanIn.Runtime.Net

/-!
# Channel contract caller

`F2_CASE` selects one scenario. The driver starts the independent loopback
peer, waits for its `READY` line, drives the public `AmqpLeanIn.Channel`
boundary, and asserts the scenario's `Then`. Exit status 0 is the scenario
holding, 1 is its own `Then` failing, and 2 is a setup failure that never
reached the assertion.

The peer owns no assertion. It reports the request payload it parsed, the
response payload it sent, and how the connection terminated (clean TLS EOF,
abrupt EOF, or a socket error) with the application bytes it read after the
parsed request frame. F27 additionally has the peer acknowledge a known
pre-close sentinel after counting it in the same counter used for terminal
application bytes; the caller binds these reports to its own input buffers and
public close/post-close results.
-/

open LeanIn

namespace F2Driver

private abbrev Exe := Runtime.Executor 256

private def sayA (line : String) : Task.Async Unit :=
  Task.Async.ofIO (IO.println line)

/-- The underlying `Except` of a channel computation, so the caller can branch
on the constructor it observed without inspecting diagnostics. -/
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
  | .net e => netWord e
  | .tls e => tlsWord e

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

private def hexOf (bytes : ByteArray) : String :=
  bytes.toList.foldl
    (fun (s : String) (b : UInt8) =>
      s.push (hexDigit (b.toNat / 16)) |>.push (hexDigit (b.toNat % 16)))
    ""

/-- The fixed binary request payload: every byte value spread across the
length so a slice, a reorder, or a substitution is visible in the peer's
parsed capture. -/
private def requestPayload : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for i in [0:37] do
    out := out.push (UInt8.ofNat (((i * 11) + 5) % 256))
  out

/-- F27's post-close probe payload, distinct from the control buffer so bytes
captured after the control frame cannot be mistaken for the control payload. -/
private def probePayload : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for i in [0:23] do
    out := out.push (UInt8.ofNat (((i * 13) + 9) % 256))
  out

/-- F27's fixed pre-close counter control, distinct from both the framed
control payload and the post-close probe. -/
private def sentinelPayload : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for i in [0:19] do
    out := out.push (UInt8.ofNat (((i * 17) + 2) % 256))
  out

/-- The response payload the peer sends: the same fixed shape, distinct from
the request so an echo cannot satisfy the response relation. -/
private def responseLength : Nat := 32
private def truncationReadCount : Nat := 16
private def truncationPrefixLength : Nat := 7

/-- F29/F30's fixed in-flight write payload. It is larger than the constrained
loopback connection's buffering, so the peer's short prefix read leaves the
public write task pending. -/
private def writePayloadLength : Nat := 65536

/-- The short prefix the backpressure peer reports and the caller compares with
the corresponding bytes of its own payload; fixed here and in `peer.py`. -/
private def backpressurePrefixLength : Nat := 1024

private def writePayload : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for i in [0:writePayloadLength] do
    out := out.push (UInt8.ofNat (((i * 29) + 7) % 256))
  out

/-- F29/F30's fixed post-settle probe, distinct from both the 64 KiB write
payload and F27's post-close probe. Its 23-byte length keeps the peer's
post-DRAIN trailing count at 64535. -/
private def backpressureProbeLength : Nat := 23

private def backpressureProbePayload : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for i in [0:backpressureProbeLength] do
    out := out.push (UInt8.ofNat (((i * 37) + 19) % 256))
  out

/-- F37's fixed short prefix, reported by the peer and compared with the
caller's own leading bytes; fixed here and in `peer.py`. -/
private def resetPrefixLength : Nat := 1024

/-- F37's configured receive-buffer constraint, installed by the peer before
`listen`; the reported accepted-socket `SO_RCVBUF` must be at least this
value. Fixed here and in `peer.py`. -/
private def resetConfiguredRcvbuf : Nat := 2048

/-- The 1 MiB by which F37's payload must exceed the validated capacities. -/
private def resetMinimumMargin : Nat := 1048576

/-- F37's payload cycle: `(41 * i + 11) mod 256` over one 256-byte period.
The period is coprime with 256, so repeating the cycle reproduces the whole
fixed sequence. -/
private def resetCycle : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for i in [0:256] do
    out := out.push (UInt8.ofNat (((i * 41) + 11) % 256))
  out

/-- F37's capacity-sized payload: double the fixed cycle until the buffer is
strictly larger than `minimum`. The doubling keeps the length determined by
the validated capacities while copying only `O(minimum)` bytes. -/
private def resetPayload (minimum : Nat) : ByteArray := Id.run do
  let mut out := resetCycle
  while out.size ≤ minimum do
    out := out ++ out
  out

private def lengthPrefix (n : Nat) : ByteArray :=
  ByteArray.mk #[
    UInt8.ofNat (n / 16777216 % 256),
    UInt8.ofNat (n / 65536 % 256),
    UInt8.ofNat (n / 256 % 256),
    UInt8.ofNat (n % 256)]

private def frame (payload : ByteArray) : ByteArray :=
  lengthPrefix payload.size ++ payload

private def closeQuietly (channel : AmqpLeanIn.Channel.Channel) : Task.Async Unit := do
  let _ ← capture (AmqpLeanIn.Channel.close channel)
  pure ()

/-- Read peer lines until one starts with `prefix`, keeping what was seen for
a setup diagnostic. `getLine` returns the empty string at end of stream. -/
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

private def lineValue (line : String) : String :=
  (line.splitOn " ").getD 1 ""

private def parseReady (line : String) : Option UInt16 :=
  match line.trimAscii.toString.splitOn " " with
  | "READY" :: port :: _ => port.toNat?.map UInt16.ofNat
  | _ => none

private def showSeen (seen : Array String) : String :=
  String.intercalate ";" seen.toList

/-- F21: a trusted verified exchange moves the caller's request to the peer
unchanged and the peer's response back unchanged. -/
private def f21Program (peer : IO.FS.Handle) (port : UInt16) : Task.Async UInt32 := do
  let request := requestPayload
  let requestFrame := frame request
  let responseCount := 4 + responseLength
  match ← capture (AmqpLeanIn.Channel.connect "127.0.0.1" port
      { caFile := some "fixtures/trusted-ca.pem" }) with
  | .error err =>
      sayA s!"F21|assertion-failed|connect=expected-success|observed={errorWord err}"
      pure 1
  | .ok channel =>
      match ← capture (AmqpLeanIn.Channel.write channel requestFrame {}) with
      | .error err =>
          closeQuietly channel
          sayA s!"F21|assertion-failed|connect=ok|write=expected-success|observed={errorWord err}"
          pure 1
      | .ok () =>
          match ← capture (AmqpLeanIn.Channel.readExact channel responseCount {}) with
          | .error err =>
              closeQuietly channel
              sayA s!"F21|assertion-failed|connect=ok|write=ok|readExact=expected-{responseCount}-bytes|observed={errorWord err}"
              pure 1
          | .ok response =>
              closeQuietly channel
              let (requestLine?, seen1) ← Task.Async.ofIO (awaitLine peer "REQUEST " 10 #[])
              let (responseLine?, seen2) ← Task.Async.ofIO (awaitLine peer "RESPONSE " 10 seen1)
              match requestLine?, responseLine? with
              | some requestLine, some responseLine =>
                  let peerRequest := lineValue requestLine
                  let peerResponse := lineValue responseLine
                  let callerRequest := hexOf request
                  let callerResponse := hexOf (response.extract 4 responseCount)
                  if response.size != responseCount then do
                    sayA s!"F21|assertion-failed|response-size|expected={responseCount}|observed={response.size}"
                    pure 1
                  else if response.extract 0 4 != lengthPrefix responseLength then do
                    sayA s!"F21|assertion-failed|response-length-prefix|expected={hexOf (lengthPrefix responseLength)}|observed={hexOf (response.extract 0 4)}"
                    pure 1
                  else if callerResponse != peerResponse then do
                    sayA s!"F21|assertion-failed|response-mismatch|caller={callerResponse}|peer={peerResponse}"
                    pure 1
                  else if peerRequest != callerRequest then do
                    sayA s!"F21|assertion-failed|request-mismatch|peer={peerRequest}|caller={callerRequest}"
                    pure 1
                  else do
                    sayA s!"F21|ok|request={callerRequest}|response={callerResponse}"
                    pure 0
              | _, _ =>
                  sayA s!"F21|setup-failed|peer-did-not-report-request-and-response|seen={showSeen seen2}"
                  pure 2

private def isTlsConnect : AmqpLeanIn.Error → Bool
  | .tls (.connect _) => true
  | _ => false

private def isDeadline : AmqpLeanIn.Error → Bool
  | .net .deadline => true
  | _ => false

private def isCancelled : AmqpLeanIn.Error → Bool
  | .net .cancelled => true
  | _ => false

private def isTlsIo : AmqpLeanIn.Error → Bool
  | .tls (.io _) => true
  | _ => false

private def isClosed : AmqpLeanIn.Error → Bool
  | .net .closed => true
  | _ => false

/-- The exact separator `Channel.interrupt` renders between the primary trigger
and the cleanup failure that accompanied it. -/
private def teardownSeparator : String := "; closing the TLS stream also failed: "

/-- Split an `.net (.io message)` teardown aggregate into its primary trigger
text and cleanup failure text. The separator must occur exactly once with both
sides nonempty, so an arbitrary `.net .io` message is not accepted. -/
private def teardownParts (message : String) : Option (String × String) :=
  match message.splitOn teardownSeparator with
  | [primary, cleanup] =>
      if primary.isEmpty || cleanup.isEmpty then none else some (primary, cleanup)
  | _ => none

/-- The primary trigger of an aggregate names the interruption that started the
teardown: the write deadline for F29, the write cancellation for F30, and never
the other trigger. -/
private def primaryNamesTrigger (id primary : String) : Bool :=
  if id == "F29" then
    (primary.splitOn "deadline").length > 1 && (primary.splitOn "cancel").length == 1
  else
    (primary.splitOn "cancel").length > 1 && (primary.splitOn "deadline").length == 1

/-- The observed read outcome, carried to the assertion line without
inspecting any diagnostic text. -/
private def outcomeWord : Except AmqpLeanIn.Error ByteArray → String
  | .error err => s!"error({errorWord err})"
  | .ok bytes => s!"ok({bytes.size})"

/-- The observed write outcome, carried to the assertion line without
inspecting any diagnostic text. -/
private def writeOutcome : Except AmqpLeanIn.Error Unit → String
  | .error err => s!"error({errorWord err})"
  | .ok () => "ok"

/-- The framed response the withholding peer sends once released, so a caller
that ignores the operation options still reads a complete success. -/
private def withheldReadCount : Nat := 4 + responseLength

/-- A task handle whose cell nobody has resolved yet. -/
private def newGate : IO (Task.Task Unit) := do
  let cell ← Task.Join.new (α := Unit)
  let token ← Task.Cancel.new
  return ⟨cell, token⟩

/-- Wait until every step already queued ahead of this one has run. A normal
priority task is enqueued in the worker's FIFO ring, behind anything an
interrupted read queued while it suspended; awaiting it therefore drains that
setup before the caller supplies the interruption. -/
private def settleReadSetup (e : Exe) : Task.Async Unit := do
  let turn ← Runtime.spawn e Runtime.Priority.normal (pure ())
  Task.Async.await turn

/-- Schedule a test-owned trigger on the clock and advance to it. The trigger
is needed because an implementation that ignores `timeout` arms no deadline of
its own; the advance still moves the clock past the claimed budget. -/
private def advancePastDeadline (hc : Runtime.HarnessClock) : Task.Async Unit := do
  let clock := Runtime.HarnessClock.clock hc
  let cancel ← Task.Cancel.new
  clock.schedule (Std.Time.Millisecond.Offset.ofNat 2000) cancel (pure ())
  let _ ← Runtime.HarnessClock.advance hc
  pure ()

/-- Resolve the caller's stop handle once the read is known to be suspended. -/
private def resolveStop (stop : Task.Task Unit) : Task.Async Unit := do
  let push ← Task.Async.push
  Task.Join.resolve stop.cell push ()

/-- Read a peer line without blocking the carrier: the blocking read runs on a
stock thread and its completion resumes the computation through the leaf seam.
The backpressure write task needs the carrier while the caller waits for
`PREFIX`, so a direct `getLine` in the step would deadlock the one worker. -/
private def awaitPeerLine (hooks : Runtime.Hooks) (out : IO.FS.Handle)
    (tag : String) (fuel : Nat) (seen : Array String) :
    Task.Async (Option String × Array String) := do
  let t ← IO.asTask (awaitLine out tag fuel seen) _root_.Task.Priority.dedicated
  Runtime.awaitTask hooks t

/-- F29's driver-authored clock. `schedule` records the requested fire and its
cancellation token; the explicit trigger runs a recorded fire only while that
token is unset. It fabricates no deadline: on an implementation that ignores
the timeout no fire is recorded, so the trigger does nothing and the observed
write result remains the assertion's verdict. `now` is a fixed reading, and
`swept = false` marks the virtual, explicitly advanced mode. -/
private def newTriggerClock : IO (Runtime.Clock × IO Unit) := do
  let pending ← IO.mkRef ([] : List (Task.Cancel × IO Unit))
  let clock : Runtime.Clock :=
    { now := pure 0
      sleep := fun _ => (Runtime.never : Task.Async Unit)
      schedule := fun _ cancel fire => do
        pending.modify (fun arms => arms ++ [(cancel, fire)])
      scheduleCancel := fun _ cancel fire _ => do
        pending.modify (fun arms => arms ++ [(cancel, fire)])
        pure (pure ())
      swept := false }
  let fire : IO Unit := do
    let arms ← pending.modifyGet fun arms => (arms, [])
    for (cancel, action) in arms do
      unless ← cancel.isSet do
        action
  return (clock, fire)

/-- F22/F23: a refused TLS establishment is typed `.tls (.connect _)`. An
unexpected Channel is closed before the assertion is evaluated. -/
private def tlsRefusalProgram (id host : String) (port : UInt16)
    (options : AmqpLeanIn.Channel.ConnectOptions) : Task.Async UInt32 := do
  match ← capture (AmqpLeanIn.Channel.connect host port options) with
  | .error err =>
      if isTlsConnect err then do
        sayA s!"{id}|ok|observed=error({errorWord err})"
        pure 0
      else do
        sayA s!"{id}|assertion-failed|expected=error(tls.connect)|observed=error({errorWord err})"
        pure 1
  | .ok channel =>
      closeQuietly channel
      sayA s!"{id}|assertion-failed|expected=error(tls.connect)|observed=ok(channel)"
      pure 1

/-- F31/F32: connection options are honoured. F31's budget is already expired;
F32's stop handle is already resolved. -/
private def optionRefusalProgram (id : String) (port : UInt16)
    (options : AmqpLeanIn.Channel.ConnectOptions) (expected : AmqpLeanIn.Error → Bool)
    (expectWord : String) : Task.Async UInt32 := do
  match ← capture (AmqpLeanIn.Channel.connect "127.0.0.1" port options) with
  | .error err =>
      if expected err then do
        sayA s!"{id}|ok|observed=error({errorWord err})"
        pure 0
      else do
        sayA s!"{id}|assertion-failed|expected=error({expectWord})|observed=error({errorWord err})"
        pure 1
  | .ok channel =>
      closeQuietly channel
      sayA s!"{id}|assertion-failed|expected=error({expectWord})|observed=ok(channel)"
      pure 1

/-- F28: a verified TLS read reports a typed TLS I/O error when the peer
closes its underlying TCP socket before the requested byte count arrives. -/
private def f28Program (peer : IO.FS.Handle) (port : UInt16) : Task.Async UInt32 := do
  match ← capture (AmqpLeanIn.Channel.connect "127.0.0.1" port
      { caFile := some "fixtures/trusted-ca.pem" }) with
  | .error err =>
      sayA s!"F28|setup-failed|connect={errorWord err}"
      pure 2
  | .ok channel =>
      let result ← capture (AmqpLeanIn.Channel.readExact channel truncationReadCount {})
      let (abrupt?, seen) ← Task.Async.ofIO (awaitLine peer "ABRUPT " 10 #[])
      closeQuietly channel
      match abrupt? with
      | some line =>
          if line == s!"ABRUPT {truncationPrefixLength}" &&
              seen.contains "CONNECTION accepted" && seen.contains "HANDSHAKE ok" then
            match result with
            | .error err =>
                if isTlsIo err then do
                  sayA s!"F28|ok|observed=error({errorWord err})"
                  pure 0
                else do
                  sayA s!"F28|assertion-failed|expected=error(tls.io)|observed=error({errorWord err})"
                  pure 1
            | .ok bytes =>
                let actual := if bytes.size < truncationReadCount then
                  s!"short-success(size={bytes.size})"
                else
                  s!"success(size={bytes.size})"
                sayA s!"F28|assertion-failed|expected=error(tls.io)|observed={actual}"
                pure 1
          else do
            sayA s!"F28|setup-failed|peer-report-invalid|seen={showSeen seen}"
            pure 2
      | none =>
          sayA s!"F28|setup-failed|peer-did-not-report-abrupt-close|seen={showSeen seen}"
          pure 2


/-- F26/F27: consume the peer's fixed framed exchange and check the caller's
read against it as setup. Returns the peer's parsed request line, a setup
diagnostic when the exchange the scenario depends on did not complete, and the
lines already seen. The control relation itself stays with the caller, because
F27 asserts it as part of its outcome rather than as setup. -/
private def exchangeSetup (peer : IO.FS.Handle) (response : ByteArray)
    (responseCount : Nat) :
    Task.Async (Option String × Option String × Array String) := do
  let (requestLine?, seen1) ← Task.Async.ofIO (awaitLine peer "REQUEST " 10 #[])
  let (responseLine?, seen2) ← Task.Async.ofIO (awaitLine peer "RESPONSE " 10 seen1)
  let failure : Option String :=
    match requestLine?, responseLine? with
    | none, _ => some s!"peer-did-not-report-request|seen={showSeen seen2}"
    | _, none => some s!"peer-did-not-report-response|seen={showSeen seen2}"
    | some _, some responseLine =>
        if response.size != responseCount then
          some s!"response-size=expected={responseCount}|observed={response.size}"
        else if response.extract 0 4 != lengthPrefix responseLength then
          some s!"response-length-prefix=expected={hexOf (lengthPrefix responseLength)}|observed={hexOf (response.extract 0 4)}"
        else if hexOf (response.extract 4 responseCount) != lineValue responseLine then
          some s!"response-mismatch|caller={hexOf (response.extract 4 responseCount)}|peer={lineValue responseLine}"
        else
          none
  pure (requestLine?, failure, seen2)

/-- F26: public close succeeds and the independent peer observes a clean TLS
EOF after the fixed exchange. The exchange, including the peer's parsed
request, is setup; close success and the peer's clean terminal report are this
scenario's own assertion. -/
private def f26Program (peer : IO.FS.Handle) (port : UInt16) : Task.Async UInt32 := do
  let request := requestPayload
  let responseCount := 4 + responseLength
  match ← capture (AmqpLeanIn.Channel.connect "127.0.0.1" port
      { caFile := some "fixtures/trusted-ca.pem" }) with
  | .error err =>
      sayA s!"F26|setup-failed|connect={errorWord err}"
      pure 2
  | .ok channel =>
      match ← capture (AmqpLeanIn.Channel.write channel (frame request) {}) with
      | .error err =>
          closeQuietly channel
          sayA s!"F26|setup-failed|write={errorWord err}"
          pure 2
      | .ok () =>
          match ← capture (AmqpLeanIn.Channel.readExact channel responseCount {}) with
          | .error err =>
              closeQuietly channel
              sayA s!"F26|setup-failed|readExact={errorWord err}"
              pure 2
          | .ok response =>
              match ← exchangeSetup peer response responseCount with
              | (_, some failure, _) =>
                  closeQuietly channel
                  sayA s!"F26|setup-failed|exchange|{failure}"
                  pure 2
              | (none, none, seen) =>
                  closeQuietly channel
                  sayA s!"F26|setup-failed|peer-did-not-report-request|seen={showSeen seen}"
                  pure 2
              | (some requestLine, none, seen) =>
                  if lineValue requestLine != hexOf request then
                    closeQuietly channel
                    sayA s!"F26|setup-failed|request-mismatch|peer={lineValue requestLine}|caller={hexOf request}"
                    pure 2
                  else do
                    let closeResult ← capture (AmqpLeanIn.Channel.close channel)
                    let (closeLine?, seen2) ← Task.Async.ofIO (awaitLine peer "CLOSE " 10 seen)
                    match closeResult with
                    | .error err =>
                        sayA s!"F26|assertion-failed|close=expected=ok|observed=error({errorWord err})|peer={closeLine?.getD "<missing>"}"
                        pure 1
                    | .ok () =>
                        match closeLine? with
                        | none =>
                            sayA s!"F26|setup-failed|peer-did-not-report-terminal-close|close=ok|seen={showSeen seen2}"
                            pure 2
                        | some line =>
                            if line.startsWith "CLOSE clean " then
                              sayA s!"F26|ok|close=ok|peer={line}"
                              pure 0
                            else
                              sayA s!"F26|assertion-failed|close=expected=ok|observed=ok|peer={line}"
                              pure 1

/-- F27: a write begun after a successful public close is refused with
`.net .closed`. The peer first counts and acknowledges a distinct sentinel in
the same post-request counter used to detect any later plaintext before its
clean TLS EOF. -/
private def f27Program (peer : IO.FS.Handle) (port : UInt16) : Task.Async UInt32 := do
  let control := requestPayload
  let sentinel := sentinelPayload
  let probe := probePayload
  let responseCount := 4 + responseLength
  match ← capture (AmqpLeanIn.Channel.connect "127.0.0.1" port
      { caFile := some "fixtures/trusted-ca.pem" }) with
  | .error err =>
      sayA s!"F27|setup-failed|connect={errorWord err}"
      pure 2
  | .ok channel =>
      match ← capture (AmqpLeanIn.Channel.write channel (frame control) {}) with
      | .error err =>
          closeQuietly channel
          sayA s!"F27|setup-failed|write={errorWord err}"
          pure 2
      | .ok () =>
          match ← capture (AmqpLeanIn.Channel.readExact channel responseCount {}) with
          | .error err =>
              closeQuietly channel
              sayA s!"F27|setup-failed|readExact={errorWord err}"
              pure 2
          | .ok response =>
              match ← exchangeSetup peer response responseCount with
              | (_, some failure, _) =>
                  closeQuietly channel
                  sayA s!"F27|setup-failed|exchange|{failure}"
                  pure 2
              | (none, none, seen) =>
                  closeQuietly channel
                  sayA s!"F27|setup-failed|peer-did-not-report-request|seen={showSeen seen}"
                  pure 2
              | (some requestLine, none, seen) =>
                  match ← capture (AmqpLeanIn.Channel.write channel sentinel {}) with
                  | .error err =>
                      closeQuietly channel
                      sayA s!"F27|setup-failed|sentinel-write={errorWord err}"
                      pure 2
                  | .ok () =>
                      let (sentinelLine?, seen2) ← Task.Async.ofIO (awaitLine peer "SENTINEL " 10 seen)
                      let expectedSentinelLine :=
                        s!"SENTINEL {hexOf sentinel} extra={sentinel.size}"
                      if sentinelLine? != some expectedSentinelLine then
                        closeQuietly channel
                        sayA s!"F27|setup-failed|sentinel-counter-control|expected={expectedSentinelLine}|observed={sentinelLine?.getD "<missing>"}|seen={showSeen seen2}"
                        pure 2
                      else do
                        let closeResult ← capture (AmqpLeanIn.Channel.close channel)
                        let probeResult ← capture (AmqpLeanIn.Channel.write channel probe {})
                        let (closeLine?, seen3) ← Task.Async.ofIO (awaitLine peer "CLOSE " 10 seen2)
                        let closeOk := match closeResult with
                          | .ok () => true
                          | .error _ => false
                        let closeText := match closeResult with
                          | .ok () => "ok"
                          | .error err => s!"error({errorWord err})"
                        let probeOk := match probeResult with
                          | .error err => isClosed err
                          | .ok () => false
                        let probeText := match probeResult with
                          | .ok () => "ok"
                          | .error err => s!"error({errorWord err})"
                        let controlOk := lineValue requestLine == hexOf control
                        let expectedCloseLine := s!"CLOSE clean extra={sentinel.size}"
                        match closeLine? with
                        | none =>
                            if !controlOk || !closeOk || !probeOk then
                              sayA s!"F27|assertion-failed|control=expected={hexOf control}|observed={lineValue requestLine}|close=expected=ok|observed={closeText}|probe=expected=error(net.closed)|observed={probeText}|peer=<missing>|seen={showSeen seen3}"
                              pure 1
                            else
                              sayA s!"F27|setup-failed|peer-did-not-report-terminal-close|close=ok|probe=error(net.closed)|seen={showSeen seen3}"
                              pure 2
                        | some line =>
                            if controlOk && closeOk && probeOk && line == expectedCloseLine then
                              sayA s!"F27|ok|control={hexOf control}|sentinel={hexOf sentinel}|close=ok|probe=error(net.closed)|peer={line}"
                              pure 0
                            else
                              sayA s!"F27|assertion-failed|control=expected={hexOf control}|observed={lineValue requestLine}|close=expected=ok|observed={closeText}|probe=expected=error(net.closed)|observed={probeText}|peer={line}"
                              pure 1

/-- F34/F35: the shared Given. Under a `Runtime.run` with no listener bound,
connect to the trusted loopback peer, complete the fixed framed control
exchange, and return that same live Channel. The call-created loop is released
when this computation returns, so the handle outlives the loop that opened it.
A failed setup is reported and never becomes the scenario's own assertion. -/
private def releasedGivenProgram (id : String) (peer : IO.FS.Handle) (port : UInt16) :
    Task.Async (Option AmqpLeanIn.Channel.Channel) := do
  let control := requestPayload
  let responseCount := 4 + responseLength
  match ← capture (AmqpLeanIn.Channel.connect "127.0.0.1" port
      { caFile := some "fixtures/trusted-ca.pem" }) with
  | .error err =>
      sayA s!"{id}|setup-failed|connect={errorWord err}"
      pure none
  | .ok channel =>
      match ← capture (AmqpLeanIn.Channel.write channel (frame control) {}) with
      | .error err =>
          closeQuietly channel
          sayA s!"{id}|setup-failed|write={errorWord err}"
          pure none
      | .ok () =>
          match ← capture (AmqpLeanIn.Channel.readExact channel responseCount {}) with
          | .error err =>
              closeQuietly channel
              sayA s!"{id}|setup-failed|readExact={errorWord err}"
              pure none
          | .ok response =>
              match ← exchangeSetup peer response responseCount with
              | (_, some failure, _) =>
                  closeQuietly channel
                  sayA s!"{id}|setup-failed|exchange|{failure}"
                  pure none
              | (none, none, seen) =>
                  closeQuietly channel
                  sayA s!"{id}|setup-failed|peer-did-not-report-request|seen={showSeen seen}"
                  pure none
              | (some requestLine, none, _) =>
                  if lineValue requestLine != hexOf control then
                    closeQuietly channel
                    sayA s!"{id}|setup-failed|request-mismatch|peer={lineValue requestLine}|caller={hexOf control}"
                    pure none
                  else
                    pure (some channel)

/-- F34: public close on a Channel whose opening loop has been released reports
exactly `.net.closed`. -/
private def releasedCloseProgram (channel : AmqpLeanIn.Channel.Channel) :
    Task.Async UInt32 := do
  match ← capture (AmqpLeanIn.Channel.close channel) with
  | .error err =>
      if isClosed err then
        sayA "F34|ok|close=error(net.closed)"
        pure 0
      else
        sayA s!"F34|assertion-failed|close=expected=error(net.closed)|observed=error({errorWord err})"
        pure 1
  | .ok () =>
      sayA "F34|assertion-failed|close=expected=error(net.closed)|observed=ok"
      pure 1

/-- F35: one public write on a Channel whose opening loop has been released
reports exactly `.net.closed`. -/
private def releasedWriteProgram (channel : AmqpLeanIn.Channel.Channel) :
    Task.Async UInt32 := do
  match ← capture (AmqpLeanIn.Channel.write channel probePayload {}) with
  | .error err =>
      if isClosed err then
        sayA "F35|ok|probe=error(net.closed)"
        pure 0
      else
        sayA s!"F35|assertion-failed|probe=expected=error(net.closed)|observed=error({errorWord err})"
        pure 1
  | .ok () =>
      sayA "F35|assertion-failed|probe=expected=error(net.closed)|observed=ok"
      pure 1

/-- F29/F30: a public 64 KiB write is held in flight by the constrained peer,
its task cell is checked unresolved, and only then is the deadline fired or the
stop resolved. `DRAIN` releases the native sender so an unfixed implementation
can complete and be judged on its result; a fixed one tears the connection
down and reports the typed trigger. -/
private def backpressureProgram (hooks : Runtime.Hooks) (id : String)
    (peerIn peerOut : IO.FS.Handle) (port : UInt16)
    (options : AmqpLeanIn.Channel.OperationOptions)
    (clock? : Option Runtime.Clock) (trigger : Task.Async Unit) : Task.Async UInt32 := do
  let payload := writePayload
  let connectOptions : AmqpLeanIn.Channel.ConnectOptions :=
    { caFile := some "fixtures/trusted-ca.pem", clock := clock? }
  match ← capture (AmqpLeanIn.Channel.connect "127.0.0.1" port connectOptions) with
  | .error err =>
      sayA s!"{id}|setup-failed|connect={errorWord err}"
      pure 2
  | .ok channel =>
      let writeHandle ← Task.Async.spawn
        (capture (AmqpLeanIn.Channel.write channel payload options))
      let (prefixLine?, seen1) ← awaitPeerLine hooks peerOut "PREFIX " 10 #[]
      match prefixLine? with
      | none =>
          closeQuietly channel
          sayA s!"{id}|setup-failed|peer-did-not-report-prefix|seen={showSeen seen1}"
          pure 2
      | some prefixLine =>
          let expectedPrefix := hexOf (payload.extract 0 backpressurePrefixLength)
          if lineValue prefixLine != expectedPrefix then
            closeQuietly channel
            sayA s!"{id}|setup-failed|prefix-mismatch|peer={lineValue prefixLine}|caller={expectedPrefix}"
            pure 2
          else
            match ← Task.Async.ofIO writeHandle.cell.value? with
            | some _ =>
                closeQuietly channel
                sayA s!"{id}|setup-failed|write-task-resolved-before-trigger"
                pure 2
            | none =>
                trigger
                Task.Async.ofIO do
                  peerIn.putStrLn "DRAIN"
                  peerIn.flush
                let first ← Task.Async.await writeHandle
                let later ← capture (AmqpLeanIn.Channel.write channel backpressureProbePayload {})
                closeQuietly channel
                let (closeLine?, seen2) ← awaitPeerLine hooks peerOut "CLOSE " 10 seen1
                let expectedFirst := if id == "F29" then "net.deadline" else "net.cancelled"
                let firstOk := match first with
                  | .ok () => false
                  | .error (.net .deadline) => id == "F29"
                  | .error (.net .cancelled) => id == "F30"
                  | .error (.net (.io message)) =>
                      match teardownParts message with
                      | some (primary, _) => primaryNamesTrigger id primary
                      | none => false
                  | .error _ => false
                let laterOk := match later with
                  | .error err => isClosed err
                  | .ok () => false
                let firstText := writeOutcome first
                let laterText := writeOutcome later
                let terminalOk := match closeLine? with
                  | some line =>
                      line.startsWith "CLOSE clean " || line.startsWith "CLOSE abrupt "
                  | none => false
                if seen2.contains "DRAIN invalid" then do
                  sayA s!"{id}|setup-failed|peer-rejected-drain|first={firstText}|later={laterText}|seen={showSeen seen2}"
                  pure 2
                else if firstOk && laterOk && terminalOk then do
                  sayA s!"{id}|ok|first={firstText}|later=error(net.closed)|peer={closeLine?.getD "<missing>"}"
                  pure 0
                else if !firstOk || !laterOk then do
                  sayA s!"{id}|assertion-failed|first=expected=error({expectedFirst})|observed={firstText}|later=expected=error(net.closed)|observed={laterText}|peer={closeLine?.getD "<missing>"}"
                  pure 1
                else
                  match closeLine? with
                  | none =>
                      sayA s!"{id}|setup-failed|peer-did-not-report-terminal-close|first={firstText}|later={laterText}|seen={showSeen seen2}"
                      pure 2
                  | some line =>
                      sayA s!"{id}|assertion-failed|first=expected=error({expectedFirst})|observed={firstText}|later=expected=error(net.closed)|observed={laterText}|peer={line}"
                      pure 1

/-- F24/F25: a read pending on a withholding peer is interrupted through the
public options, and the same handle refuses a later read.

The caller connects, starts `readExact` in its own task, and waits for that
task to yield; a gate resolved immediately before the read starts makes the
parent's continuation older than the read's own setup, and the drain turn then
waits until that setup (a deadline timer or a stop watcher) has run. Only then
does the caller advance the clock or resolve the stop. The peer is released
afterwards so an implementation that ignores the option still completes; its
fixed framed response is readable as a success, which is what fails this
scenario's own assertion on such an implementation. -/
private def interruptedReadProgram (e : Exe) (id : String)
    (peerIn peerOut : IO.FS.Handle) (port : UInt16)
    (options : AmqpLeanIn.Channel.OperationOptions)
    (clock? : Option Runtime.Clock) (interrupt : Task.Async Unit) : Task.Async UInt32 := do
  let connectOptions : AmqpLeanIn.Channel.ConnectOptions :=
    { caFile := some "fixtures/trusted-ca.pem", clock := clock? }
  match ← capture (AmqpLeanIn.Channel.connect "127.0.0.1" port connectOptions) with
  | .error err =>
      sayA s!"{id}|setup-failed|connect={errorWord err}"
      pure 2
  | .ok channel =>
      let gate ← newGate
      let readHandle ← Task.Async.spawn do
        let push ← Task.Async.push
        Task.Join.resolve gate.cell push ()
        capture (AmqpLeanIn.Channel.readExact channel withheldReadCount options)
      let _ ← Task.Async.await gate
      settleReadSetup e
      interrupt
      Task.Async.ofIO do
        peerIn.putStrLn "RELEASE"
        peerIn.flush
      let first ← Task.Async.await readHandle
      let (eof?, seen) ← Task.Async.ofIO (awaitLine peerOut "EOF" 10 #[])
      match eof? with
      | none =>
          sayA s!"{id}|setup-failed|peer-did-not-report-release-teardown|first={outcomeWord first}|seen={showSeen seen}"
          pure 2
      | some _ =>
          if seen.contains "RELEASE invalid" then
            sayA s!"{id}|setup-failed|peer-rejected-release|first={outcomeWord first}|seen={showSeen seen}"
            pure 2
          else do
            let later ← capture (AmqpLeanIn.Channel.readExact channel 1 {})
            closeQuietly channel
            let expectedFirst := if id == "F24" then "net.deadline" else "net.cancelled"
            let firstOk := match first with
              | .error err => if id == "F24" then isDeadline err else isCancelled err
              | .ok _ => false
            let laterOk := match later with
              | .error err => isClosed err
              | .ok _ => false
            if firstOk && laterOk then
              sayA s!"{id}|ok|first=error({expectedFirst})|later=error(net.closed)"
              pure 0
            else do
              let laterText := match later with
                | .error err => s!"error({errorWord err})"
                | .ok bytes => s!"ok({bytes.size})"
              sayA s!"{id}|assertion-failed|first=expected=error({expectedFirst})|observed={outcomeWord first}|later=expected=error(net.closed)|observed={laterText}"
              pure 1

/-- F33: read a peer line without blocking the carrier. The spawned public
`connect` task keeps the carrier while the caller waits for the handshake
gate, so the blocking read runs on a stock thread and its completion resumes
the computation through the leaf seam. -/
private def f33AwaitPeerLine (hooks : Runtime.Hooks) (out : IO.FS.Handle)
    (tag : String) (fuel : Nat) (seen : Array String) :
    Task.Async (Option String × Array String) := do
  let t ← IO.asTask (awaitLine out tag fuel seen) _root_.Task.Priority.dedicated
  Runtime.awaitTask hooks t

/-- F33: resolve the caller's stop handle after the peer has observed the
ClientHello. -/
private def f33ResolveStop (stop : Task.Task Unit) : Task.Async Unit := do
  let push ← Task.Async.push
  Task.Join.resolve stop.cell push ()

/-- F33: a stop resolved while the TLS handshake is still in flight cancels
the connection attempt. The peer withholds its handshake flight, so the
public `connect` task must stay pending until `RELEASE`; the caller records
whether it did, releases the handshake regardless, and asserts the typed
cancellation and the peer's clean TLS EOF on the same connection. A public
result before `RELEASE` or a handshake aborted after the stop fails the
assertion, and the release/teardown path still runs so that failure is
observed rather than mistaken for setup. An unexpected Channel is closed
through the public boundary before the typed result is asserted. -/
private def f33Program (hooks : Runtime.Hooks)
    (peerIn peerOut : IO.FS.Handle) (port : UInt16) : Task.Async UInt32 := do
  let cell ← Task.Join.new (α := Unit)
  let token ← Task.Cancel.new
  let stop : Task.Task Unit := ⟨cell, token⟩
  let connectHandle ← Task.Async.spawn
    (capture (AmqpLeanIn.Channel.connect "127.0.0.1" port
      { caFile := some "fixtures/trusted-ca.pem", stop := some stop }))
  let (hello?, seen1) ← f33AwaitPeerLine hooks peerOut "CLIENT_HELLO" 10 #[]
  match hello? with
  | none =>
      sayA s!"F33|setup-failed|peer-did-not-observe-client-hello|seen={showSeen seen1}"
      pure 2
  | some helloLine =>
      if helloLine != "CLIENT_HELLO" then do
        sayA s!"F33|setup-failed|peer-client-hello-report-invalid|line={helloLine}|seen={showSeen seen1}"
        pure 2
      else do
        f33ResolveStop stop
        let early? ← Task.Async.ofIO connectHandle.cell.value?
        -- Release the withheld flight even when the task has already
        -- resolved, so the peer reaches its terminal report.
        Task.Async.ofIO do
          peerIn.putStrLn "RELEASE"
          peerIn.flush
        let result ← Task.Async.await connectHandle
        let _ ← match result with
          | .ok channel => closeQuietly channel
          | .error _ => pure ()
        let (closeLine?, seen2) ← f33AwaitPeerLine hooks peerOut "CLOSE " 10 seen1
        let resultText : String := match result with
          | .error err => s!"error({errorWord err})"
          | .ok _ => "ok(channel)"
        let typedOk : Bool := match result with
          | .error err => isCancelled err
          | .ok _ => false
        let early := early?.isSome
        let peerAborted := seen2.contains "HANDSHAKE fail"
        let closeBad := match closeLine? with
          | some closeLine => closeLine != "CLOSE clean extra=0"
          | none => false
        if seen2.contains "RELEASE invalid" then do
          sayA s!"F33|setup-failed|peer-rejected-release|result={resultText}|seen={showSeen seen2}"
          pure 2
        else if early || !typedOk || peerAborted || closeBad then do
          let pendingText := if early then "resolved-before-release" else "pending"
          sayA s!"F33|assertion-failed|result=expected=error(net.cancelled)|observed={resultText}|pending=expected-pending|observed={pendingText}|peer={closeLine?.getD "<missing>"}|seen={showSeen seen2}"
          pure 1
        else
          match closeLine? with
          | none =>
              sayA s!"F33|setup-failed|peer-did-not-report-terminal-close|result={resultText}|seen={showSeen seen2}"
              pure 2
          | some closeLine =>
              sayA s!"F33|ok|result=error(net.cancelled)|peer={closeLine}"
              pure 0

/-- F36: a public close of a live channel whose fixed 64 KiB write is still in
flight reports the stream's own `.tls.io` failure. The constrained peer has
reported its prefix and stopped reading, so the writer admission stays held and
the stream's close cannot become quiet; the channel's retained TCP client is
still on a live loop, so its typed close is an idempotent success and the
stream's failure is not reclassified as `.net.closed`. The peer is released with
`DRAIN` only after the close returns, so its terminal report cannot precede the
result. The pending write's own outcome is not this scenario's assertion. -/
private def liveCloseProgram (hooks : Runtime.Hooks)
    (peerIn peerOut : IO.FS.Handle) (port : UInt16) : Task.Async UInt32 := do
  let payload := writePayload
  match ← capture (AmqpLeanIn.Channel.connect "127.0.0.1" port
      { caFile := some "fixtures/trusted-ca.pem" }) with
  | .error err =>
      sayA s!"F36|setup-failed|connect={errorWord err}"
      pure 2
  | .ok channel =>
      let writeHandle ← Task.Async.spawn
        (capture (AmqpLeanIn.Channel.write channel payload {}))
      let (prefixLine?, seen1) ← awaitPeerLine hooks peerOut "PREFIX " 10 #[]
      match prefixLine? with
      | none =>
          closeQuietly channel
          sayA s!"F36|setup-failed|peer-did-not-report-prefix|seen={showSeen seen1}"
          pure 2
      | some prefixLine =>
          let expectedPrefix := hexOf (payload.extract 0 backpressurePrefixLength)
          if lineValue prefixLine != expectedPrefix then
            closeQuietly channel
            sayA s!"F36|setup-failed|prefix-mismatch|peer={lineValue prefixLine}|caller={expectedPrefix}"
            pure 2
          else
            match ← Task.Async.ofIO writeHandle.cell.value? with
            | some _ =>
                closeQuietly channel
                sayA "F36|setup-failed|write-task-resolved-before-close"
                pure 2
            | none =>
                let closeResult ← capture (AmqpLeanIn.Channel.close channel)
                let _ ← Task.Async.await writeHandle
                Task.Async.ofIO do
                  peerIn.putStrLn "DRAIN"
                  peerIn.flush
                let (closeLine?, seen2) ← awaitPeerLine hooks peerOut "CLOSE " 10 seen1
                let closeText := writeOutcome closeResult
                let closeOk := match closeResult with
                  | .error err => isTlsIo err
                  | .ok () => false
                if closeOk then do
                  match closeLine? with
                  | some line =>
                      sayA s!"F36|ok|close=error(tls.io)|peer={line}"
                      pure 0
                  | none =>
                      sayA s!"F36|setup-failed|peer-did-not-report-terminal-close|close=error(tls.io)|seen={showSeen seen2}"
                      pure 2
                else do
                  sayA s!"F36|assertion-failed|close=expected=error(tls.io)|observed={closeText}|peer={closeLine?.getD "<missing>"}"
                  pure 1

/-- F37: after a live channel's pending public write fails with the stream's
own `.tls.io` following an abortive peer reset, that same channel is terminal:
the immediately following zero-length public read reports `.net.closed`. The
peer reports its accepted socket's receive buffer, the kernel's send-buffer
cap, and a fixed prefix while the capacity-sized write is still pending, then
resets after `ABORT`. No `Channel.close` runs before the zero-length read, so
it observes only the write-failure lifecycle. The caller consumes the reported
capacities and never reads the filesystem. -/
private def f37Program (hooks : Runtime.Hooks)
    (peerIn peerOut : IO.FS.Handle) (port : UInt16) : Task.Async UInt32 := do
  match ← capture (AmqpLeanIn.Channel.connect "127.0.0.1" port
      { caFile := some "fixtures/trusted-ca.pem" }) with
  | .error err =>
      sayA s!"F37|setup-failed|connect={errorWord err}"
      pure 2
  | .ok channel =>
      let (rcvbufLine?, seen1) ← awaitPeerLine hooks peerOut "RCVBUF " 10 #[]
      match rcvbufLine? with
      | none =>
          closeQuietly channel
          sayA s!"F37|setup-failed|peer-did-not-report-rcvbuf|seen={showSeen seen1}"
          pure 2
      | some rcvbufLine =>
          match (lineValue rcvbufLine).toNat? with
          | none =>
              closeQuietly channel
              sayA s!"F37|setup-failed|rcvbuf-invalid|line={rcvbufLine}|seen={showSeen seen1}"
              pure 2
          | some reported =>
              if reported == 0 || reported < resetConfiguredRcvbuf then
                closeQuietly channel
                sayA s!"F37|setup-failed|rcvbuf-constraint|expected=>={resetConfiguredRcvbuf}|observed={reported}"
                pure 2
              else do
                let (sndcapLine?, seenS) ← awaitPeerLine hooks peerOut "SNDCAP " 10 seen1
                match sndcapLine? with
                | none =>
                    closeQuietly channel
                    sayA s!"F37|setup-failed|peer-did-not-report-sndcap|seen={showSeen seenS}"
                    pure 2
                | some sndcapLine =>
                    match (lineValue sndcapLine).toNat? with
                    | none =>
                        closeQuietly channel
                        sayA s!"F37|setup-failed|sndcap-invalid|line={sndcapLine}"
                        pure 2
                    | some sndCap =>
                        if sndCap == 0 then
                          closeQuietly channel
                          sayA "F37|setup-failed|sndcap-invalid|field=0"
                          pure 2
                        else do
                          let recvCap := 2 * reported
                          let payload := resetPayload (sndCap + recvCap + resetMinimumMargin)
                          let expectedPrefix := hexOf (payload.extract 0 resetPrefixLength)
                          let writeHandle ← Task.Async.spawn
                            (capture (AmqpLeanIn.Channel.write channel payload {}))
                          let (prefixLine?, seen2) ← awaitPeerLine hooks peerOut "PREFIX " 10 seenS
                          match prefixLine? with
                          | none =>
                              closeQuietly channel
                              sayA s!"F37|setup-failed|peer-did-not-report-prefix|seen={showSeen seen2}"
                              pure 2
                          | some prefixLine =>
                              if lineValue prefixLine != expectedPrefix then
                                closeQuietly channel
                                sayA s!"F37|setup-failed|prefix-mismatch|peer={lineValue prefixLine}|caller={expectedPrefix}"
                                pure 2
                              else
                                match ← Task.Async.ofIO writeHandle.cell.value? with
                                | some _ =>
                                    closeQuietly channel
                                    sayA "F37|assertion-failed|write-resolved-before-abort"
                                    pure 1
                                | none =>
                                    Task.Async.ofIO do
                                      peerIn.putStrLn "ABORT"
                                      peerIn.flush
                                    let (abortLine?, seen3) ← awaitPeerLine hooks peerOut "ABORTED" 10 seen2
                                    let first ← Task.Async.await writeHandle
                                    let probe ← capture (AmqpLeanIn.Channel.readExact channel 0 {})
                                    closeQuietly channel
                                    let firstOk := match first with
                                      | .error err => isTlsIo err
                                      | .ok () => false
                                    let probeOk := match probe with
                                      | .error err => isClosed err
                                      | .ok _ => false
                                    let firstText := writeOutcome first
                                    let probeText := outcomeWord probe
                                    if abortLine?.isNone then
                                      sayA s!"F37|setup-failed|peer-did-not-report-abort|first={firstText}|probe={probeText}|seen={showSeen seen3}"
                                      pure 2
                                    else if firstOk && probeOk then
                                      sayA "F37|ok|first=error(tls.io)|probe=error(net.closed)|peer=ABORTED"
                                      pure 0
                                    else
                                      sayA s!"F37|assertion-failed|first=expected=error(tls.io)|observed={firstText}|probe=expected=error(net.closed)|observed={probeText}|peer=ABORTED"
                                      pure 1

/-- F38: a public close that wins the channel's terminal claim while a
capacity-bound public write is still in flight is that write's only teardown.
The caller awaits the public close before it sends `ABORT`, so the close owns
the channel's terminal claim before any send failure is observed or handled;
the losing write must report `.net.closed` rather than the `.tls.io` its own
send failure would otherwise carry. The close's own result is control: it is
recorded in the result line and never asserted. -/
private def f38Program (hooks : Runtime.Hooks)
    (peerIn peerOut : IO.FS.Handle) (port : UInt16) : Task.Async UInt32 := do
  match ← capture (AmqpLeanIn.Channel.connect "127.0.0.1" port
      { caFile := some "fixtures/trusted-ca.pem" }) with
  | .error err =>
      sayA s!"F38|setup-failed|connect={errorWord err}"
      pure 2
  | .ok channel =>
      let (rcvbufLine?, seen1) ← awaitPeerLine hooks peerOut "RCVBUF " 10 #[]
      match rcvbufLine? with
      | none =>
          closeQuietly channel
          sayA s!"F38|setup-failed|peer-did-not-report-rcvbuf|seen={showSeen seen1}"
          pure 2
      | some rcvbufLine =>
          match (lineValue rcvbufLine).toNat? with
          | none =>
              closeQuietly channel
              sayA s!"F38|setup-failed|rcvbuf-invalid|line={rcvbufLine}|seen={showSeen seen1}"
              pure 2
          | some reported =>
              if reported == 0 || reported < resetConfiguredRcvbuf then
                closeQuietly channel
                sayA s!"F38|setup-failed|rcvbuf-constraint|expected=>={resetConfiguredRcvbuf}|observed={reported}"
                pure 2
              else do
                let (sndcapLine?, seenS) ← awaitPeerLine hooks peerOut "SNDCAP " 10 seen1
                match sndcapLine? with
                | none =>
                    closeQuietly channel
                    sayA s!"F38|setup-failed|peer-did-not-report-sndcap|seen={showSeen seenS}"
                    pure 2
                | some sndcapLine =>
                    match (lineValue sndcapLine).toNat? with
                    | none =>
                        closeQuietly channel
                        sayA s!"F38|setup-failed|sndcap-invalid|line={sndcapLine}"
                        pure 2
                    | some sndCap =>
                        if sndCap == 0 then
                          closeQuietly channel
                          sayA "F38|setup-failed|sndcap-invalid|field=0"
                          pure 2
                        else do
                          let recvCap := 2 * reported
                          let payload := resetPayload (sndCap + recvCap + resetMinimumMargin)
                          let expectedPrefix := hexOf (payload.extract 0 resetPrefixLength)
                          let writeHandle ← Task.Async.spawn
                            (capture (AmqpLeanIn.Channel.write channel payload {}))
                          let (prefixLine?, seen2) ← awaitPeerLine hooks peerOut "PREFIX " 10 seenS
                          match prefixLine? with
                          | none =>
                              closeQuietly channel
                              sayA s!"F38|setup-failed|peer-did-not-report-prefix|seen={showSeen seen2}"
                              pure 2
                          | some prefixLine =>
                              if lineValue prefixLine != expectedPrefix then
                                closeQuietly channel
                                sayA s!"F38|setup-failed|prefix-mismatch|peer={lineValue prefixLine}|caller={expectedPrefix}"
                                pure 2
                              else
                                match ← Task.Async.ofIO writeHandle.cell.value? with
                                | some _ =>
                                    closeQuietly channel
                                    sayA "F38|setup-failed|write-resolved-before-close"
                                    pure 2
                                | none => do
                                    -- The close is awaited before `ABORT` is
                                    -- written, so it owns the terminal claim
                                    -- before any send failure is observed or
                                    -- handled.
                                    let closeResult ← capture (AmqpLeanIn.Channel.close channel)
                                    Task.Async.ofIO do
                                      peerIn.putStrLn "ABORT"
                                      peerIn.flush
                                    let (abortLine?, seen3) ← awaitPeerLine hooks peerOut "ABORTED" 10 seen2
                                    let writeResult ← Task.Async.await writeHandle
                                    let closeText := writeOutcome closeResult
                                    let writeText := writeOutcome writeResult
                                    let writeOk := match writeResult with
                                      | .error err => isClosed err
                                      | .ok () => false
                                    if abortLine?.isNone then
                                      sayA s!"F38|setup-failed|peer-did-not-report-abort|write={writeText}|close={closeText}|seen={showSeen seen3}"
                                      pure 2
                                    else if writeOk then
                                      sayA s!"F38|ok|write=error(net.closed)|close={closeText}|peer=ABORTED"
                                      pure 0
                                    else
                                      sayA s!"F38|assertion-failed|write=expected=error(net.closed)|observed={writeText}|close={closeText}|peer=ABORTED"
                                      pure 1

private def spawnPeer (args : Array String) : IO (IO.Process.Child
    { stdin := .piped, stdout := .piped, stderr := .inherit }) :=
  IO.Process.spawn {
    cmd := "python3"
    args := args
    stdin := .piped
    stdout := .piped
    stderr := .inherit : IO.Process.SpawnArgs }

private def runExchange (e : Exe) : IO UInt32 := do
  let child ← spawnPeer #["peer.py", "tls-exchange",
    "fixtures/trusted-leaf.pem", "fixtures/trusted-leaf-key.pem"]
  let ready ← child.stdout.getLine
  match parseReady ready with
  | none =>
      IO.println s!"F21|setup-failed|peer-not-ready|line={ready}"
      child.kill
      let _ ← child.wait
      return 2
  | some port =>
      let rc ← Runtime.run e (f21Program child.stdout port)
      Runtime.Io.stop
      child.kill
      let _ ← child.wait
      return rc

private def runTruncate (e : Exe) : IO UInt32 := do
  let child ← spawnPeer #["peer.py", "tls-truncate",
    "fixtures/trusted-leaf.pem", "fixtures/trusted-leaf-key.pem"]
  let ready ← child.stdout.getLine
  match parseReady ready with
  | none =>
      IO.println s!"F28|setup-failed|peer-not-ready|line={ready}"
      child.kill
      let _ ← child.wait
      return 2
  | some port =>
      let rc ← Runtime.run e (f28Program child.stdout port)
      Runtime.Io.stop
      child.kill
      let _ ← child.wait
      return rc


private def runClose (e : Exe) (id : String) : IO UInt32 := do
  let peerArgs :=
    if id == "F27" then
      #["peer.py", "tls-close", "fixtures/trusted-leaf.pem",
        "fixtures/trusted-leaf-key.pem", toString sentinelPayload.size]
    else
      #["peer.py", "tls-close", "fixtures/trusted-leaf.pem",
        "fixtures/trusted-leaf-key.pem"]
  let child ← spawnPeer peerArgs
  let ready ← child.stdout.getLine
  match parseReady ready with
  | none =>
      IO.println s!"{id}|setup-failed|peer-not-ready|line={ready}"
      child.kill
      let _ ← child.wait
      return 2
  | some port =>
      let rc ←
        if id == "F26" then Runtime.run e (f26Program child.stdout port)
        else Runtime.run e (f27Program child.stdout port)
      Runtime.Io.stop
      child.kill
      let _ ← child.wait
      return rc

private def runReleased (e : Exe) (id : String) : IO UInt32 := do
  let child ← spawnPeer #["peer.py", "tls-close", "fixtures/trusted-leaf.pem",
    "fixtures/trusted-leaf-key.pem"]
  let ready ← child.stdout.getLine
  match parseReady ready with
  | none =>
      IO.println s!"{id}|setup-failed|peer-not-ready|line={ready}"
      child.kill
      let _ ← child.wait
      return 2
  | some port =>
      -- No listener is bound before either entry, so each `Runtime.run` takes
      -- its fresh branch and releases the loop it created on return.
      let given ← Runtime.run e (releasedGivenProgram id child.stdout port)
      match given with
      | none =>
          Runtime.Io.stop
          child.kill
          let _ ← child.wait
          return 2
      | some channel =>
          let rc ←
            if id == "F34" then Runtime.run e (releasedCloseProgram channel)
            else Runtime.run e (releasedWriteProgram channel)
          Runtime.Io.stop
          child.kill
          let _ ← child.wait
          return rc

private def runTlsRefusal (e : Exe) (id mode cert key host : String) : IO UInt32 := do
  let child ← spawnPeer #["peer.py", mode, cert, key]
  let ready ← child.stdout.getLine
  match parseReady ready with
  | none =>
      IO.println s!"{id}|setup-failed|peer-not-ready|line={ready}"
      child.kill
      let _ ← child.wait
      return 2
  | some port =>
      let options : AmqpLeanIn.Channel.ConnectOptions :=
        { caFile := some "fixtures/trusted-ca.pem" }
      let rc ← Runtime.run e (tlsRefusalProgram id host port options)
      Runtime.Io.stop
      child.kill
      let _ ← child.wait
      return rc

private def runPlainOption (e : Exe) (id : String) : IO UInt32 := do
  let child ← spawnPeer #["peer.py", "plain"]
  let ready ← child.stdout.getLine
  match parseReady ready with
  | none =>
      IO.println s!"{id}|setup-failed|peer-not-ready|line={ready}"
      child.kill
      let _ ← child.wait
      return 2
  | some port =>
      let rc ←
        if id == "F31" then
          Runtime.run e (optionRefusalProgram "F31" port
            { timeout := some (Std.Time.Millisecond.Offset.ofNat 0) } isDeadline "net.deadline")
        else do
          let cell ← Task.Join.resolved ()
          let token ← Task.Cancel.new
          let stop : Task.Task Unit := ⟨cell, token⟩
          Runtime.run e (optionRefusalProgram "F32" port { stop := some stop } isCancelled "net.cancelled")
      Runtime.Io.stop
      child.kill
      let _ ← child.wait
      return rc

private def runReadInterruption (e : Exe) (id : String) : IO UInt32 := do
  let child ← spawnPeer #["peer.py", "tls-withhold",
    "fixtures/trusted-leaf.pem", "fixtures/trusted-leaf-key.pem"]
  let ready ← child.stdout.getLine
  match parseReady ready with
  | none =>
      IO.println s!"{id}|setup-failed|peer-not-ready|line={ready}"
      child.kill
      let _ ← child.wait
      return 2
  | some port =>
      -- A listener bound before `Runtime.run` keeps that entry on the
      -- default-context `blockOnIo` driver, which is the shape the TLS pump's
      -- live stall clock is built for.
      let _listener ← Runtime.Listener.bind (Runtime.loopback 0)
      let rc ←
        if id == "F24" then do
          let hc ← Runtime.HarnessClock.new
          let clock := Runtime.HarnessClock.clock hc
          let options : AmqpLeanIn.Channel.OperationOptions :=
            { timeout := some (Std.Time.Millisecond.Offset.ofNat 1000) }
          Runtime.run e (interruptedReadProgram e id child.stdin child.stdout port
            options (some clock) (advancePastDeadline hc))
        else do
          let cell ← Task.Join.new (α := Unit)
          let token ← Task.Cancel.new
          let stop : Task.Task Unit := ⟨cell, token⟩
          let options : AmqpLeanIn.Channel.OperationOptions := { stop := some stop }
          Runtime.run e (interruptedReadProgram e id child.stdin child.stdout port
            options none (resolveStop stop))
      Runtime.Io.stop
      child.kill
      let _ ← child.wait
      return rc

private def runBackpressure (e : Exe) (id : String) : IO UInt32 := do
  let child ← spawnPeer #["peer.py", "tls-backpressure",
    "fixtures/trusted-leaf.pem", "fixtures/trusted-leaf-key.pem"]
  let ready ← child.stdout.getLine
  match parseReady ready with
  | none =>
      IO.println s!"{id}|setup-failed|peer-not-ready|line={ready}"
      child.kill
      let _ ← child.wait
      return 2
  | some port =>
      let hooks ← Runtime.Hooks.new
      -- A listener bound before `Runtime.run` keeps that entry on the
      -- default-context `blockOnIo` driver, the shape the TLS pump expects.
      let _listener ← Runtime.Listener.bind (Runtime.loopback 0)
      let rc ←
        if id == "F29" then do
          let (clock, fire) ← newTriggerClock
          let options : AmqpLeanIn.Channel.OperationOptions :=
            { timeout := some (Std.Time.Millisecond.Offset.ofNat 1000) }
          Runtime.run e (backpressureProgram hooks id child.stdin child.stdout port
            options (some clock) (Task.Async.ofIO fire))
        else do
          let cell ← Task.Join.new (α := Unit)
          let token ← Task.Cancel.new
          let stop : Task.Task Unit := ⟨cell, token⟩
          let options : AmqpLeanIn.Channel.OperationOptions := { stop := some stop }
          Runtime.run e (backpressureProgram hooks id child.stdin child.stdout port
            options none (resolveStop stop))
      Runtime.Io.stop
      child.kill
      let _ ← child.wait
      return rc

private def runLiveClose (e : Exe) : IO UInt32 := do
  let child ← spawnPeer #["peer.py", "tls-backpressure",
    "fixtures/trusted-leaf.pem", "fixtures/trusted-leaf-key.pem"]
  let ready ← child.stdout.getLine
  match parseReady ready with
  | none =>
      IO.println s!"F36|setup-failed|peer-not-ready|line={ready}"
      child.kill
      let _ ← child.wait
      return 2
  | some port =>
      let hooks ← Runtime.Hooks.new
      -- A listener bound before `Runtime.run` keeps that entry on the
      -- default-context `blockOnIo` driver, the shape the TLS pump expects
      -- while a public close races an in-flight write on the same live loop.
      let _listener ← Runtime.Listener.bind (Runtime.loopback 0)
      let rc ← Runtime.run e (liveCloseProgram hooks child.stdin child.stdout port)
      Runtime.Io.stop
      child.kill
      let _ ← child.wait
      return rc

private def runReset (e : Exe) (id : String)
    (program : Runtime.Hooks → IO.FS.Handle → IO.FS.Handle → UInt16 →
      Task.Async UInt32) : IO UInt32 := do
  let child ← spawnPeer #["peer.py", "tls-reset",
    "fixtures/trusted-leaf.pem", "fixtures/trusted-leaf-key.pem"]
  let ready ← child.stdout.getLine
  match parseReady ready with
  | none =>
      IO.println s!"{id}|setup-failed|peer-not-ready|line={ready}"
      child.kill
      let _ ← child.wait
      return 2
  | some port =>
      let hooks ← Runtime.Hooks.new
      -- A listener bound before `Runtime.run` keeps that entry on the
      -- default-context `blockOnIo` driver, so the loop stays live through the
      -- pending write, the peer's reset, and the terminal operation that
      -- follows it.
      let _listener ← Runtime.Listener.bind (Runtime.loopback 0)
      let rc ← Runtime.run e (program hooks child.stdin child.stdout port)
      Runtime.Io.stop
      child.kill
      let _ ← child.wait
      return rc

private def runConnectStop (e : Exe) : IO UInt32 := do
  let child ← spawnPeer #["peer.py", "tls-hello-gate",
    "fixtures/trusted-leaf.pem", "fixtures/trusted-leaf-key.pem"]
  let ready ← child.stdout.getLine
  match parseReady ready with
  | none =>
      IO.println s!"F33|setup-failed|peer-not-ready|line={ready}"
      child.kill
      let _ ← child.wait
      return 2
  | some port =>
      let hooks ← Runtime.Hooks.new
      -- A listener bound before `Runtime.run` keeps that entry on the
      -- default-context `blockOnIo` driver, the shape the pending TLS
      -- handshake needs while the caller waits for the peer's gate.
      let _listener ← Runtime.Listener.bind (Runtime.loopback 0)
      let rc ← Runtime.run e (f33Program hooks child.stdin child.stdout port)
      Runtime.Io.stop
      child.kill
      let _ ← child.wait
      return rc

private def runCase (case : String) : IO UInt32 := do
  let e ← Sched.Executor.new LeanIn.Task.Item 256 1
  let rc ← match case with
    | "F21" => runExchange e
    | "F22" => runTlsRefusal e "F22" "tls-handshake" "fixtures/untrusted-leaf.pem" "fixtures/untrusted-leaf-key.pem" "127.0.0.1"
    | "F23" => runTlsRefusal e "F23" "tls-handshake-localhost" "fixtures/mismatch-leaf.pem" "fixtures/mismatch-leaf-key.pem" "localhost"
    | "F24" => runReadInterruption e "F24"
    | "F25" => runReadInterruption e "F25"
    | "F26" => runClose e "F26"
    | "F27" => runClose e "F27"
    | "F28" => runTruncate e
    | "F29" => runBackpressure e "F29"
    | "F30" => runBackpressure e "F30"
    | "F31" => runPlainOption e "F31"
    | "F32" => runPlainOption e "F32"
    | "F33" => runConnectStop e
    | "F34" => runReleased e "F34"
    | "F35" => runReleased e "F35"
    | "F36" => runLiveClose e
    | "F37" => runReset e "F37" f37Program
    | "F38" => runReset e "F38" f38Program
    | other => do
        IO.eprintln s!"driver|setup-failed|unknown-case|{other}"
        pure 2
  return rc

end F2Driver

open F2Driver

def main : IO UInt32 := do
  match ← IO.getEnv "F2_CASE" with
  | none =>
      IO.eprintln "driver|setup-failed|F2_CASE is not set"
      return 2
  | some case =>
      try
        runCase case
      catch err =>
        IO.eprintln s!"driver|setup-failed|{err}"
        return 2
