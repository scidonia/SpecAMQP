import AmqpLeanIn.Client
import LeanIn.Runtime.Net

/-!
# Client contract caller

`A1_CASE` selects one scenario. The driver starts the independent loopback peer
from `peer.py`, waits for its `READY` line, drives the public
`AmqpLeanIn.Client` boundary, and asserts the scenario's `Then`. Exit status 0
is the scenario holding, 1 is its own `Then` failing, and 2 is a setup failure
that never reached the assertion.

The peer owns no assertion. It reports the Transfer and message it parsed from
the caller's bytes, the message it sent in answer, and the frames it saw while
the exchange completed. The caller binds those reports to its own message
values, so neither relation is inferred from text the caller produced.

The caller is interpreted with the built package modules (`lean --run`), not
compiled into a native executable. The scenarios that need a clock under the
caller's control — C1a and C1d's cancelled connect — inject `HarnessClock`; the
others' peer socket timeouts bound liveness only, and no assertion reads elapsed
time.
-/

open LeanIn

namespace A1Driver

private abbrev Exe := Runtime.Executor 256

private def sayA (line : String) : Task.Async Unit :=
  Task.Async.ofIO (IO.println line)

/-- The underlying `Except` of a client computation, so the caller can branch on
the constructor it observed without inspecting diagnostics. -/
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

/-- The client's typed failure, rendered by constructor only. -/
private def clientErrorWord : AmqpLeanIn.Client.Error → String
  | .transport error => s!"transport({errorWord error})"
  | .closed => "closed"
  | .authentication mechanism outcome => s!"authentication({mechanism},{outcome})"
  | .config => "config"
  | .protocol condition reasonClass _ => s!"protocol({condition},{reasonClass})"

/-- The client's typed failure in full, including a protocol refusal's diagnostic
message. `AmqpLeanIn.Client.Error` carries no `BEq`, so the close path compares
this rendered form rather than a projection that would drop the message. -/
private def clientErrorText : AmqpLeanIn.Client.Error → String
  | .transport error => s!"transport({errorWord error})"
  | .closed => "closed"
  | .authentication mechanism outcome => s!"authentication({mechanism},{outcome})"
  | .config => "sasl plain credentials incomplete"
  | .protocol condition reasonClass message =>
      s!"protocol({condition},{reasonClass},{message})"

private def isTransportDeadline : AmqpLeanIn.Client.Error → Bool
  | .transport (.net .deadline) => true
  | _ => false

private def isTransportCancelled : AmqpLeanIn.Client.Error → Bool
  | .transport (.net .cancelled) => true
  | _ => false

/-- The conditions the wire and field refusals carry, read from the declared
surface rather than typed here. -/
private def framingErrorCondition : String := SpecAMQP.Spec.Connection.framingError
private def illegalStateCondition : String := SpecAMQP.Client.Session.illegalStateCondition
private def invalidFieldCondition : String := SpecAMQP.Client.Session.invalidFieldCondition

private def isProtocol (condition reasonClass : String) :
    AmqpLeanIn.Client.Error → Bool
  | .protocol actualCondition actualReasonClass _ =>
      actualCondition == condition && actualReasonClass == reasonClass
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

/-- Decode a lowercase hex payload the peer reported, so the caller compares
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

/-- C1's caller message payload and the peer's distinct response. Both are
fixed, and they differ, so the response relation cannot be satisfied by an echo
of the request. -/
private def requestOctets : SpecAMQP.Harness.Octets := "A1:C1:request".toUTF8.data
private def responseOctets : SpecAMQP.Harness.Octets := "A1:C1:response".toUTF8.data

/-- The Data-section descriptor the declared surface names, so the caller's
message is the format-0 Data section the peer parses rather than a value typed
from a code here. -/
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

/-- A fixed payload of `n` bytes, byte `i` being `(i * mul + add) mod 256`.
C2's two messages differ in both length and pattern. -/
private def patterned (n mul add : Nat) : SpecAMQP.Harness.Octets :=
  (List.range n).map (fun i => UInt8.ofNat ((i * mul + add) % 256)) |>.toArray

/-- A message's sections as the assertion line carries them: a Data section
shows its payload, and anything else shows its shape only. -/
private def sectionText : SpecAMQP.Spec.Codec.Value → String
  | .described _ (.binary payload) => s!"data({hexOf payload})"
  | .described _ _ => "described"
  | _ => "other"

private def sectionsText (sections : List SpecAMQP.Spec.Codec.Value) : String :=
  match sections with
  | [] => "<empty>"
  | _ => String.intercalate "," (sections.map sectionText)

/-- The fixed PEM set the Channel contracts already use, read-only. -/
private def caFile : System.FilePath := "../channel/fixtures/trusted-ca.pem"
private def peerCert : String := "../channel/fixtures/trusted-leaf.pem"
private def peerKey : String := "../channel/fixtures/trusted-leaf-key.pem"

private def closeClientQuietly (client : AmqpLeanIn.Client.Client) : Task.Async Unit := do
  let _ ← capture (AmqpLeanIn.Client.close client)
  pure ()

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

/-- A peer-reported outbound message: the delivery-number and message-format the
frame carried, the octets of its Data sections, and the count of non-Data
sections. -/
private structure PeerOutbound where
  deliveryId : Nat
  format : String
  payload : String
  otherSections : String

private def parseOutbound (line : String) : Option PeerOutbound :=
  match lineFields line with
  | "OUTBOUND" :: id :: _tag :: format :: data :: others :: _ =>
      match id.toNat? with
      | some id => some { deliveryId := id, format, payload := data, otherSections := others }
      | none => none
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

/-- A task handle whose cell nobody has resolved yet. -/
private def newGate : IO (Task.Task Unit) := do
  let cell ← Task.Join.new (α := Unit)
  let token ← Task.Cancel.new
  return ⟨cell, token⟩

/-- Wait until every step already queued ahead of this one has run. A normal
priority task is enqueued in the worker's FIFO ring, behind anything the
connection's setup queued while it suspended; awaiting it therefore drains that
setup before the caller supplies its release. -/
private def settleReadSetup (e : Exe) : Task.Async Unit := do
  let turn ← Runtime.spawn e Runtime.Priority.normal (pure ())
  Task.Async.await turn

/-- Schedule a test-owned trigger on the clock and advance to it. The trigger
is needed because an implementation that ignores the budget arms no deadline of
its own; the advance still moves the clock past the claimed budget. -/
private def advancePastDeadline (hc : Runtime.HarnessClock) : Task.Async Unit := do
  let clock := Runtime.HarnessClock.clock hc
  let cancel ← Task.Cancel.new
  clock.schedule (Std.Time.Millisecond.Offset.ofNat 2000) cancel (pure ())
  let _ ← Runtime.HarnessClock.advance hc
  pure ()

/-- C1: a loopback exchange carries the caller's message to the peer and a
distinct peer message back, with both relations bound to parsed values.

The outbound relation binds the peer's parsed delivery-id, message-format, Data
payload, and non-Data count to the caller's returned send result and supplied
message. The response relation parses the peer's same-run `INBOUND` payload and
requires the returned message to be exactly one Data section — the declared Data
descriptor — carrying that parsed payload. A missing exchange is a setup failure
because neither relation was reached. -/
private def c1Program (hooks : Runtime.Hooks) (peer : IO.FS.Handle)
    (_peerIn : IO.FS.Handle) (port : UInt16) (_hc : Runtime.HarnessClock) :
    Task.Async UInt32 := do
  match ← capture (AmqpLeanIn.Client.connect "127.0.0.1" port
      ({ caFile := some caFile } : AmqpLeanIn.Client.Options)) with
  | .error err =>
      sayA s!"C1|setup-failed|connect=error({clientErrorWord err})"
      pure 2
  | .ok client =>
      match ← capture (AmqpLeanIn.Client.send client (dataMessage requestOctets)) with
      | .error err =>
          closeClientQuietly client
          sayA s!"C1|setup-failed|send=error({clientErrorWord err})"
          pure 2
      | .ok sentId =>
          match ← capture (AmqpLeanIn.Client.receive client) with
          | .error err =>
              closeClientQuietly client
              sayA s!"C1|setup-failed|receive=error({clientErrorWord err})"
              pure 2
          | .ok received =>
              let (outbound?, seen1) ← awaitPeerLine hooks peer "OUTBOUND " 30 #[]
              let (inbound?, seen2) ← awaitPeerLine hooks peer "INBOUND " 30 seen1
              closeClientQuietly client
              match outbound?, inbound? with
              | some outbound, some inbound =>
                  match parseOutbound outbound, octetsOfHex ((lineFields inbound).getD 1 "") with
                  | some parsed, some peerSent =>
                      let expected := [dataSection peerSent]
                      if parsed.deliveryId != sentId then
                        sayA s!"C1|assertion-failed|outbound-delivery-id|peer={parsed.deliveryId}|caller={sentId}"
                        pure 1
                      else if parsed.format != "0" then
                        sayA s!"C1|assertion-failed|outbound-message-format|peer={parsed.format}|expected=0"
                        pure 1
                      else if parsed.payload != hexOf requestOctets then
                        sayA s!"C1|assertion-failed|outbound-message|peer={parsed.payload}|caller={hexOf requestOctets}"
                        pure 1
                      else if parsed.otherSections != "0" then
                        sayA s!"C1|assertion-failed|outbound-message-shape|peer-other-sections={parsed.otherSections}|expected=0"
                        pure 1
                      else if received.message.sections != expected then
                        sayA s!"C1|assertion-failed|response-message|caller={sectionsText received.message.sections}|peer=data({hexOf peerSent})"
                        pure 1
                      else do
                        sayA s!"C1|ok|outbound={parsed.payload}|delivery-id={parsed.deliveryId}|response=data({hexOf peerSent})"
                        pure 0
                  | _, _ =>
                      sayA s!"C1|setup-failed|peer-did-not-report-a-parsed-message|outbound={outbound}|seen={showSeen seen2}"
                      pure 2
              | _, _ =>
                  sayA s!"C1|setup-failed|peer-did-not-report-both-messages|seen={showSeen seen2}"
                  pure 2

/-- C1a: a connection whose peer never grants sender-link credit ends under the
supplied budget as the channel's typed deadline, and the zero-credit flow the
peer sent was processed before the deadline is decided.

The caller starts `connect` behind a gate, waits until the peer reports that it
saw the caller's receiver flow, drains the already-queued setup, releases the
peer to send its zero-credit flow and one inbound delivery, and waits until the
peer reports the disposition that proves the delivery — and so the flow before
it — was processed. Only then does it advance the injected clock past the
connection budget. A returned client is the scenario's own `Then` failing. -/
private def c1aProgram (e : Exe) (hooks : Runtime.Hooks) (peer : IO.FS.Handle)
    (peerIn : IO.FS.Handle) (port : UInt16) (hc : Runtime.HarnessClock) :
    Task.Async UInt32 := do
  let clock := Runtime.HarnessClock.clock hc
  let options : AmqpLeanIn.Client.Options :=
    { caFile := some caFile
      timeout := some (Std.Time.Millisecond.Offset.ofNat 1000)
      clock := some clock }
  let gate ← newGate
  let connectHandle ← Task.Async.spawn do
    let push ← Task.Async.push
    Task.Join.resolve gate.cell push ()
    capture (AmqpLeanIn.Client.connect "127.0.0.1" port options)
  let _ ← Task.Async.await gate
  let (ready?, seen1) ← awaitPeerLine hooks peer "READY_ZERO" 30 #[]
  match ready? with
  | none =>
      sayA s!"C1a|setup-failed|peer-did-not-report-the-caller-receiver-flow|seen={showSeen seen1}"
      pure 2
  | some _ =>
      settleReadSetup e
      Task.Async.ofIO do
        peerIn.putStrLn "FLOW"
        peerIn.flush
      let (processed?, seen2) ← awaitPeerLine hooks peer "ZERO_FLOW_PROCESSED" 30 seen1
      match processed? with
      | none =>
          sayA s!"C1a|setup-failed|peer-did-not-report-the-processed-zero-credit-flow|seen={showSeen seen2}"
          pure 2
      | some _ =>
          advancePastDeadline hc
          let result ← Task.Async.await connectHandle
          match result with
          | .ok client =>
              closeClientQuietly client
              sayA "C1a|assertion-failed|connect=expected=error(transport(net.deadline))|observed=ok(client)"
              pure 1
          | .error err =>
              if isTransportDeadline err then do
                sayA "C1a|ok|connect=error(transport(net.deadline))"
                pure 0
              else do
                sayA s!"C1a|assertion-failed|connect=expected=error(transport(net.deadline))|observed=error({clientErrorWord err})"
                pure 1

/-- C1d: a stop resolved during the credit wait cancels the connection. The
peer completes the zero-credit setup and the settled-disposition barrier, the
caller resolves `Options.stop`, and the peer then grants positive credit. The
wait observes the cancellation after that credit arrives, so a returned client
is the scenario's own `Then` failing. -/
private def c1dProgram (e : Exe) (hooks : Runtime.Hooks) (peer : IO.FS.Handle)
    (peerIn : IO.FS.Handle) (port : UInt16) (hc : Runtime.HarnessClock) :
    Task.Async UInt32 := do
  let clock := Runtime.HarnessClock.clock hc
  let stop ← newGate
  let options : AmqpLeanIn.Client.Options :=
    { caFile := some caFile
      timeout := some (Std.Time.Millisecond.Offset.ofNat 1000)
      clock := some clock
      stop := some stop }
  let gate ← newGate
  let connectHandle ← Task.Async.spawn do
    let push ← Task.Async.push
    Task.Join.resolve gate.cell push ()
    capture (AmqpLeanIn.Client.connect "127.0.0.1" port options)
  let _ ← Task.Async.await gate
  let (ready?, seen1) ← awaitPeerLine hooks peer "READY_ZERO" 30 #[]
  match ready? with
  | none =>
      sayA s!"C1d|setup-failed|peer-did-not-report-the-caller-receiver-flow|seen={showSeen seen1}"
      pure 2
  | some _ =>
      settleReadSetup e
      Task.Async.ofIO do
        peerIn.putStrLn "FLOW"
        peerIn.flush
      let (processed?, seen2) ← awaitPeerLine hooks peer "ZERO_FLOW_PROCESSED" 30 seen1
      match processed? with
      | none =>
          sayA s!"C1d|setup-failed|peer-did-not-report-the-processed-zero-credit-flow|seen={showSeen seen2}"
          pure 2
      | some _ =>
          let push ← Task.Async.push
          Task.Join.resolve stop.cell push ()
          Task.Async.ofIO do
            peerIn.putStrLn "CREDIT"
            peerIn.flush
          let result ← Task.Async.await connectHandle
          match result with
          | .ok client =>
              closeClientQuietly client
              sayA "C1d|assertion-failed|connect=expected=error(transport(net.cancelled))|observed=ok(client)"
              pure 1
          | .error err =>
              if isTransportCancelled err then do
                sayA "C1d|ok|connect=error(transport(net.cancelled))"
                pure 0
              else do
                sayA s!"C1d|assertion-failed|connect=expected=error(transport(net.cancelled))|observed=error({clientErrorWord err})"
                pure 1

/-- C1b: a Transfer that arrives on a channel this session did not map is
refused as a wire-level protocol failure, not delivered. The peer uses the
accepted sender handle 30 and a distinct payload, so a client that bypasses the
channel guard would hand that payload to `receive`. -/
private def c1bProgram (_hooks : Runtime.Hooks) (_peer : IO.FS.Handle)
    (_peerIn : IO.FS.Handle) (port : UInt16) (_hc : Runtime.HarnessClock) :
    Task.Async UInt32 := do
  match ← capture (AmqpLeanIn.Client.connect "127.0.0.1" port
      ({ caFile := some caFile } : AmqpLeanIn.Client.Options)) with
  | .error err =>
      sayA s!"C1b|setup-failed|connect=error({clientErrorWord err})"
      pure 2
  | .ok client =>
      match ← capture (AmqpLeanIn.Client.receive client) with
      | .error err =>
          closeClientQuietly client
          if isProtocol framingErrorCondition "illegalState" err then do
            sayA s!"C1b|ok|receive=error({clientErrorWord err})"
            pure 0
          else do
            sayA s!"C1b|assertion-failed|receive=expected=error(protocol({framingErrorCondition},illegalState))|observed=error({clientErrorWord err})"
            pure 1
      | .ok received =>
          closeClientQuietly client
          sayA s!"C1b|assertion-failed|receive=expected=error(protocol({framingErrorCondition},illegalState))|observed=delivered({sectionsText received.message.sections})"
          pure 1

/-- C1c: the peer's Begin carries `next-outgoing-id` 7, and the receiver flow
this client emits in answer must advertise that id as its own
`next-incoming-id`. The peer reports both parsed fields, so the caller binds the
relation between them rather than checking a token's presence. -/
private def c1cProgram (hooks : Runtime.Hooks) (peer : IO.FS.Handle)
    (_peerIn : IO.FS.Handle) (port : UInt16) (_hc : Runtime.HarnessClock) :
    Task.Async UInt32 := do
  match ← capture (AmqpLeanIn.Client.connect "127.0.0.1" port
      ({ caFile := some caFile } : AmqpLeanIn.Client.Options)) with
  | .error err =>
      sayA s!"C1c|setup-failed|connect=error({clientErrorWord err})"
      pure 2
  | .ok client =>
      let (begin?, seen1) ← awaitPeerLine hooks peer "BEGIN_SENT " 30 #[]
      let (flow?, seen2) ← awaitPeerLine hooks peer "RECEIVER_FLOW " 30 seen1
      closeClientQuietly client
      match begin?, flow? with
      | some beginLine, some flowLine =>
          let beginFields := lineFields beginLine
          let flowFields := lineFields flowLine
          match (beginFields.getD 1 "").toNat?, (flowFields.getD 1 "").toNat? with
          | some peerNextOutgoing, some flowNextIncoming =>
              if flowNextIncoming == peerNextOutgoing then do
                sayA s!"C1c|ok|begin-next-outgoing={peerNextOutgoing}|flow-next-incoming={flowNextIncoming}"
                pure 0
              else do
                sayA s!"C1c|assertion-failed|flow-next-incoming|peer-begin-next-outgoing={peerNextOutgoing}|observed={flowNextIncoming}|line={flowLine}"
                pure 1
          | _, _ =>
              sayA s!"C1c|setup-failed|peer-flow-fields-not-numeric|begin={beginLine}|flow={flowLine}"
              pure 2
      | _, _ =>
          sayA s!"C1c|setup-failed|peer-did-not-report-begin-and-receiver-flow|seen={showSeen seen2}"
          pure 2

private def sendOutcomeWord : Except AmqpLeanIn.Client.Error Nat → String
  | .ok id => s!"ok({id})"
  | .error err => s!"error({clientErrorWord err})"

/-- C2: two public send callers released together each produce one complete,
parseable message at the peer. The caller binds every returned delivery-id to
the peer-parsed message carrying that exact id, and each payload to its own
distinct input, in either order.

A peer that reports an unparseable frame, or fewer than two parsed messages, is
this scenario's own `Then` failing: the promise is complete messages at the
loopback boundary, so the caller records the peer's observation as the failure
rather than treating it as an unreached setup. -/
private def c2Program (hooks : Runtime.Hooks) (peer : IO.FS.Handle)
    (_peerIn : IO.FS.Handle) (port : UInt16) (_hc : Runtime.HarnessClock) :
    Task.Async UInt32 := do
  match ← capture (AmqpLeanIn.Client.connect "127.0.0.1" port
      ({ caFile := some caFile } : AmqpLeanIn.Client.Options)) with
  | .error err =>
      sayA s!"C2|setup-failed|connect=error({clientErrorWord err})"
      pure 2
  | .ok client =>
      let payloadA := patterned 4096 29 7
      let payloadB := patterned 6144 37 19
      let gateA ← newGate
      let gateB ← newGate
      let sendA ← Task.Async.spawn do
        let push ← Task.Async.push
        Task.Join.resolve gateA.cell push ()
        capture (AmqpLeanIn.Client.send client (dataMessage payloadA))
      let sendB ← Task.Async.spawn do
        let push ← Task.Async.push
        Task.Join.resolve gateB.cell push ()
        capture (AmqpLeanIn.Client.send client (dataMessage payloadB))
      let _ ← Task.Async.await gateA
      let _ ← Task.Async.await gateB
      let resultA ← Task.Async.await sendA
      let resultB ← Task.Async.await sendB
      let (first?, seen1) ← awaitPeerLine hooks peer "OUTBOUND " 40 #[]
      match resultA, resultB, first? with
      | .ok idA, .ok idB, some line1 =>
          match parseOutbound line1 with
          | some one =>
              let expectedA := hexOf payloadA
              let expectedB := hexOf payloadB
              if one.payload != expectedA && one.payload != expectedB then
                closeClientQuietly client
                sayA s!"C2|assertion-failed|peer-first-message-not-an-input|id={one.deliveryId}|bytes={one.payload.length / 2}|expected-a={payloadA.size}|expected-b={payloadB.size}"
                pure 1
              else
                let (second?, seen2) ← awaitPeerLine hooks peer "OUTBOUND " 40 seen1
                closeClientQuietly client
                match second? with
                | some line2 =>
                    match parseOutbound line2 with
                    | some two =>
                        let entries := [one, two]
                        let findId (id : Nat) : Option PeerOutbound :=
                          entries.find? (fun entry => entry.deliveryId == id)
                        match findId idA, findId idB with
                        | some boundA, some boundB =>
                            if boundA.deliveryId == boundB.deliveryId then
                              sayA s!"C2|assertion-failed|peer-delivery-ids|caller={idA},{idB}|observed={boundA.deliveryId},{boundB.deliveryId}"
                              pure 1
                            else if boundA.format != "0" || boundB.format != "0" then
                              sayA s!"C2|assertion-failed|message-format|a={boundA.format}|b={boundB.format}|expected=0"
                              pure 1
                            else if boundA.otherSections != "0" || boundB.otherSections != "0" then
                              sayA s!"C2|assertion-failed|message-shape|a={boundA.otherSections}|b={boundB.otherSections}|expected=0"
                              pure 1
                            else if boundA.payload != expectedA || boundB.payload != expectedB then
                              sayA s!"C2|assertion-failed|concurrent-messages|a-len={boundA.payload.length}|b-len={boundB.payload.length}|expected-a={payloadA.size}|expected-b={payloadB.size}"
                              pure 1
                            else do
                              sayA s!"C2|ok|ids={boundA.deliveryId},{boundB.deliveryId}|sizes={boundA.payload.length},{boundB.payload.length}"
                              pure 0
                        | _, _ =>
                            sayA s!"C2|assertion-failed|peer-parsed-delivery-ids|caller={idA},{idB}|peer={one.deliveryId},{two.deliveryId}"
                            pure 1
                    | none =>
                        sayA s!"C2|assertion-failed|peer-did-not-parse-second-message|line={line2}"
                        pure 1
                | none =>
                    sayA s!"C2|assertion-failed|peer-did-not-report-second-message|seen={showSeen seen2}"
                    pure 1
          | none =>
              closeClientQuietly client
              sayA s!"C2|assertion-failed|peer-did-not-parse-first-message|line={line1}"
              pure 1
      | .ok _, .ok _, none =>
          closeClientQuietly client
          sayA s!"C2|assertion-failed|peer-did-not-report-a-message|seen={showSeen seen1}"
          pure 1
      | _, _, _ =>
          closeClientQuietly client
          sayA s!"C2|assertion-failed|concurrent-send|a={sendOutcomeWord resultA}|b={sendOutcomeWord resultB}"
          pure 1

/-- C2a: with positive link credit but an exhausted peer session window, a send
is refused with the typed session limit and writes no Transfer. A later flow
reopening the window, ordered by an inbound delivery the caller receives, lets
the second send produce exactly the message the caller supplied. -/
private def c2aProgram (hooks : Runtime.Hooks) (peer : IO.FS.Handle)
    (peerIn : IO.FS.Handle) (port : UInt16) (_hc : Runtime.HarnessClock) :
    Task.Async UInt32 := do
  match ← capture (AmqpLeanIn.Client.connect "127.0.0.1" port
      ({ caFile := some caFile } : AmqpLeanIn.Client.Options)) with
  | .error err =>
      sayA s!"C2a|setup-failed|connect=error({clientErrorWord err})"
      pure 2
  | .ok client =>
      let payloadA := patterned 4096 29 7
      let payloadB := patterned 6144 37 19
      let first ← capture (AmqpLeanIn.Client.send client (dataMessage payloadA))
      Task.Async.ofIO do
        peerIn.putStrLn "REOPEN"
        peerIn.flush
      match ← capture (AmqpLeanIn.Client.receive client) with
      | .error err =>
          closeClientQuietly client
          sayA s!"C2a|setup-failed|receive-barrier=error({clientErrorWord err})"
          pure 2
      | .ok _ =>
          let second ← capture (AmqpLeanIn.Client.send client (dataMessage payloadB))
          let (outbound?, seen) ← awaitPeerLine hooks peer "OUTBOUND " 40 #[]
          closeClientQuietly client
          match first, second, outbound? with
          | .error firstErr, .ok id, some line =>
              if !isProtocol illegalStateCondition "limit" firstErr then
                sayA s!"C2a|assertion-failed|first-send|expected=error(protocol({illegalStateCondition},limit))|observed=error({clientErrorWord firstErr})"
                pure 1
              else
                match parseOutbound line with
                | some parsed =>
                    if parsed.deliveryId != id then
                      sayA s!"C2a|assertion-failed|delivery-id|peer={parsed.deliveryId}|caller={id}"
                      pure 1
                    else if parsed.format != "0" then
                      sayA s!"C2a|assertion-failed|message-format|peer={parsed.format}|expected=0"
                      pure 1
                    else if parsed.payload != hexOf payloadB then
                      sayA s!"C2a|assertion-failed|second-message|peer-len={parsed.payload.length}|caller-len={payloadB.size}"
                      pure 1
                    else if parsed.otherSections != "0" then
                      sayA s!"C2a|assertion-failed|message-shape|peer-other-sections={parsed.otherSections}|expected=0"
                      pure 1
                    else do
                      sayA s!"C2a|ok|first=error(protocol({illegalStateCondition},limit))|second={parsed.deliveryId}|size={parsed.payload.length}"
                      pure 0
                | none =>
                    sayA s!"C2a|assertion-failed|peer-did-not-parse-the-second-message|line={line}"
                    pure 1
          | .ok id, _, _ =>
              sayA s!"C2a|assertion-failed|first-send|expected=error(protocol({illegalStateCondition},limit))|observed=ok({id})"
              pure 1
          | _, .error secondErr, _ =>
              sayA s!"C2a|assertion-failed|second-send|observed=error({clientErrorWord secondErr})"
              pure 1
          | _, _, none =>
              sayA s!"C2a|assertion-failed|peer-did-not-report-the-second-message|seen={showSeen seen}"
              pure 1

/-- C2b, C2c, C2d: a peer Flow whose fields break the declared rule must fail
`connect` with the typed invalid-field refusal, before any credit or window is
applied. A returned client is the scenario's own `Then` failing; a refusal of
another condition is reported with what was observed. -/
private def expectConnectFieldError (id : String) (port : UInt16) :
    Task.Async UInt32 := do
  match ← capture (AmqpLeanIn.Client.connect "127.0.0.1" port
      ({ caFile := some caFile } : AmqpLeanIn.Client.Options)) with
  | .ok client =>
      closeClientQuietly client
      sayA s!"{id}|assertion-failed|connect=expected=error(protocol({invalidFieldCondition},malformed))|observed=ok(client)"
      pure 1
  | .error err =>
      if isProtocol invalidFieldCondition "malformed" err then do
        sayA s!"{id}|ok|connect=error({clientErrorWord err})"
        pure 0
      else do
        sayA s!"{id}|assertion-failed|connect=expected=error(protocol({invalidFieldCondition},malformed))|observed=error({clientErrorWord err})"
        pure 1

private def c2bProgram (_hooks : Runtime.Hooks) (_peer : IO.FS.Handle)
    (_peerIn : IO.FS.Handle) (port : UInt16) (_hc : Runtime.HarnessClock) :
    Task.Async UInt32 :=
  expectConnectFieldError "C2b" port

private def c2cProgram (_hooks : Runtime.Hooks) (_peer : IO.FS.Handle)
    (_peerIn : IO.FS.Handle) (port : UInt16) (_hc : Runtime.HarnessClock) :
    Task.Async UInt32 :=
  expectConnectFieldError "C2c" port

private def c2dProgram (_hooks : Runtime.Hooks) (_peer : IO.FS.Handle)
    (_peerIn : IO.FS.Handle) (port : UInt16) (_hc : Runtime.HarnessClock) :
    Task.Async UInt32 :=
  expectConnectFieldError "C2d" port

/-- One C2e exchange: the performative the peer sends the variant in, the one
mandatory session field it carries wrong, and whether it is unset or an AMQP
string. -/
private structure C2eCase where
  index : Nat
  name : String
  performative : String
  field : String
  wrong : Option String

/-- C2e's seven exchanges in the order the peer serves them, mirroring the
peer's `SESSION_FIELD_CASES`: each names the one mandatory session field carried
wrong and whether it was left unset or encoded as the AMQP string `"64"`. The
assertion for each exchange is the same typed refusal; the peer's per-exchange
report proves which variant was sent. -/
private def c2eCases : List C2eCase :=
  [ { index := 1, name := "flow-next-outgoing-null", performative := "FLOW"
    , field := "next-outgoing-id", wrong := none }
  , { index := 2, name := "flow-next-outgoing-string", performative := "FLOW"
    , field := "next-outgoing-id", wrong := some "64" }
  , { index := 3, name := "flow-incoming-window-null", performative := "FLOW"
    , field := "incoming-window", wrong := none }
  , { index := 4, name := "flow-incoming-window-string", performative := "FLOW"
    , field := "incoming-window", wrong := some "64" }
  , { index := 5, name := "flow-outgoing-window-null", performative := "FLOW"
    , field := "outgoing-window", wrong := none }
  , { index := 6, name := "flow-outgoing-window-string", performative := "FLOW"
    , field := "outgoing-window", wrong := some "64" }
  , { index := 7, name := "begin-next-outgoing-null", performative := "BEGIN"
    , field := "next-outgoing-id", wrong := none } ]

/-- The peer's exact report line for one exchange: its case name, the
performative it sent the variant in, and the field with the `null` or
`string:<value>` marker `peer.py`'s `wrong_field_text` writes. Comparing the
whole line keeps a variant of a different field from satisfying this case's
report. -/
private def c2eExpectedReport (c : C2eCase) : String :=
  let marker :=
    match c.wrong with
    | none => "null"
    | some value => s!"string:{value}"
  s!"C2E {c.index} {c.name} {c.performative}_SENT {c.field}={marker}"

/-- Run one C2e exchange at a time: connect once, require the peer's exact
report of that exchange's malformed frame, then require the typed invalid-field
refusal and no client. Every exchange reports its own result, and a setup
failure for one does not stop the remaining exchanges from being reached. -/
private partial def c2eExchanges (hooks : Runtime.Hooks) (peer : IO.FS.Handle)
    (port : UInt16) (cases : List C2eCase) (seen : Array String)
    (assertionFailed setupFailed : Bool) : Task.Async UInt32 := do
  match cases with
  | [] =>
      if assertionFailed then do
        sayA "C2e|assertion-failed|see-per-exchange-lines"
        pure 1
      else if setupFailed then do
        sayA "C2e|setup-failed|see-per-exchange-lines"
        pure 2
      else do
        sayA s!"C2e|ok|seven-session-field-exchanges=error(protocol({invalidFieldCondition},malformed))"
        pure 0
  | c :: rest => do
      let result ← capture (AmqpLeanIn.Client.connect "127.0.0.1" port
        ({ caFile := some caFile } : AmqpLeanIn.Client.Options))
      let expected := c2eExpectedReport c
      let (report?, seen') ← awaitPeerLine hooks peer s!"C2E {c.index} {c.name} " 30 seen
      match report? with
      | none =>
          sayA s!"C2e|{c.index}-{c.name}|setup-failed|peer-did-not-report-the-exchange|seen={showSeen seen'}"
          c2eExchanges hooks peer port rest seen' assertionFailed true
      | some line =>
          if line != expected then
            sayA s!"C2e|{c.index}-{c.name}|setup-failed|peer-reported-a-different-variant|expected={expected}|line={line}"
            c2eExchanges hooks peer port rest seen' assertionFailed true
          else
            match result with
            | .ok client =>
                closeClientQuietly client
                sayA s!"C2e|{c.index}-{c.name}|assertion-failed|connect=expected=error(protocol({invalidFieldCondition},malformed))|observed=ok(client)"
                c2eExchanges hooks peer port rest seen' true setupFailed
            | .error err =>
                if isProtocol invalidFieldCondition "malformed" err then do
                  sayA s!"C2e|{c.index}-{c.name}|ok|connect=error({clientErrorWord err})"
                  c2eExchanges hooks peer port rest seen' assertionFailed setupFailed
                else do
                  sayA s!"C2e|{c.index}-{c.name}|assertion-failed|connect=expected=error(protocol({invalidFieldCondition},malformed))|observed=error({clientErrorWord err})"
                  c2eExchanges hooks peer port rest seen' true setupFailed

private def c2eProgram (hooks : Runtime.Hooks) (peer : IO.FS.Handle)
    (_peerIn : IO.FS.Handle) (port : UInt16) (_hc : Runtime.HarnessClock) :
    Task.Async UInt32 :=
  c2eExchanges hooks peer port c2eCases #[] false false

/-- One C2f routing exchange: the handle the peer's first Flow names, as the
peer reports it, and the typed refusal that Flow must produce. -/
private structure C2fCase where
  index : Nat
  name : String
  handleReport : String
  condition : String
  reasonClass : String

/-- C2f's three routing exchanges in the order the peer serves them: an unknown
numeric handle, the AMQP string `"20"`, and no handle while delivery-count and
link-credit are set. The expected lines bind the handle value and its type. -/
private def c2fCases : List C2fCase :=
  [ { index := 1, name := "unknown-numeric-handle", handleReport := "99"
    , condition := SpecAMQP.Client.Link.unattachedHandleCondition
    , reasonClass := "illegalState" }
  , { index := 2, name := "string-handle", handleReport := "str(20)"
    , condition := invalidFieldCondition, reasonClass := "malformed" }
  , { index := 3, name := "handle-less-with-link-fields", handleReport := "-"
    , condition := invalidFieldCondition, reasonClass := "malformed" } ]

private def c2fFirstReport (c : C2fCase) : String :=
  s!"C2F {c.index} {c.name} FLOW_SENT {c.handleReport} 0 64 0 64 0 8"

private def c2fCreditReport (c : C2fCase) : String :=
  s!"C2F {c.index} {c.name} CREDIT_FLOW_SENT 20 0 64 0 64 0 8"

/-- Release the connection an exchange captured, so a setup failure in one
exchange does not leave its client holding the peer's stream while the next
exchange connects. -/
private def closeCaptured
    (result : Except AmqpLeanIn.Client.Error AmqpLeanIn.Client.Client) :
    Task.Async Unit :=
  match result with
  | .ok client => closeClientQuietly client
  | .error _ => pure ()

/-- C2f's positive control: a valid session-only Flow updates the session window
a later send obeys. Positive credit and a parsed control Transfer establish the
connection; a handle-less Flow with `next-incoming-id=1` and `incoming-window=0`
and a distinct inbound barrier precede a send that must be refused; a `REOPEN`
Flow and a second barrier precede an accepted send. The peer's next parsed
Transfer must be that accepted message, so the control-then-message sequence is
the same detector showing the refused send wrote nothing. No elapsed time is
read. -/
private def c2fPositiveControl (hooks : Runtime.Hooks) (peer : IO.FS.Handle)
    (peerIn : IO.FS.Handle) (port : UInt16) (seen : Array String) :
    Task.Async UInt32 := do
  match ← capture (AmqpLeanIn.Client.connect "127.0.0.1" port
      ({ caFile := some caFile } : AmqpLeanIn.Client.Options)) with
  | .error err =>
      sayA s!"C2f|positive|setup-failed|connect=error({clientErrorWord err})"
      pure 2
  | .ok client =>
      let controlPayload : SpecAMQP.Harness.Octets := "A1:C2f:control".toUTF8.data
      let blockedPayload : SpecAMQP.Harness.Octets := "A1:C2f:blocked".toUTF8.data
      let afterPayload : SpecAMQP.Harness.Octets := "A1:C2f:after-reopen".toUTF8.data
      let firstBarrier : SpecAMQP.Harness.Octets := "A1:C2f:barrier-1".toUTF8.data
      let secondBarrier : SpecAMQP.Harness.Octets := "A1:C2f:barrier-2".toUTF8.data
      match ← capture (AmqpLeanIn.Client.send client (dataMessage controlPayload)) with
      | .error err =>
          closeClientQuietly client
          sayA s!"C2f|positive|setup-failed|control-send=error({clientErrorWord err})"
          pure 2
      | .ok controlId =>
          let (control?, seen1) ← awaitPeerLine hooks peer "OUTBOUND " 40 seen
          match control? with
          | none =>
              closeClientQuietly client
              sayA s!"C2f|positive|setup-failed|peer-did-not-report-the-control-transfer|seen={showSeen seen1}"
              pure 2
          | some controlLine =>
              match parseOutbound controlLine with
              | none =>
                  closeClientQuietly client
                  sayA s!"C2f|positive|setup-failed|peer-did-not-parse-the-control-transfer|line={controlLine}"
                  pure 2
              | some control =>
                  if control.deliveryId != controlId then
                    closeClientQuietly client
                    sayA s!"C2f|positive|assertion-failed|control-delivery-id|peer={control.deliveryId}|caller={controlId}"
                    pure 1
                  else if control.payload != hexOf controlPayload
                      || control.format != "0" || control.otherSections != "0" then
                    closeClientQuietly client
                    sayA s!"C2f|positive|assertion-failed|control-message|peer={control.payload}|caller={hexOf controlPayload}"
                    pure 1
                  else
                    let expectedSession :=
                      "C2F POSITIVE SESSION_FLOW_SENT - 1 0 0 64 - -"
                    let (session?, seen2) ← awaitPeerLine hooks peer
                      "C2F POSITIVE SESSION_FLOW_SENT " 30 seen1
                    match session? with
                    | none =>
                        closeClientQuietly client
                        sayA s!"C2f|positive|setup-failed|peer-did-not-report-the-session-flow|seen={showSeen seen2}"
                        pure 2
                    | some sessionLine =>
                        if sessionLine != expectedSession then
                          closeClientQuietly client
                          sayA s!"C2f|positive|setup-failed|peer-reported-a-different-session-flow|expected={expectedSession}|line={sessionLine}"
                          pure 2
                        else
                          match ← capture (AmqpLeanIn.Client.receive client) with
                          | .error err =>
                              closeClientQuietly client
                              sayA s!"C2f|positive|setup-failed|first-barrier=error({clientErrorWord err})"
                              pure 2
                          | .ok barrier =>
                              if barrier.message.sections != [dataSection firstBarrier] then
                                closeClientQuietly client
                                sayA s!"C2f|positive|assertion-failed|first-barrier|caller={sectionsText barrier.message.sections}|expected=data({hexOf firstBarrier})"
                                pure 1
                              else
                                match ← capture (AmqpLeanIn.Client.send client (dataMessage blockedPayload)) with
                                | .ok blockedId =>
                                    closeClientQuietly client
                                    sayA s!"C2f|positive|assertion-failed|blocked-send|expected=error(protocol({illegalStateCondition},limit))|observed=ok({blockedId})"
                                    pure 1
                                | .error err =>
                                    if !isProtocol illegalStateCondition "limit" err then
                                      closeClientQuietly client
                                      sayA s!"C2f|positive|assertion-failed|blocked-send|expected=error(protocol({illegalStateCondition},limit))|observed=error({clientErrorWord err})"
                                      pure 1
                                    else
                                      Task.Async.ofIO do
                                        peerIn.putStrLn "REOPEN"
                                        peerIn.flush
                                      let expectedReopen :=
                                        "C2F POSITIVE REOPEN_FLOW_SENT 20 1 64 1 64 1 8"
                                      let (reopen?, seen3) ← awaitPeerLine hooks peer
                                        "C2F POSITIVE REOPEN_FLOW_SENT " 30 seen2
                                      match reopen? with
                                      | none =>
                                          closeClientQuietly client
                                          sayA s!"C2f|positive|setup-failed|peer-did-not-report-the-reopen-flow|seen={showSeen seen3}"
                                          pure 2
                                      | some reopenLine =>
                                          if reopenLine != expectedReopen then
                                            closeClientQuietly client
                                            sayA s!"C2f|positive|setup-failed|peer-reported-a-different-reopen-flow|expected={expectedReopen}|line={reopenLine}"
                                            pure 2
                                          else
                                            match ← capture (AmqpLeanIn.Client.receive client) with
                                            | .error err =>
                                                closeClientQuietly client
                                                sayA s!"C2f|positive|setup-failed|second-barrier=error({clientErrorWord err})"
                                                pure 2
                                            | .ok second =>
                                                if second.message.sections != [dataSection secondBarrier] then
                                                  closeClientQuietly client
                                                  sayA s!"C2f|positive|assertion-failed|second-barrier|caller={sectionsText second.message.sections}|expected=data({hexOf secondBarrier})"
                                                  pure 1
                                                else
                                                  match ← capture (AmqpLeanIn.Client.send client (dataMessage afterPayload)) with
                                                  | .error err =>
                                                      closeClientQuietly client
                                                      sayA s!"C2f|positive|assertion-failed|after-reopen-send|observed=error({clientErrorWord err})"
                                                      pure 1
                                                  | .ok afterId =>
                                                      let (outbound?, seen4) ← awaitPeerLine hooks peer "OUTBOUND " 40 seen3
                                                      closeClientQuietly client
                                                      match outbound? with
                                                      | none =>
                                                          sayA s!"C2f|positive|setup-failed|peer-did-not-report-the-after-reopen-transfer|seen={showSeen seen4}"
                                                          pure 2
                                                      | some outboundLine =>
                                                          match parseOutbound outboundLine with
                                                          | none =>
                                                              sayA s!"C2f|positive|setup-failed|peer-did-not-parse-the-after-reopen-transfer|line={outboundLine}"
                                                              pure 2
                                                          | some parsed =>
                                                              if parsed.deliveryId != afterId then
                                                                sayA s!"C2f|positive|assertion-failed|after-reopen-delivery-id|peer={parsed.deliveryId}|caller={afterId}"
                                                                pure 1
                                                              else if parsed.payload != hexOf afterPayload
                                                                  || parsed.format != "0"
                                                                  || parsed.otherSections != "0" then
                                                                sayA s!"C2f|positive|assertion-failed|after-reopen-message|peer={parsed.payload}|caller={hexOf afterPayload}"
                                                                pure 1
                                                              else do
                                                                sayA s!"C2f|positive|ok|control={controlId}|blocked=error(protocol({illegalStateCondition},limit))|after={parsed.deliveryId}|message={parsed.payload}"
                                                                pure 0

/-- Run C2f's three routing exchanges, then the positive session-window control.
Each routing exchange requires the peer's exact report of the malformed Flow and
of the valid credit Flow that follows it before inspecting the `connect` result,
so an exchange's red is its own typed-error assertion. Every exchange and the
control run even when an earlier one fails. -/
private partial def c2fExchanges (hooks : Runtime.Hooks) (peer : IO.FS.Handle)
    (peerIn : IO.FS.Handle) (port : UInt16) (cases : List C2fCase)
    (seen : Array String) (assertionFailed setupFailed : Bool) :
    Task.Async UInt32 := do
  match cases with
  | [] =>
      let positiveRc ← c2fPositiveControl hooks peer peerIn port seen
      if assertionFailed || positiveRc == 1 then do
        sayA "C2f|assertion-failed|see-per-case-lines"
        pure 1
      else if setupFailed || positiveRc == 2 then do
        sayA "C2f|setup-failed|see-per-case-lines"
        pure 2
      else do
        sayA "C2f|ok|three-handle-refusals-and-session-window-control"
        pure 0
  | c :: rest => do
      let result ← capture (AmqpLeanIn.Client.connect "127.0.0.1" port
        ({ caFile := some caFile } : AmqpLeanIn.Client.Options))
      let firstExpected := c2fFirstReport c
      let (first?, seen1) ← awaitPeerLine hooks peer
        s!"C2F {c.index} {c.name} FLOW_SENT " 30 seen
      match first? with
      | none =>
          closeCaptured result
          sayA s!"C2f|{c.index}-{c.name}|setup-failed|peer-did-not-report-the-first-flow|seen={showSeen seen1}"
          c2fExchanges hooks peer peerIn port rest seen1 assertionFailed true
      | some line =>
          if line != firstExpected then
            closeCaptured result
            sayA s!"C2f|{c.index}-{c.name}|setup-failed|peer-reported-a-different-flow|expected={firstExpected}|line={line}"
            c2fExchanges hooks peer peerIn port rest seen1 assertionFailed true
          else
            let creditExpected := c2fCreditReport c
            let (credit?, seen2) ← awaitPeerLine hooks peer
              s!"C2F {c.index} {c.name} CREDIT_FLOW_SENT " 30 seen1
            match credit? with
            | none =>
                closeCaptured result
                sayA s!"C2f|{c.index}-{c.name}|setup-failed|peer-did-not-report-the-credit-flow|seen={showSeen seen2}"
                c2fExchanges hooks peer peerIn port rest seen2 assertionFailed true
            | some creditLine =>
                if creditLine != creditExpected then
                  closeCaptured result
                  sayA s!"C2f|{c.index}-{c.name}|setup-failed|peer-reported-a-different-credit-flow|expected={creditExpected}|line={creditLine}"
                  c2fExchanges hooks peer peerIn port rest seen2 assertionFailed true
                else
                  match result with
                  | .ok client =>
                      closeClientQuietly client
                      sayA s!"C2f|{c.index}-{c.name}|assertion-failed|connect=expected=error(protocol({c.condition},{c.reasonClass}))|observed=ok(client)"
                      c2fExchanges hooks peer peerIn port rest seen2 true setupFailed
                  | .error err =>
                      if isProtocol c.condition c.reasonClass err then do
                        sayA s!"C2f|{c.index}-{c.name}|ok|connect=error({clientErrorWord err})"
                        c2fExchanges hooks peer peerIn port rest seen2 assertionFailed setupFailed
                      else do
                        sayA s!"C2f|{c.index}-{c.name}|assertion-failed|connect=expected=error(protocol({c.condition},{c.reasonClass}))|observed=error({clientErrorWord err})"
                        c2fExchanges hooks peer peerIn port rest seen2 true setupFailed

private def c2fProgram (hooks : Runtime.Hooks) (peer : IO.FS.Handle)
    (peerIn : IO.FS.Handle) (port : UInt16) (_hc : Runtime.HarnessClock) :
    Task.Async UInt32 :=
  c2fExchanges hooks peer peerIn port c2fCases #[] false false

/-- One peer report of a delivered Transfer, keeping the delivery-tag so C3 binds
it together with the delivery-number the caller's send returned. -/
private structure PeerDelivery where
  deliveryId : Nat
  tagHex : String
  format : String
  payload : String
  otherSections : String

private def parseDelivery (line : String) : Option PeerDelivery :=
  match lineFields line with
  | "OUTBOUND" :: id :: tag :: format :: data :: others :: _ =>
      match id.toNat? with
      | some deliveryId =>
          some { deliveryId := deliveryId, tagHex := tag, format := format,
                 payload := data, otherSections := others }
      | none => none
  | _ => none

/-- One peer report of a disposition it sent: the issuer role word, the
inclusive delivery-number range, the settled flag, and a canonical marker for
the state it carried (`-` when none). -/
private structure PeerDisposition where
  role : String
  first : Nat
  last : Nat
  settled : String
  state : String

private def parseDispositionSent (line : String) : Option PeerDisposition :=
  match lineFields line with
  | "DISPOSITION_SENT" :: role :: first :: last :: settled :: state :: _ =>
      match first.toNat?, last.toNat? with
      | some first, some last =>
          some { role := role, first := first, last := last,
                 settled := settled, state := state }
      | _, _ => none
  | _ => none

/-- The four-octet delivery-tag the sender assigns a delivery-number — the
number big-endian — so a tag the peer parsed is derived from the id the caller
got back rather than retyped. -/
private def fourOctetTag (deliveryId : Nat) : SpecAMQP.Harness.Octets :=
  #[UInt8.ofNat ((deliveryId / 2 ^ 24) % 256),
    UInt8.ofNat ((deliveryId / 2 ^ 16) % 256),
    UInt8.ofNat ((deliveryId / 2 ^ 8) % 256),
    UInt8.ofNat (deliveryId % 256)]

/-- The declared `accepted` outcome, read from the generated table: descriptor
36 wrapping an empty list, which is what the peer encodes. -/
private def acceptedDescriptor : SpecAMQP.Spec.Codec.Value :=
  match SpecAMQP.Generated.Oasis.descriptorOf "accepted" with
  | some declaration => .ulong (declaration.domain * 2 ^ 32 + declaration.code)
  | none => .null

private def acceptedOutcome : SpecAMQP.Spec.Codec.Value :=
  .described acceptedDescriptor (.list [])

/-- The canonical marker for a disposition state, in the form the peer writes
what it sent, so the caller binds the value it decoded from the wire to the
peer's report of the same value. -/
private def outcomeMarker : Option SpecAMQP.Spec.Codec.Value → String
  | none => "-"
  | some value =>
      match value with
      | .described (.ulong code) (.list []) => s!"described:{code}:[]"
      | .null => "null"
      | _ => "other"

/-- Whether one ledger entry carries exactly this delivery-number, tag, and
outcome. -/
private def entryIs (entry : AmqpLeanIn.Client.AccountingEntry) (deliveryId : Nat)
    (tag : SpecAMQP.Harness.Octets)
    (outcome : Option SpecAMQP.Spec.Codec.Value) : Bool :=
  entry.deliveryId == deliveryId && entry.deliveryTag == tag
    && entry.outcome == outcome

private def entryText (entry : AmqpLeanIn.Client.AccountingEntry) : String :=
  s!"{entry.deliveryId}/{hexOf entry.deliveryTag}/{outcomeMarker entry.outcome}"

private def ledgerText (entries : List AmqpLeanIn.Client.AccountingEntry) : String :=
  match entries with
  | [] => "<none>"
  | _ => String.intercalate "," (entries.map entryText)

private def ledgerReport (accounting : AmqpLeanIn.Client.Accounting) : String :=
  s!"settled=[{ledgerText accounting.settled}] outstanding=[{ledgerText accounting.outstanding}]"

/-- Why a peer-reported disposition does not name the caller's returned id with
the expected settled flag and state, or none when it does. -/
private def dispositionMismatch (reported : PeerDisposition) (deliveryId : Nat)
    (settled state : String) : Option String :=
  if reported.role != "receiver" then
    some s!"role={reported.role}|expected=receiver"
  else if reported.first != deliveryId || reported.last != deliveryId then
    some s!"range={reported.first}..{reported.last}|expected={deliveryId}"
  else if reported.settled != settled then
    some s!"settled={reported.settled}|expected={settled}"
  else if reported.state != state then
    some s!"state={reported.state}|expected={state}"
  else none

/-- C3's closing stage: the settled disposition over ID 0 and its barrier, then
public close. The settled disposition carries no state, so the final ledger must
retain the accepted outcome the earlier unsettled disposition supplied while
moving ID 0 into `settled`; ID 1 stays outstanding without one. -/
private def c3SecondDisposition (hooks : Runtime.Hooks) (peer : IO.FS.Handle)
    (peerIn : IO.FS.Handle) (client : AmqpLeanIn.Client.Client)
    (id0 id1 : Nat) (tag0 tag1 : SpecAMQP.Harness.Octets) (seen : Array String) :
    Task.Async UInt32 := do
  Task.Async.ofIO do
    peerIn.putStrLn "SETTLE"
    peerIn.flush
  match ← capture (AmqpLeanIn.Client.receive client) with
  | .error err =>
      closeClientQuietly client
      sayA s!"C3|setup-failed|second-barrier=error({clientErrorWord err})"
      pure 2
  | .ok _ =>
      let (disposition?, seen1) ← awaitPeerLine hooks peer "DISPOSITION_SENT " 30 seen
      let (_inbound?, seen2) ← awaitPeerLine hooks peer "INBOUND " 30 seen1
      match disposition? with
      | none =>
          closeClientQuietly client
          sayA s!"C3|setup-failed|peer-did-not-report-second-disposition|seen={showSeen seen2}"
          pure 2
      | some line =>
          match parseDispositionSent line with
          | none =>
              closeClientQuietly client
              sayA s!"C3|setup-failed|second-disposition-not-parsed|line={line}"
              pure 2
          | some reported =>
              match dispositionMismatch reported id0 "True" "-" with
              | some mismatch =>
                  closeClientQuietly client
                  sayA s!"C3|assertion-failed|second-disposition|{mismatch}|caller-id={id0}"
                  pure 1
              | none =>
                  match ← capture (AmqpLeanIn.Client.close client) with
                  | .error err =>
                      sayA s!"C3|assertion-failed|close=error({clientErrorWord err})"
                      pure 1
                  | .ok final =>
                      match final.settled, final.outstanding with
                      | [entry0], [entry1] =>
                          if entryIs entry0 id0 tag0 (some acceptedOutcome)
                              && entryIs entry1 id1 tag1 none then do
                            sayA s!"C3|ok|id0={id0} settled outcome={outcomeMarker (some acceptedOutcome)}|id1={id1} outstanding"
                            pure 0
                          else do
                            sayA s!"C3|assertion-failed|final-id0-outcome|{ledgerReport final}|expected-id0={id0}/{hexOf tag0}/{outcomeMarker (some acceptedOutcome)}|expected-id1={id1}/{hexOf tag1}/-"
                            pure 1
                      | _, _ =>
                          sayA s!"C3|assertion-failed|final-ledger-shape|{ledgerReport final}"
                          pure 1

/-- C3's middle stage: the unsettled accepted disposition over ID 0 and its
barrier, then public accounting. ID 0 keeps the accepted outcome while both
deliveries remain outstanding; ID 1 has none. -/
private def c3FirstDisposition (hooks : Runtime.Hooks) (peer : IO.FS.Handle)
    (peerIn : IO.FS.Handle) (client : AmqpLeanIn.Client.Client)
    (id0 id1 : Nat) (tag0 tag1 : SpecAMQP.Harness.Octets) (seen : Array String) :
    Task.Async UInt32 := do
  Task.Async.ofIO do
    peerIn.putStrLn "STATE"
    peerIn.flush
  match ← capture (AmqpLeanIn.Client.receive client) with
  | .error err =>
      closeClientQuietly client
      sayA s!"C3|setup-failed|first-barrier=error({clientErrorWord err})"
      pure 2
  | .ok _ =>
      let (disposition?, seen1) ← awaitPeerLine hooks peer "DISPOSITION_SENT " 30 seen
      let (_inbound?, seen2) ← awaitPeerLine hooks peer "INBOUND " 30 seen1
      match disposition? with
      | none =>
          closeClientQuietly client
          sayA s!"C3|setup-failed|peer-did-not-report-first-disposition|seen={showSeen seen2}"
          pure 2
      | some line =>
          match parseDispositionSent line with
          | none =>
              closeClientQuietly client
              sayA s!"C3|setup-failed|first-disposition-not-parsed|line={line}"
              pure 2
          | some reported =>
              match dispositionMismatch reported id0 "False"
                  (outcomeMarker (some acceptedOutcome)) with
              | some mismatch =>
                  closeClientQuietly client
                  sayA s!"C3|assertion-failed|first-disposition|{mismatch}|caller-id={id0}"
                  pure 1
              | none =>
                  match ← capture (AmqpLeanIn.Client.accounting client) with
                  | .error err =>
                      closeClientQuietly client
                      sayA s!"C3|setup-failed|interim-accounting=error({clientErrorWord err})"
                      pure 2
                  | .ok interim =>
                      match interim.settled, interim.outstanding with
                      | [], [entry0, entry1] =>
                          if entryIs entry0 id0 tag0 (some acceptedOutcome)
                              && entryIs entry1 id1 tag1 none then
                            c3SecondDisposition hooks peer peerIn client id0 id1 tag0 tag1 seen2
                          else do
                            closeClientQuietly client
                            sayA s!"C3|assertion-failed|interim-id0-outcome|{ledgerReport interim}|expected-id0={id0}/{hexOf tag0}/{outcomeMarker (some acceptedOutcome)}|expected-id1={id1}/{hexOf tag1}/-"
                            pure 1
                      | _, _ =>
                          closeClientQuietly client
                          sayA s!"C3|assertion-failed|interim-ledger-shape|{ledgerReport interim}"
                          pure 1

/-- C3: two sequential sends are accounted exactly. The caller binds the peer's
parsed delivery-numbers and tags to the ids its own sends returned, requires
public `drain` to report both deliveries outstanding without outcomes, then
binds the peer's reported disposition role, range, and state to the ledger
`accounting` and `close` return. -/
private def c3Program (hooks : Runtime.Hooks) (peer : IO.FS.Handle)
    (peerIn : IO.FS.Handle) (port : UInt16) (_hc : Runtime.HarnessClock) :
    Task.Async UInt32 := do
  match ← capture (AmqpLeanIn.Client.connect "127.0.0.1" port
      ({ caFile := some caFile } : AmqpLeanIn.Client.Options)) with
  | .error err =>
      sayA s!"C3|setup-failed|connect=error({clientErrorWord err})"
      pure 2
  | .ok client =>
      let firstPayload : SpecAMQP.Harness.Octets := "A1:C3:first".toUTF8.data
      let secondPayload : SpecAMQP.Harness.Octets := "A1:C3:second".toUTF8.data
      let firstSend ← capture (AmqpLeanIn.Client.send client (dataMessage firstPayload))
      let secondSend ← capture (AmqpLeanIn.Client.send client (dataMessage secondPayload))
      match firstSend, secondSend with
      | .ok id0, .ok id1 =>
          let tag0 := fourOctetTag id0
          let tag1 := fourOctetTag id1
          let (line0?, seen1) ← awaitPeerLine hooks peer "OUTBOUND " 40 #[]
          let (line1?, seen2) ← awaitPeerLine hooks peer "OUTBOUND " 40 seen1
          match line0?, line1? with
          | some line0, some line1 =>
              match parseDelivery line0, parseDelivery line1 with
              | some d0, some d1 =>
                  if id0 != 0 || id1 != 1 then do
                    closeClientQuietly client
                    sayA s!"C3|assertion-failed|send-ids|caller={id0},{id1}|expected=0,1"
                    pure 1
                  else if d0.deliveryId != id0 || d0.tagHex != hexOf tag0 then do
                    closeClientQuietly client
                    sayA s!"C3|assertion-failed|peer-first-delivery|peer={d0.deliveryId}/{d0.tagHex}|caller={id0}/{hexOf tag0}"
                    pure 1
                  else if d1.deliveryId != id1 || d1.tagHex != hexOf tag1 then do
                    closeClientQuietly client
                    sayA s!"C3|assertion-failed|peer-second-delivery|peer={d1.deliveryId}/{d1.tagHex}|caller={id1}/{hexOf tag1}"
                    pure 1
                  else if d0.payload != hexOf firstPayload
                      || d1.payload != hexOf secondPayload then do
                    closeClientQuietly client
                    sayA s!"C3|assertion-failed|peer-messages|first={d0.payload}|second={d1.payload}"
                    pure 1
                  else if d0.format != "0" || d1.format != "0"
                      || d0.otherSections != "0" || d1.otherSections != "0" then do
                    closeClientQuietly client
                    sayA s!"C3|assertion-failed|peer-message-shape|first={d0.format}/{d0.otherSections}|second={d1.format}/{d1.otherSections}"
                    pure 1
                  else
                    match ← capture (AmqpLeanIn.Client.drain client) with
                    | .error err =>
                        closeClientQuietly client
                        sayA s!"C3|setup-failed|drain=error({clientErrorWord err})"
                        pure 2
                    | .ok drained =>
                        match drained.settled, drained.outstanding with
                        | [], [entry0, entry1] =>
                            if entryIs entry0 id0 tag0 none
                                && entryIs entry1 id1 tag1 none then
                              c3FirstDisposition hooks peer peerIn client
                                id0 id1 tag0 tag1 seen2
                            else do
                              closeClientQuietly client
                              sayA s!"C3|assertion-failed|drain-ledger|{ledgerReport drained}|expected-id0={id0}/{hexOf tag0}/-|expected-id1={id1}/{hexOf tag1}/-"
                              pure 1
                        | _, _ =>
                            closeClientQuietly client
                            sayA s!"C3|assertion-failed|drain-ledger-shape|{ledgerReport drained}"
                            pure 1
              | _, _ =>
                  closeClientQuietly client
                  sayA s!"C3|setup-failed|peer-outbound-not-parsed|lines={line0}|{line1}"
                  pure 2
          | _, _ =>
              closeClientQuietly client
              sayA s!"C3|setup-failed|peer-did-not-report-two-outbound|seen={showSeen seen2}"
              pure 2
      | _, _ =>
          closeClientQuietly client
          sayA s!"C3|setup-failed|send={sendOutcomeWord firstSend}/{sendOutcomeWord secondSend}"
          pure 2

/-- C3a: a receiver-role disposition whose range runs `first=1, last=0` is
refused as an invalid field before any range applies, so the valid barrier
Transfer behind it never reaches `receive`. -/
private def c3aProgram (hooks : Runtime.Hooks) (peer : IO.FS.Handle)
    (peerIn : IO.FS.Handle) (port : UInt16) (_hc : Runtime.HarnessClock) :
    Task.Async UInt32 := do
  match ← capture (AmqpLeanIn.Client.connect "127.0.0.1" port
      ({ caFile := some caFile } : AmqpLeanIn.Client.Options)) with
  | .error err =>
      sayA s!"C3a|setup-failed|connect=error({clientErrorWord err})"
      pure 2
  | .ok client =>
      let firstPayload : SpecAMQP.Harness.Octets := "A1:C3a:first".toUTF8.data
      let secondPayload : SpecAMQP.Harness.Octets := "A1:C3a:second".toUTF8.data
      let firstSend ← capture (AmqpLeanIn.Client.send client (dataMessage firstPayload))
      let secondSend ← capture (AmqpLeanIn.Client.send client (dataMessage secondPayload))
      match firstSend, secondSend with
      | .ok _, .ok _ =>
          Task.Async.ofIO do
            peerIn.putStrLn "SENDS"
            peerIn.flush
          let (disposition?, seen) ← awaitPeerLine hooks peer "DISPOSITION_SENT " 30 #[]
          match disposition? with
          | none =>
              closeClientQuietly client
              sayA s!"C3a|setup-failed|peer-did-not-report-the-disposition|seen={showSeen seen}"
              pure 2
          | some line =>
              match parseDispositionSent line with
              | none =>
                  closeClientQuietly client
                  sayA s!"C3a|setup-failed|disposition-not-parsed|line={line}"
                  pure 2
              | some reported =>
                  if reported.role != "receiver" || reported.first != 1
                      || reported.last != 0 || reported.settled != "True"
                      || reported.state != "-" then do
                    closeClientQuietly client
                    sayA s!"C3a|setup-failed|peer-reported-a-different-disposition|line={line}"
                    pure 2
                  else
                    match ← capture (AmqpLeanIn.Client.receive client) with
                    | .error err =>
                        closeClientQuietly client
                        if isProtocol invalidFieldCondition "malformed" err then do
                          sayA s!"C3a|ok|receive=error({clientErrorWord err})"
                          pure 0
                        else do
                          sayA s!"C3a|assertion-failed|receive=expected=error(protocol({invalidFieldCondition},malformed))|observed=error({clientErrorWord err})"
                          pure 1
                    | .ok received =>
                        closeClientQuietly client
                        sayA s!"C3a|assertion-failed|receive=expected=error(protocol({invalidFieldCondition},malformed))|observed=delivered({sectionsText received.message.sections})"
                        pure 1
      | _, _ =>
          closeClientQuietly client
          sayA s!"C3a|setup-failed|send={sendOutcomeWord firstSend}/{sendOutcomeWord secondSend}"
          pure 2

/-- The typed refusal a Transfer naming a peer handle no attached sender endpoint
holds produces: the driver's inbound route reports the declared
`unattached-handle` session error with reason class `illegalState`. -/
private def fatalHandleCondition : String :=
  SpecAMQP.Client.Link.unattachedHandleCondition

/-- The peer's exact report of the fatal frame: one channel-0 Transfer naming
the unknown peer handle 99. -/
private def c4FatalReport : String := "FATAL_SENT handle=99"

/-- C4: a fatal inbound frame ends reading; public `close` closes the channel
through the writer so the peer observes EOF, reports the original stored
failure, closes the command mailbox, and a later accounting reports the terminal
close. -/
private def c4Program (hooks : Runtime.Hooks) (peer : IO.FS.Handle)
    (peerIn : IO.FS.Handle) (port : UInt16) (_hc : Runtime.HarnessClock) :
    Task.Async UInt32 := do
  match ← capture (AmqpLeanIn.Client.connect "127.0.0.1" port
      ({ caFile := some caFile } : AmqpLeanIn.Client.Options)) with
  | .error err =>
      sayA s!"C4|setup-failed|connect=error({clientErrorWord err})"
      pure 2
  | .ok client =>
      Task.Async.ofIO do
        peerIn.putStrLn "FATAL"
        peerIn.flush
      let (sent?, seen1) ← awaitPeerLine hooks peer "FATAL_SENT " 30 #[]
      match sent? with
      | none =>
          closeClientQuietly client
          sayA s!"C4|setup-failed|peer-did-not-report-the-fatal-frame|seen={showSeen seen1}"
          pure 2
      | some line =>
          if line != c4FatalReport then
            closeClientQuietly client
            sayA s!"C4|setup-failed|peer-reported-a-different-fatal-frame|expected={c4FatalReport}|line={line}"
            pure 2
          else
            match ← capture (AmqpLeanIn.Client.receive client) with
            | .ok received =>
                closeClientQuietly client
                sayA s!"C4|assertion-failed|receive=expected=error(protocol({fatalHandleCondition},illegalState))|observed=delivered({sectionsText received.message.sections})"
                pure 1
            | .error receiveError =>
                if !isProtocol fatalHandleCondition "illegalState" receiveError then do
                  closeClientQuietly client
                  sayA s!"C4|assertion-failed|receive=expected=error(protocol({fatalHandleCondition},illegalState))|observed=error({clientErrorWord receiveError})"
                  pure 1
                else
                  match ← capture (AmqpLeanIn.Client.close client) with
                  | .ok _ =>
                      sayA s!"C4|assertion-failed|close=expected=error({clientErrorWord receiveError})|observed=ok(accounting)"
                      pure 1
                  | .error closeError =>
                      if !isProtocol fatalHandleCondition "illegalState" closeError then do
                        sayA s!"C4|assertion-failed|close=expected=error({clientErrorWord receiveError})|observed=error({clientErrorWord closeError})"
                        pure 1
                      else if clientErrorText closeError != clientErrorText receiveError then do
                        sayA s!"C4|assertion-failed|close-differs-from-original|close={clientErrorText closeError}|original={clientErrorText receiveError}"
                        pure 1
                      else
                        -- Capture both terminal observations before deciding either
                        -- proposition: the accounting result and the peer's teardown.
                        let accounting ← capture (AmqpLeanIn.Client.accounting client)
                        let accountingText : String :=
                          match accounting with
                          | .error err => s!"error({clientErrorWord err})"
                          | .ok ledger => s!"ok({ledgerReport ledger})"
                        let (teardown?, seen2) ← awaitPeerLine hooks peer "TEARDOWN " 30 seen1
                        -- Evaluate each expected proposition on its own before any
                        -- decision, so a failed check still reports the other's outcome.
                        let accountingPass : Bool :=
                          match accounting with
                          | .error .closed => true
                          | _ => false
                        let teardownPass : Bool :=
                          match teardown? with
                          | some line => line == "TEARDOWN eof"
                          | none => false
                        if accountingPass && teardownPass then do
                          sayA s!"C4|ok|receive=error({clientErrorWord receiveError})|close=error({clientErrorWord closeError})|peer=TEARDOWN eof|accounting=error(closed)"
                          pure 0
                        else do
                          -- Each proposition is reported on its own: the one that holds
                          -- affirmatively, and a failure line for the one that does not.
                          if accountingPass then
                            sayA "C4|accounting-pass|accounting=error(closed)"
                          else
                            sayA s!"C4|assertion-failed|accounting=expected=error(closed)|observed={accountingText}"
                          if teardownPass then
                            sayA "C4|peer-teardown-pass|peer=TEARDOWN eof"
                          else
                            match teardown? with
                            | none =>
                                sayA s!"C4|assertion-failed|peer-did-not-report-teardown|seen={showSeen seen2}"
                            | some line =>
                                sayA s!"C4|assertion-failed|peer-teardown|expected=TEARDOWN eof|observed={line}"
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

/-- Start one peer mode, run the caller's program against it, and stop the peer.
The caller reads `READY <port>` before the runtime starts, and a harness clock
and a pre-bound listener are created for every case: only C1a and C1d pass the
clock to `connect`, and the listener keeps the TLS pump on the default-context
driver the channel's clock races expect. -/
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
  let e ← Sched.Executor.new LeanIn.Task.Item 256 1
  if case == "C1" then
    runPeer e "C1" "amqp-exchange" c1Program
  else if case == "C1a" then
    runPeer e "C1a" "amqp-zero-credit"
      (fun hooks peer peerIn port hc => c1aProgram e hooks peer peerIn port hc)
  else if case == "C1b" then
    runPeer e "C1b" "amqp-foreign-channel" c1bProgram
  else if case == "C1c" then
    runPeer e "C1c" "amqp-begin-seven" c1cProgram
  else if case == "C1d" then
    runPeer e "C1d" "amqp-zero-credit-stop"
      (fun hooks peer peerIn port hc => c1dProgram e hooks peer peerIn port hc)
  else if case == "C2" then
    runPeer e "C2" "amqp-concurrent" c2Program
  else if case == "C2a" then
    runPeer e "C2a" "amqp-window" c2aProgram
  else if case == "C2b" then
    runPeer e "C2b" "amqp-flow-missing-next-incoming" c2bProgram
  else if case == "C2c" then
    runPeer e "C2c" "amqp-flow-missing-delivery-count" c2cProgram
  else if case == "C2d" then
    runPeer e "C2d" "amqp-flow-string-credit" c2dProgram
  else if case == "C2e" then
    runPeer e "C2e" "amqp-session-field-matrix" c2eProgram
  else if case == "C2f" then
    runPeer e "C2f" "amqp-flow-handle-routing" c2fProgram
  else if case == "C3" then
    runPeer e "C3" "amqp-outcome-settlement" c3Program
  else if case == "C3a" then
    runPeer e "C3a" "amqp-reverse-range" c3aProgram
  else if case == "C4" then
    runPeer e "C4" "amqp-fatal-handle" c4Program
  else do
    IO.eprintln s!"driver|setup-failed|unknown-case|{case}"
    pure 2

end A1Driver

open A1Driver

def main : IO UInt32 := do
  match ← IO.getEnv "A1_CASE" with
  | none =>
      IO.eprintln "driver|setup-failed|A1_CASE is not set"
      return 2
  | some case =>
      try
        runCase case
      catch err =>
        IO.eprintln s!"driver|setup-failed|{err}"
        return 2
