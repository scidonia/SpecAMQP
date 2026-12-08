import Client.Session
import Spec.Frame
import Spec.Session

/-!
# The client session's begin and end at the loopback boundary

`main` drives two requirements a downstream application relies on.

The first is the session's own lifecycle. A caller creates a session on a channel and
offers it a begin and then an end through `Client.Session.Session.step`, threading each
returned session into the next call. The caller observes `beginSent` and then `endSent`,
and a peer that decodes the *emitted* octets with `Spec.Frame.readFrame` accepts them in
order, on the channel the session was created on, reaching `beginRcvd` and then
`endRcvd`.

The second is the refusal of an illegal transition. After one begin whose frame the peer
accepted, a second begin offered to the returned session is refused: the result is an
error, its condition is the artifact's `illegal-state`, its reason class is
`illegalState`, and the session the caller still holds is `beginSent`.

The peer is the specification's own session machine stepped with the client's frames; it
runs in memory. Nothing here reads a socket, a clock, a random source, or a file, and no
check asserts on what a mock was told: every peer observation is made on the octets the
client emitted.
-/

namespace SpecAMQP.Client.Test.Session

open SpecAMQP.Client.State (Event Effect)
open SpecAMQP.Harness (Octets)

/-- The client session a downstream caller holds. -/
abbrev ClientSession := SpecAMQP.Client.Session.Session

/-- The specification's session endpoint, used as the loopback peer. -/
abbrev PeerSession := SpecAMQP.Spec.Session.Session

/-- The refusal the client session layer reports. -/
abbrev ClientRefusal := SpecAMQP.Client.Session.Refusal

/-- The notification the client session layer emits to its application. -/
abbrev ClientNotification := SpecAMQP.Client.Session.Notification

/-- Where a client session is in its begin/end lifecycle. -/
abbrev ClientStatus := SpecAMQP.Client.Session.Status

/-- One check's outcome, reported whether it passed or not. -/
structure Finding where
  label : String
  passed : Bool
  detail : String

/-- A check that did not pass, with what was observed instead. -/
def failed (label detail : String) : Finding := { label, passed := false, detail }

/-- Record the answer a check produced: a detail on success, the observation on failure. -/
def checked (label : String) (result : Except String String) : Finding :=
  match result with
  | .ok detail => { label, passed := true, detail }
  | .error detail => { label, passed := false, detail }

/-- The lifecycle name of a client status. -/
def statusName : ClientStatus → String
  | .unmapped => "unmapped"
  | .beginSent => "beginSent"
  | .endSent => "endSent"

/-- Offer one request to a client session, as an application does. -/
def offer (session : ClientSession) (request : SpecAMQP.Client.Session.Request) :
    Except ClientRefusal (ClientSession × List (Effect ClientNotification)) :=
  SpecAMQP.Client.Session.Session.step session (Event.request request)

/-- The channel buffers an operation emitted, in order. -/
def emittedBytes (effects : List (Effect ClientNotification)) : List Octets :=
  effects.filterMap (fun effect =>
    match effect with
    | .octets data => some data
    | _ => none)

/-- The one channel buffer an operation emitted, which is the frame it wrote. -/
def singleFrame (effects : List (Effect ClientNotification)) : Except String Octets :=
  match emittedBytes effects with
  | [data] => .ok data
  | [] => .error "the request emitted no channel octets"
  | bytes =>
      .error s!"the request emitted {bytes.length} channel buffers, and one frame was expected"

/-- Feed one emitted buffer to the loopback peer: decode it with the frame reader, then
step the specification's session endpoint with the parsed channel, body, and payload.
The emitted buffer is one frame the session wrote, so the reader must consume all of it:
a parse that stops short leaves trailing octets the peer would never see, and the buffer
is refused as a frame boundary defect rather than accepted on its valid prefix. -/
def accept (peer : PeerSession) (octets : Octets) :
    Except String (PeerSession × SpecAMQP.Spec.Frame.Frame) := do
  let read ←
    match SpecAMQP.Spec.Frame.readFrame octets with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the frame reader refused the emitted octets: {refusal.message}"
  let frame := read.1
  let consumed := read.2
  if consumed ≠ octets.size then
    .error s!"the frame reader consumed {consumed} of the {octets.size} emitted octets, \
      leaving {octets.size - consumed} unconsumed; one complete frame was expected"
  let body ←
    match frame.body with
    | some body => .ok body
    | none => .error "the emitted frame carries no performative body"
  let next ←
    match SpecAMQP.Spec.Session.step peer false frame.channel body frame.payload with
    | .ok next => .ok next
    | .error refusal => .error s!"the peer refused the frame: {refusal.detail}"
  .ok (next, frame)

/-- The channel the caller creates its session on, and the begin values it chooses: a
locally initiated begin's three mandatory fields are the caller's flow-control policy. -/
def sessionChannel : Nat := 7
def beginNextOutgoingId : Nat := 0
def beginIncomingWindow : Nat := 5000
def beginOutgoingWindow : Nat := 5000

/-- The begin then end the caller sends, or the step that refused one of them. -/
def lifecycleSteps :
    Except String
      (ClientSession × List (Effect ClientNotification) ×
       ClientSession × List (Effect ClientNotification)) := do
  let session ←
    match SpecAMQP.Client.Session.Session.new sessionChannel with
    | .ok session => .ok session
    | .error refusal => .error s!"the caller's session was refused: {refusal.message}"
  let (begun, beginEffects) ←
    match offer session (.begin beginNextOutgoingId beginIncomingWindow beginOutgoingWindow) with
    | .ok result => .ok result
    | .error refusal => .error s!"the begin request was refused: {refusal.message}"
  let (ended, endEffects) ←
    match offer begun .end_ with
    | .ok result => .ok result
    | .error refusal => .error s!"the end request was refused: {refusal.message}"
  .ok (begun, beginEffects, ended, endEffects)

/-- The begin and end a caller sends are observed in the caller's sessions and accepted
by the peer, in order, on the caller's channel. -/
def lifecycleFindings : List Finding :=
  match lifecycleSteps with
  | .error message =>
      [failed "the caller sends a begin and then an end on its session" message]
  | .ok (begun, beginEffects, ended, endEffects) =>
      let beginAccepted := do
        let octets ← singleFrame beginEffects
        accept SpecAMQP.Spec.Session.Session.initial octets
      let peerAfterBegin :=
        match beginAccepted with
        | .ok (peer, _) => peer
        | .error _ => SpecAMQP.Spec.Session.Session.initial
      let beginFrame := beginAccepted.map (fun (_, frame) => frame)
      let endAccepted := do
        let octets ← singleFrame endEffects
        accept peerAfterBegin octets
      let endFrame := endAccepted.map (fun (_, frame) => frame)
      [ checked "the begin leaves the caller's session in beginSent"
          (if begun.status == .beginSent then .ok (statusName begun.status)
           else .error s!"the session is {statusName begun.status}"),
        checked "the end leaves the caller's session in endSent"
          (if ended.status == .endSent then .ok (statusName ended.status)
           else .error s!"the session is {statusName ended.status}"),
        checked "the begin request emits one frame buffer"
          (singleFrame beginEffects |>.map (fun octets => s!"{octets.size} octets")),
        checked "the emitted begin is a frame on the caller's channel"
          (beginFrame.bind (fun frame =>
            if frame.channel == sessionChannel then .ok s!"channel {frame.channel}"
            else .error s!"the frame carries channel {frame.channel}, and the session was \
              created on channel {sessionChannel}")),
        checked "the loopback peer accepts the begin and reaches beginRcvd"
          (beginAccepted.bind (fun (peer, _) =>
            if peer.state == .beginRcvd then .ok "BEGIN_RCVD"
            else .error s!"the peer is in {SpecAMQP.Spec.Session.State.name peer.state}")),
        checked "the end request emits one frame buffer"
          (singleFrame endEffects |>.map (fun octets => s!"{octets.size} octets")),
        checked "the emitted end is a frame on the caller's channel"
          (endFrame.bind (fun frame =>
            if frame.channel == sessionChannel then .ok s!"channel {frame.channel}"
            else .error s!"the frame carries channel {frame.channel}, and the session was \
              created on channel {sessionChannel}")),
        checked "the loopback peer accepts the end and reaches endRcvd"
          (match singleFrame endEffects with
           | .error message =>
               .error s!"no end frame reached the peer, which remains \
                 {SpecAMQP.Spec.Session.State.name peerAfterBegin.state}: {message}"
           | .ok octets =>
               (accept peerAfterBegin octets).bind (fun (peer, _) =>
                 if peer.state == .endRcvd then .ok "END_RCVD"
                 else .error s!"the peer is in \
                   {SpecAMQP.Spec.Session.State.name peer.state}")) ]

/-- A second begin offered to the already begun session is refused with the artifact's
illegal-state condition and reason class, and the caller's session stays begun. -/
def illegalTransitionFindings : List Finding :=
  match SpecAMQP.Client.Session.Session.new sessionChannel with
  | .error refusal =>
      [failed "the caller creates a session on its channel" refusal.message]
  | .ok session =>
      match offer session
          (.begin beginNextOutgoingId beginIncomingWindow beginOutgoingWindow) with
      | .error refusal =>
          [failed "the loopback peer accepts the begin and reaches beginRcvd"
             s!"the begin request was refused: {refusal.message}"]
      | .ok (begun, beginEffects) =>
          let beginAccepted := do
            let octets ← singleFrame beginEffects
            accept SpecAMQP.Spec.Session.Session.initial octets
          let second := offer begun
            (.begin beginNextOutgoingId beginIncomingWindow beginOutgoingWindow)
          [ checked "the loopback peer accepts the begin and reaches beginRcvd"
              (beginAccepted.bind (fun (peer, _) =>
                if peer.state == .beginRcvd then .ok "BEGIN_RCVD"
                else .error s!"the peer is in \
                  {SpecAMQP.Spec.Session.State.name peer.state}")),
            checked "a second begin on the begun session is refused"
              (match second with
               | .error refusal => .ok refusal.message
               | .ok _ =>
                   .error "the second begin was accepted and returned a session"),
            checked "the second begin is refused with the illegal-state condition"
              (match second with
               | .error refusal =>
                   if refusal.condition == SpecAMQP.Client.Session.illegalStateCondition then
                     .ok refusal.condition
                   else .error s!"the refusal condition is {refusal.condition}, and \
                     {SpecAMQP.Client.Session.illegalStateCondition} was expected"
               | .ok _ =>
                   .error "the second begin was accepted, so no refusal condition was reported"),
            checked "the second begin's refusal has the illegalState reason class"
              (match second with
               | .error refusal =>
                   if refusal.reasonClass == "illegalState" then .ok refusal.reasonClass
                   else .error s!"the refusal reason class is {refusal.reasonClass}, and \
                     illegalState was expected"
               | .ok _ =>
                   .error "the second begin was accepted, so no refusal reason class was \
                     reported"),
            checked "the caller's session is still beginSent after the refused begin"
              (if begun.status == .beginSent then .ok (statusName begun.status)
               else .error s!"the session is {statusName begun.status}") ]

/-- Report every check, then the count, and fail the run if any check did not pass. -/
def report (findings : List Finding) : IO UInt32 := do
  for finding in findings do
    if finding.passed then IO.println s!"ok   {finding.label}"
    else IO.println s!"FAIL {finding.label}: {finding.detail}"
  let failures := findings.filter (fun finding => !finding.passed)
  if failures.isEmpty then
    IO.println s!"session lifecycle: {findings.length} check(s) passed"
    return 0
  else
    IO.println s!"session lifecycle: {failures.length} of {findings.length} check(s) failed"
    IO.Process.exit 1

def main : IO UInt32 :=
  report (lifecycleFindings ++ illegalTransitionFindings)

end SpecAMQP.Client.Test.Session

/-- The module's entry point: `lean --run` looks for a root `main`. -/
def main : IO UInt32 := SpecAMQP.Client.Test.Session.main
