import Client.Connection
import Client.State
import Spec.Connection
import Spec.Frame

/-!
# Connection-engine behaviour at a local peer

`main` drives the public connection engine (`Client.Connection.step`) against a
deterministic in-process peer, which is a `Spec.Connection.Endpoint` started at `START`.
No socket, clock, credential or random source is read: octets the engine writes are the
only thing that crosses, and the peer reads them through `Spec.Connection.step` exactly as
it would read octets that arrived on a channel.

## The exchange this module pins

The client writes its protocol header and the peer receives it. That exchange is the
setup for every connection-level check here: the client must be in `HDR_SENT` and the peer
in `HDR_RCVD` before the client may write `open`, because the table's send column for
`HDR_SENT` is `OPEN`. The header octets the peer is handed are the ones the engine
actually emitted, so the peer's state is established from the engine's own wire output
rather than from a transcribed header.

The named check is then:

    C1 Then: the local peer accepts the client's emitted open frame

It holds only when the `open` request succeeds, leaves the client in `OPEN_PIPE`, yields
exactly one octets effect, and that buffer reads through `Spec.Frame.readFrame` as an AMQP
frame on channel 0 whose performative is `open` with a `container-id` equal to the id the
request carried. The same buffer — not a re-encoding of the expected frame — is submitted
to the peer with `Spec.Connection.step`, and the check holds only if the peer accepts it.

With no selector, `main` runs every check pinned here. A selector (`C1`) runs only the
check of that name.
-/

namespace SpecAMQP.Client.Test.Connection

open SpecAMQP.Client.State (Effect)
open SpecAMQP.Harness (Octets)
open SpecAMQP.Spec.Connection (Endpoint Refusal State)
open SpecAMQP.Spec.Frame (Frame FrameType)

/-- One check's outcome, reported whether it passed or not. -/
structure Finding where
  label : String
  passed : Bool
  detail : String

/-- The container id the open request carries and the emitted frame must declare. -/
def containerId : String := "client-c1"

/-- The name of the connection-level check. -/
def c1Then : String := "C1 Then: the local peer accepts the client's emitted open frame"

/-- The client and the peer after the protocol header has crossed both ways. -/
structure Setup where
  client : SpecAMQP.Client.Connection.Engine
  peer : Endpoint

/-- The buffer one octets effect carries, or `none` where the effects are anything else.

The checks here care only about a single octets effect: a notification or a channel close
is not the frame the peer reads, and a missing or extra effect is a different outcome from
the one a frame write produces. -/
def octetsEffect (effects : List (Effect Empty)) : Option Octets :=
  match effects with
  | [Effect.octets data] => some data
  | _ => none

/-- Write the protocol header through the public request and let the peer receive exactly
the octets the engine emitted.

A refusal, an effect that is not octets, or either endpoint landing anywhere other than
`HDR_SENT`/`HDR_RCVD` leaves the exchange outside the state in which `open` is legal, so it
is reported as setup rather than as a check about `open`. -/
def preamble : Except String Setup := do
  let client := SpecAMQP.Client.Connection.Engine.initial
  let peer := Endpoint.initial
  match SpecAMQP.Client.Connection.step client (.request .sendHeader) with
  | .error refusal =>
    .error s!"the sendHeader request was refused with {refusal.condition}: {refusal.detail}"
  | .ok (client, effects) =>
    match octetsEffect effects with
    | none =>
      .error s!"the sendHeader request produced {effects.length} effect(s), and the header \
        is one octets effect"
    | some header =>
      if client.endpoint.state != .hdrSent then
        .error s!"the client is in {client.endpoint.state.name} after its protocol header, \
          not HDR_SENT"
      else
        match SpecAMQP.Spec.Connection.step peer false (.arriving header) with
        | .error refusal =>
          .error s!"the peer refused the protocol header with {refusal.condition}: \
            {refusal.detail}"
        | .ok accepted =>
          if accepted.endpoint.state != .hdrRcvd then
            .error s!"the peer is in {accepted.endpoint.state.name} after the protocol \
              header, not HDR_RCVD"
          else .ok { client := client, peer := accepted.endpoint }

/-- The peer's acceptance of one frame buffer, as a check detail. -/
def peerAcceptance (peer : Endpoint) (octets : Octets) : Except String Unit :=
  match SpecAMQP.Spec.Connection.step peer false (.arriving octets) with
  | .error refusal =>
    .error s!"the local peer refused the open frame with {refusal.condition}: {refusal.detail}"
  | .ok _ => .ok ()

/-- The connection check: the engine's `open` is one frame, it is the `open` the request
asked for, the client is in `OPEN_PIPE`, and the peer accepts exactly the emitted octets.

Each condition is reported with the observation that broke it, so a failure names the
first thing that differed: an effect list that is not one octet buffer, a client state
other than `OPEN_PIPE`, a buffer the frame reader refuses, a frame that is not AMQP on
channel 0, a performative other than `open`, a container id other than the requested one,
or the peer's refusal. -/
def openFinding (setup : Setup)
    (result : Except Refusal
      (SpecAMQP.Client.Connection.Engine × List (Effect Empty))) : Finding :=
  let label := c1Then
  match result with
  | .error refusal =>
    { label, passed := false,
      detail := s!"the open request was refused with {refusal.condition}: {refusal.detail}" }
  | .ok (client, effects) =>
    match octetsEffect effects with
    | none =>
      { label, passed := false,
        detail := s!"the open request produced {effects.length} effect(s), and the peer \
          needs exactly one octets effect to read an open frame" }
    | some emitted =>
      if client.endpoint.state != .openPipe then
        { label, passed := false,
          detail := s!"the client is in {client.endpoint.state.name} after writing open, \
            not OPEN_PIPE" }
      else
        match SpecAMQP.Spec.Frame.readFrame emitted with
        | .error refusal =>
          { label, passed := false,
            detail := s!"the emitted {emitted.size}-octet buffer does not read as a frame: \
              {refusal.message}" }
        | .ok (frame, _) =>
          if frame.frameType != .amqp then
            { label, passed := false,
              detail := "the emitted frame is not an AMQP frame" }
          else if frame.channel != 0 then
            { label, passed := false,
              detail := s!"the emitted frame is on channel {frame.channel}, not channel 0" }
          else match frame.body with
          | none =>
            { label, passed := false,
              detail := "the emitted frame carries no performative" }
          | some body =>
            let role := SpecAMQP.Spec.Connection.roleOfBody body
            if role != .open then
              { label, passed := false,
                detail := s!"the emitted frame's performative is {role.name}, not open" }
            else
              match SpecAMQP.Spec.Connection.fieldValue "open" "container-id" body with
              | none =>
                { label, passed := false,
                  detail := "the open performative carries no container-id" }
              | some (.string declared) =>
                if declared != containerId then
                  { label, passed := false,
                    detail := s!"the open declares container id {declared}, not {containerId}" }
                else
                  match peerAcceptance setup.peer emitted with
                  | .error detail => { label, passed := false, detail }
                  | .ok _ => { label, passed := true, detail := "" }
              | some other =>
                { label, passed := false,
                  detail := s!"the open's container-id field is not a string but holds a \
                    {SpecAMQP.Spec.Codec.typeName other}" }

/-- The connection check, with its setup performed first. -/
def c1Findings : Except String (List Finding) := do
  let setup ← preamble
  return [openFinding setup
    (SpecAMQP.Client.Connection.step setup.client (.request (.open containerId)))]

/-- Every check pinned in this module, by selector. -/
def pinned : List (String × Except String (List Finding)) :=
  [("C1", c1Findings)]

/-- The checks one invocation runs: every pinned check when no selector is given, and the
one named check otherwise. -/
def select (args : List String) :
    Except String (List (String × Except String (List Finding))) :=
  match args with
  | [] => .ok pinned
  | [name] =>
    match pinned.find? (fun entry => entry.1 == name) with
    | some entry => .ok [entry]
    | none => .error s!"unknown check selector {name}; the pinned checks are \
      {String.intercalate ", " (pinned.map (fun entry => entry.1))}"
  | _ => .error "expected at most one check selector"

/-- Print each outcome and the summary, exiting non-zero when any check failed. -/
def report (findings : List Finding) : IO UInt32 := do
  for finding in findings do
    if finding.passed then IO.println s!"ok   {finding.label}"
    else IO.println s!"FAIL {finding.label}: {finding.detail}"
  let failures := findings.filter (fun finding => !finding.passed)
  if failures.isEmpty then
    IO.println s!"connection: {findings.length} check(s) passed"
    return 0
  else
    IO.println s!"connection: {failures.length} of {findings.length} check(s) failed"
    return 1

/-- Run the selected checks, reporting a setup failure before any check runs. -/
def run (args : List String) : IO UInt32 := do
  match select args with
  | .error message =>
    IO.println s!"FAIL setup: {message}"
    return 2
  | .ok contracts =>
    let mut findings : List Finding := []
    for (name, result) in contracts do
      match result with
      | .error message =>
        IO.println s!"FAIL setup ({name}): {message}"
        return 2
      | .ok contractFindings => findings := findings ++ contractFindings
    report findings

end SpecAMQP.Client.Test.Connection

/-- The module's entry point: `lean --run` looks for a root `main`. -/
def main (args : List String) : IO UInt32 := SpecAMQP.Client.Test.Connection.run args
