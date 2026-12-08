import Client.Connection
import Client.Sasl
import Client.State
import Spec.Connection
import Spec.Frame

/-!
# Connection-engine behaviour

`main` runs every check pinned here against the public connection engine
(`Client.Connection.step`). C1 and C2 drive it against a deterministic in-process peer,
which is a `Spec.Connection.Endpoint` started at `START`; C5 asks the engine directly and
uses no peer at all. No socket, clock, credential or random source is read: in C1 and C2
the octets the engine writes are the only thing that crosses, and the peer reads them
through `Spec.Connection.step` exactly as it would read octets that arrived on a channel.

## The exchanges this module pins

In C1 and C2 the client writes its protocol header and the peer receives it. That
exchange is the setup for those two frame checks only: the client must be in `HDR_SENT`
and the peer in `HDR_RCVD` before the client may write `open`, because the table's send
column for `HDR_SENT` is `OPEN`. The header octets the peer is handed are the ones the
engine actually emitted, so the peer's state is established from the engine's own wire
output rather than from a transcribed header. C5 has no header preamble: it starts from
`Engine.initial` and observes the public result of one request.

The first named check is then:

    C1 Then: the local peer accepts the client's emitted open frame

It holds only when the `open` request succeeds, leaves the client in `OPEN_PIPE`, yields
exactly one octets effect, and that buffer reads through `Spec.Frame.readFrame` as an AMQP
frame on channel 0 whose performative is `open` with a `container-id` equal to the id the
request carried. The same buffer — not a re-encoding of the expected frame — is submitted
to the peer with `Spec.Connection.step`, and the check holds only if the peer accepts it.

The second check closes the handshake it sets up independently:

    C2 Then: the local peer accepts the client's emitted close frame

Its setup starts from fresh endpoints: the client writes its header, the peer receives
it, the peer writes its own legal protocol header (which is not fed to the client, so the
client stays in `HDR_SENT`), and the client's `open` then lands it in `OPEN_PIPE` while
the same open bytes take the peer to `OPEN_RCVD`. The check holds only when `.request
.close` succeeds, leaves the client in `OC_PIPE`, yields exactly one octets effect, and
that buffer reads through `Spec.Frame.readFrame` as an AMQP frame on channel 0 whose body
is exactly `.described (.ulong 24) (.list [])`; the same buffer is then submitted to the
peer with `Spec.Connection.step` and the check holds only if the peer reaches
`CLOSE_RCVD`. A refusal, a missing or extra effect, a different client state, a malformed
frame or a body other than the declared close with an empty field list is a failure, and
the peer is never shown a re-encoded frame.

The third check pins a request the connection table does not admit at all:

    C5 Then: an AMQP open sent at START is refused as illegal-state

Its given is `Engine.initial`, which is the table's `START` row; that row's send class is
`HDR`, so an `open` frame is not a send the table permits before the protocol header. The
check asks the public engine for that request and holds only when the answer is a refusal
whose condition is the artifact's `amqp:illegal-state`, whose reason class is
`illegalState`, and whose `wrote` list is empty. Any success fails it, and so does a
refusal that carries octets to write: `Except.error` has no effect list, so the refusal's
`wrote` field is the only channel through which a rejected request could still return
output octets, and a request the layer refuses writes none. The refusal's prose is
incidental and is not asserted.

The fourth check pins the SASL layer's own protocol header:

    C6 Then: a repeated SASL protocol header from HDR_SENT is refused without writes

Its given starts from `Sasl.Engine.initial` with the peer at `Endpoint.initialFor .sasl`:
the first public `sendHeader` must yield exactly one octets effect and leave the client in
`HDR_SENT`, and the peer must accept exactly those octets and reach `HDR_RCVD`. The check
then asks the same public engine for `sendHeader` once more, and holds only when the answer
is a refusal whose condition is the artifact's `amqp:illegal-state`, whose reason class is
`illegalState`, and whose `wrote` list is empty: `HDR_SENT`'s send column is `OPEN`, so a
second header is not a send the table admits, and a request the layer refuses writes no
octets. Any success fails it, and so does a refusal that carries octets to write. The
profile the engine takes is complete but selects no authentication, because the header
path does not consult it.

With no selector, `main` runs every check pinned here. A selector (`C1`, `C2`, `C5` or
`C6`) runs only the check of that name.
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

/-- The client and the peer as a check's setup leaves them. -/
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

/-- The container id the close check's open request carries. -/
def c2ContainerId : String := "client-c2"

/-- The name of the close check. -/
def c2Then : String := "C2 Then: the local peer accepts the client's emitted close frame"

/-- The protocol header the declared AMQP surface states, constructed from the
specification's constant table rather than from transcribed bytes. -/
def peerProtocolHeader : Except String SpecAMQP.Spec.Connection.ProtocolHeader :=
  match SpecAMQP.Spec.Connection.Layer.version SpecAMQP.Spec.Connection.Layer.amqp with
  | some version =>
    .ok ⟨SpecAMQP.Spec.Connection.ProtocolId.amqp, version⟩
  | none => .error "the declared surface states no AMQP protocol version"

/-- Set up the close check from fresh endpoints, independently of C1's scenario.

The client writes and the peer receives the protocol header; the peer then writes its
own legal protocol header, which is deliberately not fed to the client, leaving the
client in `HDR_SENT` and the peer in `HDR_EXCH`. The client may legally pipeline its
`open` from that state, and the peer accepts the same bytes after its own header, so a
failure here is setup, never the close check itself. -/
def c2Setup : Except String Setup :=
  let client := SpecAMQP.Client.Connection.Engine.initial
  let peer := Endpoint.initial
  match SpecAMQP.Client.Connection.step client (.request .sendHeader) with
  | .error refusal =>
    .error s!"C2 setup: the sendHeader request was refused with {refusal.condition}: \
      {refusal.detail}"
  | .ok (client, effects) =>
    match octetsEffect effects with
    | none =>
      .error s!"C2 setup: the sendHeader request produced {effects.length} effect(s), \
        and the header is one octets effect"
    | some header =>
      if client.endpoint.state != .hdrSent then
        .error s!"C2 setup: the client is in {client.endpoint.state.name} after its \
          protocol header, not HDR_SENT"
      else
        match SpecAMQP.Spec.Connection.step peer false (.arriving header) with
        | .error refusal =>
          .error s!"C2 setup: the peer refused the protocol header with \
            {refusal.condition}: {refusal.detail}"
        | .ok received =>
          if received.endpoint.state != .hdrRcvd then
            .error s!"C2 setup: the peer is in {received.endpoint.state.name} after the \
              protocol header, not HDR_RCVD"
          else
            match peerProtocolHeader with
            | .error message => .error s!"C2 setup: {message}"
            | .ok peerHeader =>
              match SpecAMQP.Spec.Connection.step received.endpoint true
                  (.header peerHeader) with
              | .error refusal =>
                .error s!"C2 setup: the peer's protocol header was refused with \
                  {refusal.condition}: {refusal.detail}"
              | .ok sent =>
                if sent.endpoint.state != .hdrExch then
                  .error s!"C2 setup: the peer is in {sent.endpoint.state.name} after \
                    sending its protocol header, not HDR_EXCH"
                else
                  match SpecAMQP.Client.Connection.step client
                      (.request (.open c2ContainerId)) with
                  | .error refusal =>
                    .error s!"C2 setup: the open request was refused with \
                      {refusal.condition}: {refusal.detail}"
                  | .ok (client, effects) =>
                    match octetsEffect effects with
                    | none =>
                      .error s!"C2 setup: the open request produced {effects.length} \
                        effect(s), and the open frame is one octets effect"
                    | some openOctets =>
                      if client.endpoint.state != .openPipe then
                        .error s!"C2 setup: the client is in \
                          {client.endpoint.state.name} after writing open, not OPEN_PIPE"
                      else
                        match SpecAMQP.Spec.Connection.step sent.endpoint false
                            (.arriving openOctets) with
                        | .error refusal =>
                          .error s!"C2 setup: the peer refused the open frame with \
                            {refusal.condition}: {refusal.detail}"
                        | .ok opened =>
                          if opened.endpoint.state != .openRcvd then
                            .error s!"C2 setup: the peer is in \
                              {opened.endpoint.state.name} after the open frame, not \
                              OPEN_RCVD"
                          else .ok { client := client, peer := opened.endpoint }

/-- The close check: the engine's `close` is one frame, it is the declared close with an
empty field list, the client is in `OC_PIPE`, and the peer accepts exactly the emitted
octets and reaches `CLOSE_RCVD`.

Each condition is reported with the observation that broke it, so a failure names the
first thing that differed: an effect list that is not one octet buffer, a client state
other than `OC_PIPE`, a buffer the frame reader refuses, a frame that is not AMQP on
channel 0, a body other than the declared close descriptor with an empty list, or the
peer's refusal or unexpected state. -/
def closeFinding (setup : Setup)
    (result : Except Refusal
      (SpecAMQP.Client.Connection.Engine × List (Effect Empty))) : Finding :=
  let label := c2Then
  match result with
  | .error refusal =>
    { label, passed := false,
      detail := s!"the close request was refused with {refusal.condition}: {refusal.detail}" }
  | .ok (client, effects) =>
    match octetsEffect effects with
    | none =>
      { label, passed := false,
        detail := s!"the close request produced {effects.length} effect(s), and the peer \
          needs exactly one octets effect to read a close frame" }
    | some emitted =>
      if client.endpoint.state != .ocPipe then
        { label, passed := false,
          detail := s!"the client is in {client.endpoint.state.name} after writing close, \
            not OC_PIPE" }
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
            if body != .described (.ulong 24) (.list []) then
              { label, passed := false,
                detail := s!"the emitted close body is {repr body}, not the declared close \
                  descriptor with an empty field list" }
            else
              match SpecAMQP.Spec.Connection.step setup.peer false (.arriving emitted) with
              | .error refusal =>
                { label, passed := false,
                  detail := s!"the local peer refused the close frame with \
                    {refusal.condition}: {refusal.detail}" }
              | .ok accepted =>
                if accepted.endpoint.state != .closeRcvd then
                  { label, passed := false,
                    detail := s!"the peer is in {accepted.endpoint.state.name} after the \
                      close frame, not CLOSE_RCVD" }
                else { label, passed := true, detail := "" }

/-- The close check, with its setup performed first. -/
def c2Findings : Except String (List Finding) := do
  let setup ← c2Setup
  return [closeFinding setup
    (SpecAMQP.Client.Connection.step setup.client (.request .close))]

/-- The container id the open request the table refuses names. -/
def c5ContainerId : String := "client-c5"

/-- The name of the `open`-at-START check. -/
def c5Then : String := "C5 Then: an AMQP open sent at START is refused as illegal-state"

/-- The `open`-at-START check: a frame the table does not permit at the client's initial
moment is the layer's illegal-state refusal rather than an emission.

The condition and class are the artifact's and the corpus's names for that failure, and
both are fields of the public refusal. The check holds only when the request is refused
with exactly those two values and the refusal writes no octets; any success fails it,
including the no-op success that returns the engine unchanged with an empty effect list.
`Except.error` carries no effect list, so the refusal's `wrote` field is the channel
through which a rejected request could still return output octets, and it must be empty.
The refusal's prose is incidental and is not asserted. -/
def openedAtStartFinding
    (result : Except Refusal
      (SpecAMQP.Client.Connection.Engine × List (Effect Empty))) : Finding :=
  let label := c5Then
  match result with
  | .ok (_, effects) =>
    { label, passed := false,
      detail := s!"the open request at START succeeded with {effects.length} effect(s), \
        and the table's START row does not permit an open frame" }
  | .error refusal =>
    if refusal.condition != "amqp:illegal-state" then
      { label, passed := false,
        detail := s!"the open request at START was refused with the condition \
          {refusal.condition}, not amqp:illegal-state" }
    else if refusal.reasonClass != "illegalState" then
      { label, passed := false,
        detail := s!"the open refusal's reason class is {refusal.reasonClass}, not \
          illegalState" }
    else if !refusal.wrote.isEmpty then
      { label, passed := false,
        detail := s!"the open refusal at START carries {refusal.wrote.length} written \
          octet buffer(s), and a refusal the table raises writes no octets" }
    else { label, passed := true, detail := "" }

/-- The `open`-at-START check, performed against a client that has exchanged nothing. -/
def c5Findings : Except String (List Finding) :=
  return [openedAtStartFinding
    (SpecAMQP.Client.Connection.step SpecAMQP.Client.Connection.Engine.initial
      (.request (.open c5ContainerId)))]

/-- The name of the repeated-header check. -/
def c6Then : String :=
  "C6 Then: a repeated SASL protocol header from HDR_SENT is refused without writes"

/-- A complete profile for the repeated-header check.

`Sasl.step` requires a profile and its instance even for the header, but the header
branch selects no mechanism and reads no profile field. A complete instance that selects
no authentication keeps the check about the header alone, without a selection policy the
scenario would otherwise pin. -/
structure C6Profile where
  label : String

/-- The profile value the repeated-header check hands the SASL engine. -/
def c6Profile : C6Profile := { label := "c6" }

instance : SpecAMQP.Client.BrokerProfile.BrokerProfile C6Profile where
  name profile := profile.label
  renderAddress _ address _ := Except.ok (String.intercalate "/" address.segments)
  selectAuthentication _ _ := SpecAMQP.Client.BrokerProfile.Authentication.none
  annotate _ annotations := annotations
  mapOutcome _ outcome := outcome
  capabilities _ := SpecAMQP.Client.BrokerProfile.Capabilities.empty

/-- Write the SASL protocol header through the public request and let the local peer
receive exactly the octets the send emitted.

A refusal, an effect list that is not one octets effect, a client state other than
`HDR_SENT`, or a peer that refuses the header or lands anywhere other than `HDR_RCVD`
leaves the exchange outside the state the repeated-header check starts from, so it is
reported as setup rather than as the check about the repeated header. -/
def c6Setup : Except String SpecAMQP.Client.Sasl.Engine := do
  let client := SpecAMQP.Client.Sasl.Engine.initial
  let peer := Endpoint.initialFor .sasl
  match SpecAMQP.Client.Sasl.step c6Profile client (.request .sendHeader) with
  | .error refusal =>
    .error s!"C6 setup: the sendHeader request was refused with {refusal.condition}: \
      {refusal.detail}"
  | .ok (client, effects) =>
    match octetsEffect effects with
    | none =>
      .error s!"C6 setup: the sendHeader request produced {effects.length} effect(s), and \
        the SASL header is one octets effect"
    | some header =>
      if client.endpoint.state != .hdrSent then
        .error s!"C6 setup: the client is in {client.endpoint.state.name} after its SASL \
          protocol header, not HDR_SENT"
      else
        match SpecAMQP.Spec.Connection.step peer false (.arriving header) with
        | .error refusal =>
          .error s!"C6 setup: the peer refused the SASL protocol header with \
            {refusal.condition}: {refusal.detail}"
        | .ok accepted =>
          if accepted.endpoint.state != .hdrRcvd then
            .error s!"C6 setup: the peer is in {accepted.endpoint.state.name} after the \
              SASL protocol header, not HDR_RCVD"
          else .ok client

/-- The repeated-header check: a second SASL protocol header from `HDR_SENT` is the
layer's illegal-state refusal and writes no octets.

`HDR_SENT`'s send column is `OPEN`, so a second header is refused at the moment rather
than the octets. The check holds only when the refusal carries exactly the artifact's
condition and class and writes nothing; any success fails it, including the no-op success
that returns the engine unchanged, and a refusal with the expected condition and class but
a non-empty `wrote` fails at the empty-writes condition. `Except.error` carries no effect
list, so `wrote` is the only channel through which a refused request could still return
output octets. The refusal's prose is incidental and is not asserted. -/
def repeatedHeaderFinding
    (result : Except Refusal
      (SpecAMQP.Client.Sasl.Engine × List (Effect Empty))) : Finding :=
  let label := c6Then
  match result with
  | .ok (_, effects) =>
    { label, passed := false,
      detail := s!"the repeated sendHeader succeeded with {effects.length} effect(s), and \
        HDR_SENT's send column does not admit a second protocol header" }
  | .error refusal =>
    if refusal.condition != "amqp:illegal-state" then
      { label, passed := false,
        detail := s!"the repeated sendHeader was refused with the condition \
          {refusal.condition}, not amqp:illegal-state" }
    else if refusal.reasonClass != "illegalState" then
      { label, passed := false,
        detail := s!"the repeated sendHeader refusal's reason class is \
          {refusal.reasonClass}, not illegalState" }
    else if !refusal.wrote.isEmpty then
      { label, passed := false,
        detail := s!"the repeated sendHeader refusal carries {refusal.wrote.length} \
          written octet buffer(s), and a refusal the table raises writes no octets" }
    else { label, passed := true, detail := "" }

/-- The repeated-header check, with the first exchange performed first. -/
def c6Findings : Except String (List Finding) := do
  let client ← c6Setup
  return [repeatedHeaderFinding
    (SpecAMQP.Client.Sasl.step c6Profile client (.request .sendHeader))]

/-- Every check pinned in this module, by selector. -/
def pinned : List (String × Except String (List Finding)) :=
  [("C1", c1Findings), ("C2", c2Findings), ("C5", c5Findings), ("C6", c6Findings)]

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
