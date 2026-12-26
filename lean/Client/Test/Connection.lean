import Client.Connection
import Client.Sasl
import Client.State
import Spec.Connection
import Spec.Frame

/-!
# Connection and SASL engine behaviour

`main` runs every check pinned here against the public client engines:
`Client.Connection.step` for the connection-layer requests (C1, C2, C5, C8o and C8c) and
`Client.Sasl.step` for the SASL protocol header and initiation (C3, C4, C6, C7 and C8s).
C1, C2, C8o and C8c drive the connection engine against a deterministic in-process peer,
which is a `Spec.Connection.Endpoint` started at `START`; C5 asks the connection engine
directly and uses no peer; C3, C4, C6, C7 and C8s drive the SASL engine against a
SASL-layer peer. No socket, clock,
credential or random source is read: the octets an engine writes are the only thing that
crosses, and the peer reads them through `Spec.Connection.step` exactly as it would read
octets that arrived on a channel.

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

The next three checks pin the SASL layer's initiation, which is the profile's selection
written as a `sasl-init`:

    C3 Then: the local peer accepts the client's SASL initiation naming PLAIN
    C4 Then: the local peer accepts the client's SASL initiation naming ANONYMOUS
    C7 Then: a selected SASL mechanism the peer did not announce is refused as unsupported

Each starts afresh and exchanges both SASL protocol headers through the public engine: the
client writes its header, the peer receives exactly those octets and writes its own
declared SASL header, and the client receives the peer's exact header octets through
`Client.Sasl.step`. The peer then announces one mechanism through a `sasl-mechanisms`
frame the frame writer produced, and the client receives exactly those octets. C3 and C4
use a profile that names the announced mechanism, PLAIN or ANONYMOUS; C7 announces
ANONYMOUS while its profile names PLAIN, so the selected mechanism is absent from the
peer's exact list. C3 and C4 hold only when the public initiate call emits exactly one
octets effect, leaves the client waiting for the outcome, emits a SASL frame on channel 0
whose body is the declared `sasl-init` naming the selected mechanism, and the peer accepts
exactly those emitted octets and waits for the outcome. C7 holds only when the same call
is refused with the reason class `unsupported`, the layer's `framing-error` condition and
an empty `wrote` list: the selection is not offered, so this is the membership refusal
rather than a generic error, and the refused request puts no octets on the wire.

With no selector, `main` runs every check pinned here.

The fifth and sixth checks pin the octets an emission carries:

    C8o Then: the emitted open frame is exactly the frame writer's output for the requested open
    C8c Then: the emitted close frame is exactly the frame writer's output for the declared close

Each starts from a client in a state where its request is legal — C8o from C1's header
preamble, C8c from the exchange C2 performs — and asks the public connection engine for
exactly one request. The check requires the result to be one octets effect whose buffer is
byte for byte `Spec.Frame.writeFrame`'s answer for a frame the check builds itself: an AMQP
frame on channel 0 with the minimum DOFF, no extended header and no payload, whose body is
the declared `open` descriptor naming the requested container id, or the declared `close`
descriptor with an empty field list. The expected frame is assembled from the request and
the declared surface, never by reading the emitted buffer back, and the comparison is over
the whole octet array, so a refusal, a missing or extra effect, a differently sized buffer
or any differing byte fails.

The final check compares the SASL initiation the public engine emits with the frame
writer's own output:

    C8s Then: the emitted SASL initiation is exactly the frame writer's output for the selected mechanism

It starts from the exchange C3 performs, asks the engine for one initiation, and requires
one octets effect whose buffer is byte for byte `Spec.Frame.writeFrame`'s answer for a SASL
frame on channel 0, with the minimum DOFF and no extended header or payload, whose body is
the declared `sasl-init` descriptor naming the selected mechanism. The expected frame is
assembled from the declared surface and the selection, never by reading the emitted buffer
back.

A selector (`C1`, `C2`, `C3`, `C4`, `C5`, `C6`, `C7`, `C8o`, `C8c`, `C8s` or `C9`) runs
only the check of that name.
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

/-- An AMQP frame on channel 0 with the minimum header and no extended header or payload:
the envelope a connection-level performative uses. -/
def performativeFrame (body : SpecAMQP.Spec.Codec.Value) : Frame :=
  { doff := SpecAMQP.Spec.Frame.minDoff
    frameType := FrameType.amqp
    channel := 0
    extended := #[]
    body := some body
    payload := #[] }

/-- The declared surface's descriptor for a performative type, as the `ulong` a described
body names it with. -/
def declaredDescriptor (typeName : String) : Except String SpecAMQP.Spec.Codec.Value :=
  match SpecAMQP.Generated.Oasis.descriptorOf typeName with
  | some descriptor =>
    .ok (.ulong (descriptor.domain * 2 ^ 32 + descriptor.code))
  | none => .error s!"the declared surface does not define the {typeName} performative"

/-- The open frame the C8o check expects: the declared `open` performative naming the
container id the request carries, in the connection-level frame envelope. -/
def expectedOpenFrame : Except String Frame := do
  let descriptor ← declaredDescriptor "open"
  return performativeFrame (.described descriptor (.list [.string containerId]))

/-- The close frame the C8c check expects: the declared `close` performative with an empty
field list, in the connection-level frame envelope. -/
def expectedCloseFrame : Frame :=
  performativeFrame (.described (.ulong 24) (.list []))

/-- The exact-output check: the one octets effect an operation emitted is byte for byte the
frame writer's output for the frame the check expects.

The expected frame is built from the request and the declared surface, never by reading the
emitted buffer back, so the comparison is over the whole array: a refusal, an effect list
that is not one octet buffer, a writer refusal, a different size, or any differing byte
fails. -/
def exactFrameFinding {Engine : Type} (label : String) (expected : Except String Frame)
    (result : Except Refusal (Engine × List (Effect Empty))) : Finding :=
  match result with
  | .error refusal =>
    { label, passed := false,
      detail := s!"the request was refused with {refusal.condition}: {refusal.detail}" }
  | .ok (_, effects) =>
    match octetsEffect effects with
    | none =>
      { label, passed := false,
        detail := s!"the request produced {effects.length} effect(s), and the emitted frame \
          is one octets effect" }
    | some emitted =>
      match expected with
      | .error message => { label, passed := false, detail := message }
      | .ok frame =>
        match SpecAMQP.Spec.Frame.writeFrame frame with
        | .error refusal =>
          { label, passed := false,
            detail := s!"the frame writer refused the expected frame with \
              {refusal.reasonClass}: {refusal.message}" }
        | .ok expectedBytes =>
          if emitted != expectedBytes then
            { label, passed := false,
              detail := s!"the emitted {emitted.size}-octet buffer is not the writer's \
                {expectedBytes.size}-octet output for the expected frame: emitted \
                {SpecAMQP.Harness.toHex emitted}, expected \
                {SpecAMQP.Harness.toHex expectedBytes}" }
          else { label, passed := true, detail := "" }

/-- The name of the open exact-output check. -/
def c8oThen : String :=
  "C8o Then: the emitted open frame is exactly the frame writer's output for the requested open"

/-- The open exact-output check: the public `open`'s one octets effect equals the writer's
output for the expected open frame. -/
def c8oFindings : Except String (List Finding) := do
  let setup ← preamble
  return [exactFrameFinding c8oThen expectedOpenFrame
    (SpecAMQP.Client.Connection.step setup.client (.request (.open containerId)))]

/-- The name of the close exact-output check. -/
def c8cThen : String :=
  "C8c Then: the emitted close frame is exactly the frame writer's output for the declared close"

/-- The close exact-output check: the public `close`'s one octets effect equals the writer's
output for the expected close frame. -/
def c8cFindings : Except String (List Finding) := do
  let setup ← c2Setup
  return [exactFrameFinding c8cThen (.ok expectedCloseFrame)
    (SpecAMQP.Client.Connection.step setup.client (.request .close))]

/-- The constructor octet the declared surface gives the `sym8` symbol encoding: the
element constructor a `multiple symbol` field's array carries. -/
def sym8Constructor : Except String UInt8 :=
  match SpecAMQP.Generated.Oasis.encodings.find?
      (fun encoding => encoding.name == some "sym8") with
  | some encoding => .ok (UInt8.ofNat encoding.code)
  | none => .error "the declared surface defines no sym8 symbol encoding"

/-- A `sasl-mechanisms` body announcing exactly the given mechanisms.

The `sasl-server-mechanisms` field is declared `multiple symbol`, so its value is an array
whose element constructor is the declared symbol encoding; a plain list of symbols is not
the shape that field admits. Both the descriptor and the element constructor are read from
the generated declaration tables rather than transcribed. -/
def mechanismsBody (mechanisms : List String) :
    Except String SpecAMQP.Spec.Codec.Value := do
  let descriptor ← declaredDescriptor "sasl-mechanisms"
  let constructor ← sym8Constructor
  return .described descriptor (.list [.array constructor (mechanisms.map .symbol)])

/-- A SASL frame on channel 0 with the minimum header and no extended header or payload:
the envelope a security-layer performative uses. -/
def saslFrame (body : SpecAMQP.Spec.Codec.Value) : Frame :=
  { doff := SpecAMQP.Spec.Frame.minDoff
    frameType := FrameType.sasl
    channel := 0
    extended := #[]
    body := some body
    payload := #[] }

/-- A setup condition, reported with the observation that broke it rather than raised. -/
def ensureSetup (condition : Bool) (message : String) : Except String Unit :=
  if condition then .ok () else .error message

/-- A deterministic profile for the SASL initiation checks.

`selection` is the mechanism the profile names, and `requireOffered` decides whether it
names one only from what the partner announced. C3 and C4 select a mechanism the peer
offered; C7 names one it did not, so the refusal its check observes is the layer's
membership rule rather than the profile's own choice. -/
structure InitiationProfile where
  label : String
  selection : String
  requireOffered : Bool

/-- The mechanism C3 selects and the peer announces. -/
def plainMechanism : String := "PLAIN"

/-- The mechanism C4 selects and the peer announces. -/
def anonymousMechanism : String := "ANONYMOUS"

/-- The C3 and C4 profile: it names the offered mechanism and selects nothing otherwise. -/
def offeredProfile (label mechanism : String) : InitiationProfile :=
  { label, selection := mechanism, requireOffered := true }

/-- The C7 profile: it names PLAIN whether or not the peer announced it. -/
def unannouncedProfile : InitiationProfile :=
  { label := "unannounced", selection := plainMechanism, requireOffered := false }

instance : SpecAMQP.Client.BrokerProfile.BrokerProfile InitiationProfile where
  name profile := profile.label
  renderAddress _ address _ := Except.ok (String.intercalate "/" address.segments)
  selectAuthentication profile offered :=
    if profile.requireOffered &&
        !offered.contains (SpecAMQP.Client.BrokerProfile.Mechanism.mk profile.selection) then
      SpecAMQP.Client.BrokerProfile.Authentication.none
    else
      SpecAMQP.Client.BrokerProfile.Authentication.sasl
        (SpecAMQP.Client.BrokerProfile.Mechanism.mk profile.selection)
  annotate _ annotations := annotations
  mapOutcome _ outcome := outcome
  capabilities _ := SpecAMQP.Client.BrokerProfile.Capabilities.empty

/-- The client and peer as a SASL initiation check's setup leaves them. -/
structure SaslSetup where
  client : SpecAMQP.Client.Sasl.Engine
  peer : Endpoint

/-- Perform the SASL header exchange and deliver one mechanisms offer to the client, all
through the public engines and the specification's own step.

The client writes its header, the peer receives exactly those octets, the peer writes its
own declared SASL header (which the client receives through the public engine), and the
peer announces `offered` through a frame the frame writer produced. Setup requires the
client to reach the mechanisms-known phase with exactly `offered` recorded, the peer to be
the announcing server, and the profile to name `selected`; any failure here is setup, not
the initiation check. -/
def saslInitiationSetup (profile : InitiationProfile) (offered : List String)
    (selected : String) : Except String SaslSetup := do
  let client := SpecAMQP.Client.Sasl.Engine.initial
  let peer := Endpoint.initialFor .sasl
  let (client, headerEffects) ←
    match SpecAMQP.Client.Sasl.step profile client (.request .sendHeader) with
    | .error refusal =>
      .error s!"the client's SASL sendHeader was refused with {refusal.condition}: \
        {refusal.detail}"
    | .ok outcome => .ok outcome
  let clientHeader ←
    match octetsEffect headerEffects with
    | some header => .ok header
    | none =>
      .error s!"the client's SASL sendHeader produced {headerEffects.length} effect(s), \
        and the header is one octets effect"
  let _ ← ensureSetup (client.endpoint.state == .hdrSent)
    s!"the client is in {client.endpoint.state.name} after its SASL protocol header, not \
      HDR_SENT"
  let peer ←
    match SpecAMQP.Spec.Connection.step peer false (.arriving clientHeader) with
    | .error refusal =>
      .error s!"the peer refused the client's SASL protocol header with \
        {refusal.condition}: {refusal.detail}"
    | .ok accepted =>
      if accepted.endpoint.state != .hdrRcvd then
        .error s!"the peer is in {accepted.endpoint.state.name} after the client's SASL \
          protocol header, not HDR_RCVD"
      else .ok accepted.endpoint
  let version ←
    match SpecAMQP.Spec.Connection.Layer.version .sasl with
    | some version => .ok version
    | none => .error "the declared surface states no SASL protocol version"
  let peerHeader : SpecAMQP.Spec.Connection.ProtocolHeader :=
    ⟨SpecAMQP.Spec.Connection.ProtocolId.sasl, version⟩
  let (peer, peerHeaderEffects) ←
    match SpecAMQP.Spec.Connection.step peer true (.header peerHeader) with
    | .error refusal =>
      .error s!"the peer's SASL protocol header was refused with {refusal.condition}: \
        {refusal.detail}"
    | .ok sent =>
      if sent.endpoint.state != .hdrExch || sent.endpoint.phase != .awaitingMechanisms then
        .error s!"the peer is in {sent.endpoint.state.name}/{sent.endpoint.phase.name} \
          after sending its SASL protocol header, not HDR_EXCH/awaitingMechanisms"
      else .ok (sent.endpoint, sent.wrote)
  let peerHeaderOctets ←
    match peerHeaderEffects with
    | [data] => .ok data
    | _ =>
      .error s!"the peer's SASL protocol header wrote {peerHeaderEffects.length} \
        buffer(s), and a header is one octets buffer"
  let client ←
    match SpecAMQP.Client.Sasl.step profile client (.octets peerHeaderOctets) with
    | .error refusal =>
      .error s!"the client refused the peer's SASL protocol header with \
        {refusal.condition}: {refusal.detail}"
    | .ok (client, _) =>
      if client.endpoint.state != .hdrExch || client.endpoint.phase != .awaitingMechanisms then
        .error s!"the client is in {client.endpoint.state.name}/{client.endpoint.phase.name} \
          after the peer's SASL protocol header, not HDR_EXCH/awaitingMechanisms"
      else .ok client
  let offerBody ← mechanismsBody offered
  let offerOctets ←
    match SpecAMQP.Spec.Frame.writeFrame (saslFrame offerBody) with
    | .error refusal =>
      .error s!"the frame writer refused the mechanisms offer with \
        {refusal.reasonClass}: {refusal.message}"
    | .ok octets => .ok octets
  let peer ←
    match SpecAMQP.Spec.Connection.step peer true
        (.frame 0 offerOctets (some offerBody)) with
    | .error refusal =>
      .error s!"the peer's mechanisms offer was refused with {refusal.condition}: \
        {refusal.detail}"
    | .ok sent =>
      if sent.endpoint.phase != .mechanismsKnown then
        .error s!"the peer is {sent.endpoint.phase.name} after announcing mechanisms, \
          not mechanismsKnown"
      else if sent.endpoint.role != some .server then
        .error "the peer that announced mechanisms is not the SASL server"
      else if sent.endpoint.mechanisms != offered then
        .error s!"the peer recorded the mechanisms {sent.endpoint.mechanisms}, not the \
          offered {offered}"
      else .ok sent.endpoint
  let client ←
    match SpecAMQP.Client.Sasl.step profile client (.octets offerOctets) with
    | .error refusal =>
      .error s!"the client refused the mechanisms offer with {refusal.condition}: \
        {refusal.detail}"
    | .ok (client, _) =>
      if client.endpoint.phase != .mechanismsKnown then
        .error s!"the client is {client.endpoint.phase.name} after the offer, not \
          mechanismsKnown"
      else if client.endpoint.mechanisms != offered then
        .error s!"the client recorded the mechanisms {client.endpoint.mechanisms}, not \
          the offered {offered}"
      else .ok client
  match SpecAMQP.Client.BrokerProfile.BrokerProfile.selectAuthentication profile
      (client.endpoint.mechanisms.map
        (fun name => SpecAMQP.Client.BrokerProfile.Mechanism.mk name)) with
  | .sasl mechanism =>
    if mechanism.name != selected then
      .error s!"the profile selected {mechanism.name}, not {selected}"
    else .ok { client, peer }
  | .cbs => .error "the initiation profile selected claims-based security"
  | .none => .error "the initiation profile selected no mechanism for the offer"

/-- The initiation check: the public call emits exactly one SASL frame, it names the
selected mechanism, the client is waiting for the outcome, and the peer accepts exactly
the emitted octets and reaches the same phase.

The expected body is built from the declared `sasl-init` descriptor and the selected
mechanism, and the body the frame reader returns is compared with it; the peer is handed
the same emitted buffer, not a re-encoding. -/
def initiationFinding (label : String) (mechanism : String)
    (descriptor : SpecAMQP.Spec.Codec.Value) (setup : SaslSetup)
    (result : Except Refusal
      (SpecAMQP.Client.Sasl.Engine × List (Effect Empty))) : Finding :=
  match result with
  | .error refusal =>
    { label, passed := false,
      detail := s!"the initiation was refused with {refusal.condition}: {refusal.detail}" }
  | .ok (client, effects) =>
    match octetsEffect effects with
    | none =>
      { label, passed := false,
        detail := s!"the initiation produced {effects.length} effect(s), and the peer \
          needs exactly one octets effect to read the SASL initiation" }
    | some emitted =>
      if client.endpoint.phase != .awaitingOutcome then
        { label, passed := false,
          detail := s!"the client is {client.endpoint.phase.name} after initiating, not \
            awaitingOutcome" }
      else
        match SpecAMQP.Spec.Frame.readFrame emitted with
        | .error refusal =>
          { label, passed := false,
            detail := s!"the emitted {emitted.size}-octet buffer does not read as a \
              frame: {refusal.message}" }
        | .ok (frame, _) =>
          if frame.frameType != .sasl then
            { label, passed := false,
              detail := "the emitted initiation is not a SASL frame" }
          else if frame.channel != 0 then
            { label, passed := false,
              detail := s!"the emitted initiation is on channel {frame.channel}, not \
                channel 0" }
          else match frame.body with
          | none =>
            { label, passed := false,
              detail := "the emitted initiation carries no performative" }
          | some body =>
            if body != .described descriptor (.list [.symbol mechanism]) then
              { label, passed := false,
                detail := s!"the emitted initiation body is {repr body}, not the declared \
                  sasl-init descriptor naming {mechanism}" }
            else
              match SpecAMQP.Spec.Connection.step setup.peer false (.arriving emitted) with
              | .error refusal =>
                { label, passed := false,
                  detail := s!"the local peer refused the SASL initiation with \
                    {refusal.condition}: {refusal.detail}" }
              | .ok accepted =>
                if accepted.endpoint.phase != .awaitingOutcome then
                  { label, passed := false,
                    detail := s!"the peer is {accepted.endpoint.phase.name} after the SASL \
                      initiation, not awaitingOutcome" }
                else { label, passed := true, detail := "" }

/-- The unannounced-mechanism check: the selection is absent from the peer's exact offer,
so the layer must refuse it as unsupported and write nothing.

`Except.error` carries no effect list, so `Refusal.wrote` is the channel through which a
refused request could still return output octets, and it must be empty. -/
def unsupportedInitiationFinding (label : String)
    (result : Except Refusal
      (SpecAMQP.Client.Sasl.Engine × List (Effect Empty))) : Finding :=
  match result with
  | .ok (_, effects) =>
    { label, passed := false,
      detail := s!"the initiation of a mechanism the peer did not announce succeeded \
        with {effects.length} effect(s), and the layer refuses a mechanism it was not \
        offered" }
  | .error refusal =>
    if refusal.reasonClass != "unsupported" then
      { label, passed := false,
        detail := s!"the initiation refusal's reason class is {refusal.reasonClass}, not \
          unsupported" }
    else if refusal.condition != SpecAMQP.Spec.Connection.framingError then
      { label, passed := false,
        detail := s!"the initiation refusal's condition is {refusal.condition}, not the \
          layer's wire-level framing-error condition" }
    else if !refusal.wrote.isEmpty then
      { label, passed := false,
        detail := s!"the initiation refusal carries {refusal.wrote.length} written octet \
          buffer(s), and a refusal the layer raises writes no octets" }
    else { label, passed := true, detail := "" }

/-- The name of the PLAIN initiation check. -/
def c3Then : String :=
  "C3 Then: the local peer accepts the client's SASL initiation naming PLAIN"

/-- The PLAIN initiation check. -/
def c3Findings : Except String (List Finding) := do
  let profile := offeredProfile "plain" plainMechanism
  let setup ← saslInitiationSetup profile [plainMechanism] plainMechanism
  let descriptor ← declaredDescriptor "sasl-init"
  return [initiationFinding c3Then plainMechanism descriptor setup
    (SpecAMQP.Client.Sasl.step profile setup.client (.request .initiate))]

/-- The name of the ANONYMOUS initiation check. -/
def c4Then : String :=
  "C4 Then: the local peer accepts the client's SASL initiation naming ANONYMOUS"

/-- The ANONYMOUS initiation check. -/
def c4Findings : Except String (List Finding) := do
  let profile := offeredProfile "anonymous" anonymousMechanism
  let setup ← saslInitiationSetup profile [anonymousMechanism] anonymousMechanism
  let descriptor ← declaredDescriptor "sasl-init"
  return [initiationFinding c4Then anonymousMechanism descriptor setup
    (SpecAMQP.Client.Sasl.step profile setup.client (.request .initiate))]

/-- The name of the unannounced-mechanism check. -/
def c7Then : String :=
  "C7 Then: a selected SASL mechanism the peer did not announce is refused as unsupported"

/-- The unannounced-mechanism check. -/
def c7Findings : Except String (List Finding) := do
  let setup ← saslInitiationSetup unannouncedProfile [anonymousMechanism] plainMechanism
  return [unsupportedInitiationFinding c7Then
    (SpecAMQP.Client.Sasl.step unannouncedProfile setup.client (.request .initiate))]

/-- The name of the SASL exact-output check. -/
def c8sThen : String :=
  "C8s Then: the emitted SASL initiation is exactly the frame writer's output for the selected mechanism"

/-- The SASL exact-output check: the public initiation's one octets effect equals the
writer's output for a frame the check builds from the declared `sasl-init` descriptor and
the selected mechanism. -/
def c8sFindings : Except String (List Finding) := do
  let profile := offeredProfile "plain" plainMechanism
  let setup ← saslInitiationSetup profile [plainMechanism] plainMechanism
  let descriptor ← declaredDescriptor "sasl-init"
  let expected := saslFrame (.described descriptor (.list [.symbol plainMechanism]))
  return [exactFrameFinding c8sThen (.ok expected)
    (SpecAMQP.Client.Sasl.step profile setup.client (.request .initiate))]

/-- The container id the configured-hostname check requests. -/
def c9ContainerId : String := "client-c9"

/-- The configured hostname the C9 check emits at the open's generated `hostname` field. -/
def c9Hostname : String := "broker.c9.example"

/-- The name of the configured-hostname check. -/
def c9Then : String :=
  "C9 Then: a configured open hostname is emitted at open field 2 and the default open bytes are unchanged"

/-- The open frame the C9 check expects when the hostname is configured: the declared
`open` performative naming the container id and hostname the request carries, in the
connection-level frame envelope. -/
def expectedConfiguredOpenFrame : Except String Frame := do
  let descriptor ← declaredDescriptor "open"
  return performativeFrame (.described descriptor
    (.list [.string c9ContainerId, .string c9Hostname]))

/-- The open frame the C9 default check expects: the declared `open` performative naming
only the container id, as the existing default open carries. -/
def expectedDefaultOpenFrame : Except String Frame := do
  let descriptor ← declaredDescriptor "open"
  return performativeFrame (.described descriptor (.list [.string c9ContainerId]))

/-- Set up the configured-hostname check with the client's header received by the peer and
the peer's own header sent, leaving the client in `HDR_SENT` and the peer in `HDR_EXCH`,
so the peer's receipt of the client's `open` moves it to `OPEN_RCVD`.

A refusal, a malformed peer header, or either endpoint landing anywhere else leaves the
exchange outside the state the check starts from and is reported as setup. -/
def c9Setup : Except String Setup := do
  let setup ← preamble
  let peerHeader ← peerProtocolHeader
  match SpecAMQP.Spec.Connection.step setup.peer true (.header peerHeader) with
  | .error refusal =>
      .error s!"the peer's protocol header was refused with {refusal.condition}: \
        {refusal.detail}"
  | .ok sent =>
      if sent.endpoint.state != .hdrExch then
        .error s!"the peer is in {sent.endpoint.state.name} after sending its protocol \
          header, not HDR_EXCH"
      else .ok { client := setup.client, peer := sent.endpoint }

/-- The configured-hostname check: the public `open` with a hostname emits exactly the
writer's bytes for the declared two-field open, the reader parses the container id and
hostname at their generated fields on channel 0, and the local peer accepts the emitted
octets and reaches `OPEN_RCVD`. -/
def c9ConfiguredFinding (setup : Setup)
    (result : Except Refusal
      (SpecAMQP.Client.Connection.Engine × List (Effect Empty))) : Finding :=
  let label := c9Then
  match result with
  | .error refusal =>
    { label, passed := false,
      detail := s!"the configured open request was refused with {refusal.condition}: \
        {refusal.detail}" }
  | .ok (client, effects) =>
    match octetsEffect effects with
    | none =>
      { label, passed := false,
        detail := s!"the configured open request produced {effects.length} effect(s), \
          and the emitted frame is one octets effect" }
    | some emitted =>
      if client.endpoint.state != .openPipe then
        { label, passed := false,
          detail := s!"the client is in {client.endpoint.state.name} after writing open, \
            not OPEN_PIPE" }
      else
        match expectedConfiguredOpenFrame with
        | .error message => { label, passed := false, detail := message }
        | .ok frame =>
          match SpecAMQP.Spec.Frame.writeFrame frame with
          | .error refusal =>
            { label, passed := false,
              detail := s!"the frame writer refused the expected configured open frame \
                with {refusal.reasonClass}: {refusal.message}" }
          | .ok expectedBytes =>
            if emitted != expectedBytes then
              { label, passed := false,
                detail := s!"the emitted {emitted.size}-octet buffer is not the writer's \
                  {expectedBytes.size}-octet output for the declared open naming \
                  container {c9ContainerId} and hostname {c9Hostname}: emitted \
                  {SpecAMQP.Harness.toHex emitted}, expected \
                  {SpecAMQP.Harness.toHex expectedBytes}" }
            else
              match SpecAMQP.Spec.Frame.readFrame emitted with
              | .error refusal =>
                { label, passed := false,
                  detail := s!"the emitted {emitted.size}-octet buffer does not read as a \
                    frame: {refusal.message}" }
              | .ok (parsed, consumed) =>
                if consumed != emitted.size then
                  { label, passed := false,
                    detail := s!"the frame reader consumed {consumed} of the \
                      {emitted.size} emitted octets, leaving {emitted.size - consumed} \
                      unconsumed; one complete frame was expected" }
                else if parsed.frameType != .amqp then
                  { label, passed := false,
                    detail := "the emitted configured open is not an AMQP frame" }
                else if parsed.channel != 0 then
                  { label, passed := false,
                    detail := s!"the emitted configured open is on channel \
                      {parsed.channel}, not channel 0" }
                else match parsed.body with
                | none =>
                  { label, passed := false,
                    detail := "the emitted configured open carries no performative" }
                | some body =>
                  match SpecAMQP.Spec.Connection.fieldValue "open" "container-id" body,
                      SpecAMQP.Spec.Connection.fieldValue "open" "hostname" body with
                  | some (.string declaredId), some (.string declaredHost) =>
                    if declaredId != c9ContainerId then
                      { label, passed := false,
                        detail := s!"the open declares container id {declaredId}, not \
                          {c9ContainerId}" }
                    else if declaredHost != c9Hostname then
                      { label, passed := false,
                        detail := s!"the open declares hostname {declaredHost}, not \
                          {c9Hostname}" }
                    else
                      match SpecAMQP.Spec.Connection.step setup.peer false
                          (.arriving emitted) with
                      | .error refusal =>
                        { label, passed := false,
                          detail := s!"the local peer refused the configured open frame \
                            with {refusal.condition}: {refusal.detail}" }
                      | .ok accepted =>
                        if accepted.endpoint.state != .openRcvd then
                          { label, passed := false,
                            detail := s!"the peer is in \
                              {accepted.endpoint.state.name} after the configured open \
                              frame, not OPEN_RCVD" }
                        else { label, passed := true, detail := "" }
                  | _, _ =>
                    { label, passed := false,
                      detail := "the emitted open does not carry string container-id and \
                        string hostname values at generated fields 1 and 2" }

/-- The default-open equivalence check: the one-argument constructor call and the
explicit `none` call emit byte-identical octets, and both equal the writer's output for
the declared open naming only the container id. -/
def c9DefaultEquivalence : Except String Unit := do
  let setupA ← preamble
  let emittedA ←
    match SpecAMQP.Client.Connection.step setupA.client
        (.request (.open c9ContainerId)) with
    | .error refusal =>
        .error s!"the default open request was refused with {refusal.condition}: \
          {refusal.detail}"
    | .ok (_, effects) =>
        match octetsEffect effects with
        | some data => .ok data
        | none =>
            .error s!"the default open request produced {effects.length} effect(s), \
              and the emitted frame is one octets effect"
  let setupB ← preamble
  let emittedB ←
    match SpecAMQP.Client.Connection.step setupB.client
        (.request (.open c9ContainerId none)) with
    | .error refusal =>
        .error s!"the explicit-none open request was refused with {refusal.condition}: \
          {refusal.detail}"
    | .ok (_, effects) =>
        match octetsEffect effects with
        | some data => .ok data
        | none =>
            .error s!"the explicit-none open request produced {effects.length} \
              effect(s), and the emitted frame is one octets effect"
  let frame ← expectedDefaultOpenFrame
  let expectedBytes ←
    match SpecAMQP.Spec.Frame.writeFrame frame with
    | .ok octets => .ok octets
    | .error refusal =>
        .error s!"the frame writer refused the expected default open frame with \
          {refusal.reasonClass}: {refusal.message}"
  if emittedA != emittedB then
    .error "the default open and the explicit-none open emit different octets"
  else if emittedA != expectedBytes || emittedB != expectedBytes then
    .error s!"the default open is not the writer's output for the declared one-field \
      open: emitted {SpecAMQP.Harness.toHex emittedA}, expected \
      {SpecAMQP.Harness.toHex expectedBytes}"
  else .ok ()

/-- The C9 check: configured hostname emission at field 2 and unchanged default bytes. -/
def c9Findings : Except String (List Finding) := do
  let setup ← c9Setup
  let configured := c9ConfiguredFinding setup
    (SpecAMQP.Client.Connection.step setup.client
      (.request (.open c9ContainerId (some c9Hostname))))
  if !configured.passed then return [configured]
  match c9DefaultEquivalence with
  | .ok () => return [configured]
  | .error message =>
      return [{ label := c9Then, passed := false, detail := message }]

/-- Every check pinned in this module, by selector. -/
def pinned : List (String × Except String (List Finding)) :=
  [("C1", c1Findings), ("C2", c2Findings), ("C3", c3Findings), ("C4", c4Findings),
    ("C5", c5Findings), ("C6", c6Findings), ("C7", c7Findings), ("C8o", c8oFindings),
    ("C8c", c8cFindings), ("C8s", c8sFindings), ("C9", c9Findings)]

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
