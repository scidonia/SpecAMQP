import Client.BrokerProfile
import Client.State
import Spec.Connection
import Spec.Frame

/-!
# The client's SASL layer: mechanism selection and initiation

`Client.State` fixes the client's vocabulary, and `Client.Connection` is the connection
layer's engine. This module is the security layer's: it writes the SASL protocol header,
chooses a mechanism from those the partner announced through the broker profile's policy,
and writes the `sasl-init` that names it.

Three boundaries keep this module from deciding what the specification decides:

* **Selection is the profile's.** `BrokerProfile.selectAuthentication` is called with
  the mechanisms the partner's `sasl-mechanisms` frame announced, as the specification
  recorded them in the endpoint. This module has no preference order and no mechanism
  list of its own: it initiates with the mechanism the profile selected, and it compares
  no mechanism names itself — a mechanism is a symbol, and no clause makes mechanism
  names case-insensitive.
* **Legality is the dialogue's.** The initiation is submitted to
  `Spec.Connection.step` as a send, so the dialogue's phase, the client direction and the
  requirement that the mechanism be one the partner announced are the layer's refusals
  rather than checks repeated here. The profile's selection is a request to initiate, not
  a licence to put octets on the wire. Selection and encoding happen first, because the
  mechanism is chosen before a frame body exists to submit, so a profile that selects no
  SASL mechanism, or a table that cannot describe the initiation, reports that refusal
  without asking the dialogue what phase it is in — out of phase, a local refusal can
  therefore surface where a phase refusal would have been due.
* **Encoding is the frame writer's.** The body is a `sasl-init` whose descriptor is
  looked up in the generated type table by name, and the octets are
  `Spec.Frame.writeFrame`'s answer to a SASL frame on channel 0. Those same octets are
  the ones submitted to the layer and the ones returned as `Effect.octets`.

## What the initiation and the response carry

`sasl-init` declares one mandatory field, `mechanism`, and two optional ones,
`initial-response` and `hostname`. An initiation that names only the mechanism stops its
field list after it, which the trailing-null rule turns into the two unset fields; one
that carries a caller's response sets `initial-response` to exactly those octets. The
hostname stays unset in both: the layer that owns the credential supplies a response, and
the layer that owns the target supplies the channel.

A `sasl-response` carries one mandatory `response` field, and `Request.respond` sets it
to exactly the octets the caller supplied. The mechanism is not checked on that path:
whether a response is the right thing to send is the dialogue's decision, and PLAIN —
whose whole message is its initial response — refuses a challenge in its own layer rather
than letting the generic emitter answer for it.

Neither a response's octets nor a credential is rendered: `Request`'s rendering names the
operation and redacts the payload, because a value that can carry a password must not
reach a log through a derived `Repr`.

## What the engine does with received octets

A buffer the channel delivers is passed to the same layer in the receive direction, so
the engine's endpoint after the partner's header, after its mechanisms, and after a
challenge or an outcome is the specification's endpoint after that frame. Receiving
writes nothing of its own; a refusal is reported rather than turned into octets.

The engine writes the header, the initiation, and a response the caller asks for. It does
not answer a challenge by itself — a `respond` is the caller's request with the caller's
octets — and it never sends an outcome, reads a credential, or opens a socket, a clock or
a random source. Those are the SASL dialogue's remaining steps and the credential and
transport layers' behaviour, and nothing here pre-empts them.
-/

namespace SpecAMQP.Client.Sasl

open SpecAMQP.Client.BrokerProfile (Authentication Mechanism)
open SpecAMQP.Client.State (ClientState Effect Event)
open SpecAMQP.Harness (Octets)
open SpecAMQP.Spec.Codec (Value)
open SpecAMQP.Spec.Connection (Endpoint Layer ProtocolHeader ProtocolId Refusal)
open SpecAMQP.Spec.Frame (Frame FrameType)

/-- The SASL engine's state: the specification's connection endpoint.

The engine carries the endpoint itself rather than a copy of a few of its fields, so what
it believes about the dialogue is exactly what the layer wrote and the layer read. -/
structure Engine where
  endpoint : ClientState
deriving Repr

/-- A client at the start of the security layer.

The engine begins at the SASL layer's `START` rather than the AMQP layer's, because it is
the peer that offers SASL first: the security layer precedes the connection, and its
header exchange is what establishes the layer this engine writes in. -/
def Engine.initial : Engine := ⟨Endpoint.initialFor .sasl⟩

/-- What the application asks the SASL engine to do.

The alphabet names protocol operations, not frame constructors. The two initiations do
not carry a mechanism: which one to initiate is the profile's decision over what the
partner offered, and a request that named one would be a second selection policy beside
the profile's. A response carries its octets because the mechanism's dialogue is the
caller's, and the engine's job is to write them as a frame of the security layer rather
than to know what a mechanism's bytes mean. -/
inductive Request where
  /-- Write this peer's SASL protocol header. The version and protocol id are the
  declared surface's, not the caller's. -/
  | sendHeader
  /-- Select a mechanism through the profile and write the `sasl-init` naming it. Legal
  only where the dialogue's send direction and phase admit the initiation. -/
  | initiate
  /-- Select a mechanism through the profile and write the `sasl-init` naming it, with
  the frame's `initial-response` set to exactly this caller's octets. The credential
  layer builds those bytes; the engine writes and validates the frame. -/
  | initiateWithResponse (initialResponse : Octets)
  /-- Write a `sasl-response` whose `response` field is exactly these octets, for a
  mechanism whose dialogue admits one. The frame's legality is the dialogue's: a
  response in the wrong phase or direction is refused by the layer. -/
  | respond (response : Octets)
deriving BEq, DecidableEq

/-- A request's rendering names the operation and never an octet of its payload. A
response can carry credential material, and a rendering that reproduced it would leak it
through any diagnostic that printed a request. -/
instance : Repr Request where
  reprPrec request _ :=
    match request with
    | .sendHeader => "sendHeader"
    | .initiate => "initiate"
    | .initiateWithResponse _ => "initiateWithResponse <redacted>"
    | .respond _ => "respond <redacted>"

/-- The descriptor value the generated type table declares for a type name, or `none`
when the table does not declare the type. A described value names its type with the
artifact's domain/code pair as one `ulong`. -/
private def descriptorOf (typeName : String) : Option Value :=
  match (SpecAMQP.Generated.Oasis.types.find?
      (fun declaration => declaration.name == typeName)).bind
      (fun declaration => declaration.descriptor) with
  | some descriptor => some (.ulong (descriptor.domain * 2 ^ 32 + descriptor.code))
  | none => none

/-- The body of a `sasl-init` that names one mechanism and, when the request supplied
one, carries its initial response. The remaining fields — `initial-response` when the
request supplied none, and `hostname` — are left to their declared absence: a list that
stops short of a field leaves it unset, which is AMQP's trailing-null rule rather than an
omission. -/
private def saslInitBody (mechanism : String) (initialResponse : Option Octets := none) :
    Except Refusal Value :=
  match descriptorOf "sasl-init" with
  | some descriptor =>
    let fields : List Value :=
      match initialResponse with
      | none => [.symbol mechanism]
      | some response => [.symbol mechanism, .binary response]
    .ok (.described descriptor (.list fields))
  | none =>
    .error (SpecAMQP.Spec.Connection.refusal "unsupported"
      "the declared surface does not define the sasl-init performative")

/-- The body of a `sasl-response`, whose one mandatory field is the caller's octets. -/
private def saslResponseBody (response : Octets) : Except Refusal Value :=
  match descriptorOf "sasl-response" with
  | some descriptor => .ok (.described descriptor (.list [.binary response]))
  | none =>
    .error (SpecAMQP.Spec.Connection.refusal "unsupported"
      "the declared surface does not define the sasl-response performative")

/-- The mechanisms the partner announced, as the profile interface's own type: the
endpoint holds the symbols a `sasl-mechanisms` frame carried, and the profile selects over
`Mechanism` values. -/
private def offeredMechanisms (engine : Engine) : List Mechanism :=
  engine.endpoint.mechanisms.map (fun name => ⟨name⟩)

/-- The mechanism the profile selects from what the partner announced.

The offer is read from the endpoint, where the specification recorded the symbols a
`sasl-mechanisms` frame carried, so the selection sees exactly the mechanisms the
partner offered and no list this module kept alongside them. A profile that names
claims-based security selects an AMQP-layer exchange rather than a SASL mechanism, and a
profile that can use none of the offer has failed to authenticate: both are refusals at
this boundary, and neither is turned into an initiation. A selection the partner did not
offer reaches `Spec.Connection.step`, which refuses it as an unannounced mechanism. -/
private def selectedMechanism {Profile : Type}
    [SpecAMQP.Client.BrokerProfile.BrokerProfile Profile]
    (profile : Profile) (engine : Engine) : Except Refusal String :=
  match SpecAMQP.Client.BrokerProfile.BrokerProfile.selectAuthentication profile
      (offeredMechanisms engine) with
  | .sasl mechanism => .ok mechanism.name
  | .cbs =>
    .error (SpecAMQP.Spec.Connection.refusal "unsupported"
      "the profile selected claims-based security, which is an AMQP-layer exchange and \
        not a SASL mechanism")
  | .none =>
    .error (SpecAMQP.Spec.Connection.refusal "unsupported"
      s!"the profile can use none of the mechanisms the partner announced: \
        {engine.endpoint.mechanisms}")

/-- Write one frame and apply it to the endpoint as a send.

The writer produces the octets and the layer judges exactly those octets, so the size the
SASL layer checks against its limit is the frame's own size. A writer refusal is reported
in the layer's vocabulary, with the frame layer's reason class and detail carried
through. -/
private def sendFrame (engine : Engine) (frame : Frame) (body : Value) :
    Except Refusal (Engine × List Octets) := do
  let octets ←
    match SpecAMQP.Spec.Frame.writeFrame frame with
    | .ok octets => .ok octets
    | .error reason =>
      .error
        { condition := SpecAMQP.Spec.Connection.framingError
          reasonClass := reason.reasonClass
          detail := reason.message
          state := none
          wrote := [] }
  let outcome ←
    SpecAMQP.Spec.Connection.step engine.endpoint true
      (.frame frame.channel octets (some body))
  return (⟨outcome.endpoint⟩, outcome.wrote)

/-- The frame envelope a SASL performative uses: a SASL frame on channel 0, with the
minimum header and no extended header or payload. A SASL frame carries no meaning in its
channel octets; zero is what this layer writes and what its corpus reads. -/
private def saslFrame (body : Value) : Frame :=
  { doff := SpecAMQP.Spec.Frame.minDoff
    frameType := FrameType.sasl
    channel := 0
    extended := #[]
    body := some body
    payload := #[] }

/-- Write one SASL performative and report the octets as effects. -/
private def sendBody (engine : Engine) (body : Value) :
    Except Refusal (Engine × List (Effect Empty)) :=
  match sendFrame engine (saslFrame body) body with
  | .error reason => .error reason
  | .ok (engine, octets) => .ok (engine, octets.map (fun data => Effect.octets data))

/-- Write this peer's SASL protocol header at the layer the artifact states.

The header's protocol id and version are read from the declared surface, so a caller
cannot offer a version the exchange is not in and cannot send an AMQP header from the
security layer. A table that does not state the SASL version is refused rather than
answered with a transcribed one. -/
private def sendProtocolHeader (engine : Engine) : Except Refusal (Engine × List Octets) :=
  match Layer.version .sasl with
  | none =>
    .error (SpecAMQP.Spec.Connection.refusal "unsupported"
      "the declared surface states no SASL protocol version")
  | some version =>
    let header : ProtocolHeader := ⟨ProtocolId.sasl, version⟩
    match SpecAMQP.Spec.Connection.step engine.endpoint true (.header header) with
    | .error reason => .error reason
    | .ok outcome => .ok (⟨outcome.endpoint⟩, outcome.wrote)

/-- Select a mechanism through the profile and write the initiation that names it. -/
private def initiate {Profile : Type}
    [SpecAMQP.Client.BrokerProfile.BrokerProfile Profile] (profile : Profile)
    (engine : Engine) : Except Refusal (Engine × List (Effect Empty)) := do
  let mechanism ← selectedMechanism profile engine
  let body ← saslInitBody mechanism
  sendBody engine body

/-- Select a mechanism through the profile and write the initiation that names it,
carrying this caller's initial response. -/
private def initiateWithResponse {Profile : Type}
    [SpecAMQP.Client.BrokerProfile.BrokerProfile Profile] (profile : Profile)
    (initialResponse : Octets) (engine : Engine) :
    Except Refusal (Engine × List (Effect Empty)) := do
  let mechanism ← selectedMechanism profile engine
  let body ← saslInitBody mechanism (some initialResponse)
  sendBody engine body

/-- Write a `sasl-response` carrying these octets. Whether the dialogue admits one is
the layer's decision; what a mechanism's bytes mean is the caller's. -/
private def respond (engine : Engine) (response : Octets) :
    Except Refusal (Engine × List (Effect Empty)) := do
  let body ← saslResponseBody response
  sendBody engine body

/-- Apply one event to the engine.

A request is encoded and validated as a send, and the effects are the octets the layer
wrote — the SASL protocol header for `sendHeader`, the `sasl-init` for an initiation,
and the `sasl-response` for `respond`. Octets that arrive are validated as a receive and
leave the endpoint where the layer put it; `channelClosed` and `tick` carry no frame, and
the connection table has no transition for either, so they leave the endpoint and the
effects alone rather than being turned into a frame the protocol never defined. -/
def step {Profile : Type} [SpecAMQP.Client.BrokerProfile.BrokerProfile Profile]
    (profile : Profile) (engine : Engine)
    (event : Event Request) : Except Refusal (Engine × List (Effect Empty)) :=
  match event with
  | .request .sendHeader =>
    match sendProtocolHeader engine with
    | .error reason => .error reason
    | .ok (engine, octets) =>
      .ok (engine, octets.map (fun data => Effect.octets data))
  | .request .initiate => initiate profile engine
  | .request (.initiateWithResponse initialResponse) =>
    initiateWithResponse profile initialResponse engine
  | .request (.respond response) => respond engine response
  | .octets data =>
    match SpecAMQP.Spec.Connection.step engine.endpoint false (.arriving data) with
    | .error reason => .error reason
    | .ok outcome =>
      .ok (⟨outcome.endpoint⟩, outcome.wrote.map (fun data => Effect.octets data))
  | .channelClosed => .ok (engine, [])
  | .tick _ => .ok (engine, [])

end SpecAMQP.Client.Sasl
