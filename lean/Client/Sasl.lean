import Client.BrokerProfile
import Client.State
import Spec.Connection

/-!
# The client's SASL layer: the protocol header and received octets

`Client.State` fixes the client's vocabulary, and `Client.Connection` is the connection
layer's engine. This module is the security layer's engine: it writes this peer's SASL
protocol header, and it passes the octets a channel delivers back to the specification's
connection layer.

Two boundaries keep this module from deciding what the specification decides:

* **Legality is the dialogue's.** The header is submitted to `Spec.Connection.step` as a
  send on the engine's own endpoint, so the dialogue's layer, phase and direction decide
  whether the moment permits it. A moment the table forbids is a refusal the caller
  sees, not an emission.
* **The declared surface supplies the constants.** The header's protocol id and version
  are `Layer.version`'s answer for the SASL layer, so a caller cannot offer a version
  the exchange is not in and cannot send an AMQP header from the security layer. A
  table that states no SASL version is refused rather than answered with a transcribed
  one.

## What the engine sends

`Request.sendHeader` writes this peer's SASL protocol header. It is the alphabet's only
request, and it carries no mechanism: mechanism selection and the `sasl-init` that would
name a selection are not part of this engine's surface.

## What the engine does with received octets

A buffer the channel delivers is passed to the same layer in the receive direction, so
the engine's endpoint after the partner's header, after its mechanisms, and after a
challenge or an outcome is the specification's endpoint after that frame. Receiving
writes nothing of its own; a refusal is reported rather than turned into octets.

The engine does not choose a mechanism, write a `sasl-init`, answer a challenge, send a
response or an outcome, read a credential, or open a socket, a clock or a random source.
Those are the SASL dialogue's remaining steps and the credential and transport layers'
behaviour.
-/

namespace SpecAMQP.Client.Sasl

open SpecAMQP.Client.State (ClientState Effect Event)
open SpecAMQP.Harness (Octets)
open SpecAMQP.Spec.Connection (Endpoint Layer ProtocolHeader ProtocolId Refusal)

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

The alphabet names a protocol operation, not a frame constructor. It carries no
mechanism: mechanism selection is not part of this engine's surface, so a request that
named one would advertise a selection this module does not make. -/
inductive Request where
  /-- Write this peer's SASL protocol header. The version and protocol id are the
  declared surface's, not the caller's. -/
  | sendHeader
deriving Repr, BEq, DecidableEq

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

/-- Apply one event to the engine.

A request is encoded and validated as a send, and the effects are the octets the layer
wrote, which for `sendHeader` is the SASL protocol header. The header branch reads no
field of the profile, which is the security layer's interface rather than an input to
the header. Octets that arrive are validated as a receive and leave the endpoint where
the layer put it; `channelClosed` and `tick` carry no frame, and the connection table has
no transition for either, so they leave the endpoint and the effects alone rather than
being turned into a frame the protocol never defined. -/
def step {Profile : Type} [SpecAMQP.Client.BrokerProfile.BrokerProfile Profile]
    (profile : Profile) (engine : Engine)
    (event : Event Request) : Except Refusal (Engine × List (Effect Empty)) :=
  match event with
  | .request .sendHeader =>
    match sendProtocolHeader engine with
    | .error reason => .error reason
    | .ok (engine, octets) =>
      .ok (engine, octets.map (fun data => Effect.octets data))
  | .octets data =>
    match SpecAMQP.Spec.Connection.step engine.endpoint false (.arriving data) with
    | .error reason => .error reason
    | .ok outcome =>
      .ok (⟨outcome.endpoint⟩, outcome.wrote.map (fun data => Effect.octets data))
  | .channelClosed => .ok (engine, [])
  | .tick _ => .ok (engine, [])

end SpecAMQP.Client.Sasl
