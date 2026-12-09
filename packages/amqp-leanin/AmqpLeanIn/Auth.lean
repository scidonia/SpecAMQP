import AmqpLeanIn.Channel
import Client.BrokerProfile
import Client.Sasl
import Client.State
import LeanIn.Task.Basic
import LeanIn.Task.Error
import Spec.Connection
import Spec.Frame

/-!
# Environment-provided SASL PLAIN credentials

This module owns the security layer's client exchange for the LeanIn adapter: it reads
the credential pair the process environment supplies, selects PLAIN, and drives
`Client.Sasl` through the protocol header, the server's mechanisms, the initiation that
carries the RFC 4616 message, and the outcome. It runs directly on the connected
channel, after `AmqpLeanIn.Channel.connect` has verified the peer's certificate and the
requested identity and before the AMQP layer's header exchange begins.

## What the environment supplies

Two variables are read and nothing else: `AMQP_LEANIN_POLICY_NAME` is the shared access
policy's name, and `AMQP_LEANIN_POLICY_KEY` is its key, exactly as Service Bus issues it
— base64 text, which PLAIN carries as the password rather than decoding. Neither
variable being present selects the no-auth path the client already had. Both present and
non-empty select PLAIN. Any other combination — one present and the other absent, either
empty, or both empty — is the incomplete configuration this module refuses before it
writes a single octet. No local configuration file, additional variable, or
caller-supplied credential is a credential ingress here.

The configured policy name and key intentionally leave this module as the PLAIN
`sasl-init.initial-response` sent over the verified TLS channel. They are not
included in returned errors or public request renderings, and this module does not
log credentials. The selection's own type is private and derives no rendering, so a
diagnostic cannot print the key by accident.

## The exchange

The security layer precedes the connection. This module sends the SASL protocol header,
feeds the peer's answers to `Client.Sasl.step` and writes the effects that engine emits,
so the header exchange, the dialogue's phases, and the membership check on the announced
mechanisms are the engine's and the specification's decisions rather than checks
repeated here. The initiation is a `sasl-init` whose `initial-response` is

    authzid NUL authcid NUL passwd

per RFC 4616 §2, with the authorization identity empty, the configured policy name as
the authentication identity, and the configured key text as the password — all UTF-8.

PLAIN is a single-message mechanism: once that initial response is sent, the client's
PLAIN message is complete. A `sasl-challenge` that follows it is therefore a mechanism
violation, and it is reported as an authentication failure without ever resending the
credential tuple. The exchange ends at the peer's `sasl-outcome`; a successful one leaves
the endpoint at the AMQP layer's start, which is where the caller's connection handshake
begins.

Each SASL read and write uses the caller's existing `Options.timeout` and
`Options.stop`. A stalled operation is bounded only when a timeout is supplied;
`Options.timeout = none` imposes no deadline. A resolved stop ends it with the
channel's own cancelled outcome. On failure, the caller attempts a best-effort close
of the channel it opened and preserves the original failure; nothing retries or
reconnects.
-/

namespace AmqpLeanIn.Auth

open SpecAMQP.Harness (Octets)
open SpecAMQP.Client.State (Effect Event)

/-- The environment variable that names the shared access policy. -/
def policyNameVariable : String := "AMQP_LEANIN_POLICY_NAME"

/-- The environment variable that carries the shared access key, as base64 text. -/
def policyKeyVariable : String := "AMQP_LEANIN_POLICY_KEY"

/-- The mechanism the environment's credential pair selects: PLAIN, as the mechanism
name a `sasl-mechanisms` frame offers it. -/
private def plainMechanism : String := "PLAIN"

/-- What the environment selects: the client's existing no-auth path, or PLAIN with the
policy name and key it supplied.

The type is private and carries no rendering. A credential-bearing value that could be
printed is a leak waiting for the first diagnostic that prints the value it was handed. -/
private inductive Selection where
  | none
  | plain (name : String) (key : String)

/-- Why the security layer did not establish.

`config` is the environment's policy pair being incomplete or empty; it carries no
value, so the caller's fixed rendering is the whole diagnostic. `authentication` carries
the mechanism and the outcome the peer or the SASL layer reported — never a credential.
`transport` is the channel's own typed failure, which the caller passes through. -/
inductive Failure where
  /-- The policy pair is incomplete or empty. No environment value is carried. -/
  | config
  /-- The SASL dialogue did not establish, naming the mechanism and its outcome. -/
  | authentication (mechanism outcome : String)
  /-- The channel failed during the exchange. -/
  | transport (error : AmqpLeanIn.Error)

/-- The profile the engine selects PLAIN through.

The engine's initiation asks a broker profile which mechanism to use; this is the
selection policy for the environment-provided credential, not a broker's, so the
selection is fixed to PLAIN and answers `none` when the peer did not offer it. The
engine still performs the membership check against the announced mechanisms, and the
Service Bus profile's own selection is untouched: it is not consulted here.
-/
private structure PlainProfile where

private def plainProfile : PlainProfile := {}

private instance : SpecAMQP.Client.BrokerProfile.BrokerProfile PlainProfile where
  name _ := plainMechanism
  renderAddress _ _ _ :=
    .error ⟨"the PLAIN authentication profile renders no address"⟩
  selectAuthentication _ mechanisms :=
    if mechanisms.contains ⟨plainMechanism⟩ then
      .sasl ⟨plainMechanism⟩
    else .none
  annotate _ annotations := annotations
  mapOutcome _ outcome := outcome
  capabilities _ := SpecAMQP.Client.BrokerProfile.Capabilities.empty

/-- A `BaseIO` action as a step of this module's computation. -/
private def liftBase {α : Type} (act : BaseIO α) : LeanIn.Task.EAsync Failure α :=
  LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.ofIO (BaseIO.toIO act))

/-- A channel operation, with its typed failure carried into this module's. -/
private def channel {α : Type} (work : LeanIn.Task.EAsync AmqpLeanIn.Error α) :
    LeanIn.Task.EAsync Failure α :=
  ⟨fun k ctx => work.step (fun result ctx' => k (result.mapError Failure.transport) ctx') ctx⟩

/-- The route the environment selects.

Neither variable present is the no-auth path. Both present and non-empty is PLAIN. Every
other combination is the incomplete configuration: a key without its name, a name
without its key, or either value empty is not a credential this client can use, and it
is refused rather than sent as an empty password.
-/
private def selected : LeanIn.Task.EAsync Failure Selection := do
  let name? ← liftBase (IO.getEnv policyNameVariable)
  let key? ← liftBase (IO.getEnv policyKeyVariable)
  match name?, key? with
  | none, none => pure .none
  | some name, some key =>
      if name.isEmpty || key.isEmpty then
        throw .config
      else
        pure (.plain name key)
  | _, _ => throw .config

/-- The RFC 4616 §2 PLAIN message: an empty authorization identity, NUL, the
authentication identity, NUL, and the password. All three texts are UTF-8, and the
password is the policy key exactly as the environment supplied it. -/
private def plainInitialResponse (name key : String) : Octets :=
  #[0] ++ name.toUTF8.data ++ #[0] ++ key.toUTF8.data

/-- Write the octets an engine step emitted, in order.

A notification is the engine's report to its own application and puts nothing on the
wire. The SASL engine in this path never asks for the channel to close; if it did, the
exchange has no step that could honour it, so the request is reported as an
authentication failure rather than silently dropped.
-/
private def writeEffects (socket : AmqpLeanIn.Channel.Channel)
    (options : AmqpLeanIn.Channel.OperationOptions) :
    List (Effect Empty) → LeanIn.Task.EAsync Failure Unit
  | [] => pure ()
  | effect :: rest =>
      match effect with
      | .octets data => do
          let _ ← channel (AmqpLeanIn.Channel.write socket (ByteArray.mk data) options)
          writeEffects socket options rest
      | .notification _ => writeEffects socket options rest
      | .closeChannel =>
          throw (.authentication plainMechanism
            "the sasl engine asked for the channel to close, which this exchange has no step for")

/-- Apply one SASL request through the public engine and write what it emitted. A
refusal is the dialogue's own refusal, reported with the mechanism and the reason class
the layer named. -/
private def stepRequest (socket : AmqpLeanIn.Channel.Channel)
    (options : AmqpLeanIn.Channel.OperationOptions)
    (engine : SpecAMQP.Client.Sasl.Engine)
    (request : SpecAMQP.Client.Sasl.Request) :
    LeanIn.Task.EAsync Failure SpecAMQP.Client.Sasl.Engine := do
  match SpecAMQP.Client.Sasl.step plainProfile engine (.request request) with
  | .error reason => throw (.authentication plainMechanism reason.reasonClass)
  | .ok (engine, effects) => do
      writeEffects socket options effects
      pure engine

/-- Apply one buffer the peer delivered through the public engine and write whatever it
answered. -/
private def stepOctets (socket : AmqpLeanIn.Channel.Channel)
    (options : AmqpLeanIn.Channel.OperationOptions)
    (engine : SpecAMQP.Client.Sasl.Engine) (octets : Octets) :
    LeanIn.Task.EAsync Failure SpecAMQP.Client.Sasl.Engine := do
  match SpecAMQP.Client.Sasl.step plainProfile engine (.octets octets) with
  | .error reason => throw (.authentication plainMechanism reason.reasonClass)
  | .ok (engine, effects) => do
      writeEffects socket options effects
      pure engine

/-- Read exactly `count` octets from the socket. -/
private def readOctets (socket : AmqpLeanIn.Channel.Channel)
    (options : AmqpLeanIn.Channel.OperationOptions) (count : Nat) :
    LeanIn.Task.EAsync Failure Octets := do
  let bytes ← channel (AmqpLeanIn.Channel.readExact socket count options)
  pure bytes.data

/-- Read the peer's eight-octet protocol header.

The header and a frame are the same length only by coincidence, so this reads the fixed
header width the layout states; the engine's receive step then checks its magic,
protocol id, and version. -/
private def readProtocolHeader (socket : AmqpLeanIn.Channel.Channel)
    (options : AmqpLeanIn.Channel.OperationOptions) : LeanIn.Task.EAsync Failure Octets :=
  readOctets socket options SpecAMQP.Spec.Connection.headerOctets

/-- Read one complete SASL frame.

The frame's first eight octets are its header, whose leading four carry its size; the
rest is read from that size. A size below the header width, or above the security
layer's MIN-MAX-FRAME-SIZE, is refused as an authentication failure before any buffer of
that size is allocated: the layer's own limit applies to every SASL frame, and a peer
that declares one it cannot be allowed to send is not given the read. -/
private def readFrame (socket : AmqpLeanIn.Channel.Channel)
    (options : AmqpLeanIn.Channel.OperationOptions) : LeanIn.Task.EAsync Failure Octets := do
  let head ← readOctets socket options 8
  let size := SpecAMQP.Spec.Connection.beAt head 0 4
  if size < 8 then
    throw (.authentication plainMechanism
      s!"the peer's sasl frame header declares {size} octets, below the eight-octet frame header")
  else if size > SpecAMQP.Spec.Connection.minMaxFrameSize then
    throw (.authentication plainMechanism
      s!"the peer's sasl frame declares {size} octets, above the security layer's \
        {SpecAMQP.Spec.Connection.minMaxFrameSize}-octet limit")
  else do
    let rest ← readOctets socket options (size - 8)
    pure (head ++ rest)

/-- Whether a buffer is a SASL `sasl-challenge` performative. A buffer that does not
read as a frame, or carries no body, is left to the engine, which reports the wire
failure in its own vocabulary. -/
private def isChallenge (octets : Octets) : Bool :=
  match SpecAMQP.Spec.Frame.readFrame octets with
  | .ok (frame, _) =>
      match frame.body with
      | some body => SpecAMQP.Spec.Connection.SaslFrame.ofBody body == .challenge
      | none => false
  | .error _ => false

/-- Run the security layer's client exchange for PLAIN.

The sequence is the security section's: this peer's header, the server's header and its
mechanisms, the initiation that carries the credential, and the outcome. Each answer is
read and submitted to the engine, so a frame the dialogue does not admit is refused by
the layer rather than by a check repeated here. The one check this module adds is PLAIN's
own: after the initial response, a challenge is a mechanism violation, and it is refused
without a second message. -/
private def exchange (socket : AmqpLeanIn.Channel.Channel)
    (options : AmqpLeanIn.Channel.OperationOptions) (name key : String) :
    LeanIn.Task.EAsync Failure Unit := do
  let engine : SpecAMQP.Client.Sasl.Engine := SpecAMQP.Client.Sasl.Engine.initial
  let engine ← stepRequest socket options engine (.sendHeader)
  let peerHeader ← readProtocolHeader socket options
  let engine ← stepOctets socket options engine peerHeader
  let mechanisms ← readFrame socket options
  let engine ← stepOctets socket options engine mechanisms
  let engine ← stepRequest socket options engine
    (.initiateWithResponse (plainInitialResponse name key))
  let outcome ← readFrame socket options
  if isChallenge outcome then
    throw (.authentication plainMechanism
      "the peer sent a sasl-challenge after the plain initial-response, and PLAIN carries \
        its message only in that response")
  else do
    let _ ← stepOctets socket options engine outcome
    pure ()

/-- Establish the security layer the environment selects on a connected channel.

Neither environment variable present leaves the channel untouched: the caller's
existing no-auth path continues with the AMQP header exchange. Both non-empty select
PLAIN, and the exchange is run before any AMQP octet. Every other combination fails
closed with `config` before a single credential octet is written. A failure names no
environment value. -/
def authenticate (socket : AmqpLeanIn.Channel.Channel)
    (options : AmqpLeanIn.Channel.OperationOptions := {}) :
    LeanIn.Task.EAsync Failure Unit := do
  match ← selected with
  | .none => pure ()
  | .plain name key => exchange socket options name key

end AmqpLeanIn.Auth
