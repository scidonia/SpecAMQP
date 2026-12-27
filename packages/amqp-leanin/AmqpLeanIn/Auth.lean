import LeanIn
import AmqpLeanIn.Client
import AmqpLeanIn.Channel
import Client.Sasl
import Client.BrokerProfile
import Client.Profile.RabbitMQ
import Spec.Codec
import Spec.Connection
import Spec.Frame

/-!
# PLAIN authentication for the LeanIn client

This module is the credential and SASL PLAIN layer of the LeanIn-backed client.
It reads a policy name and key from the process environment, builds the RFC 4616
PLAIN message from them, and runs the SASL dialogue inline on the connection's
owner lane after the carrier has verified TLS and before any AMQP octet is
written.

* `nameVariable` and `keyVariable` name the two environment variables.
* `Credentials` is opaque: it has a private constructor and fields and a `Repr`
  that withholds both values.
* `load` is the pure environment rule: both variables absent selects no
  authentication; both present and non-empty selects the credentials; every
  other combination is a typed `.config` failure.
* `plainResponse` builds the PLAIN message, empty authorization identity, NUL,
  the policy name as UTF-8, NUL, and the key text as UTF-8, undecoded.
* `plainHandlerWith` runs the inline SASL exchange with given credentials and a
  broker profile value, threading that value through every SASL engine step.
* `handlerWith` is the plug-in route over a broker profile value: it reads the
  environment on each invocation on the owner lane, applies `load`, selects no
  authentication for absent/absent, and runs `plainHandlerWith` for credentials.
* `plainHandler` and `handler` are the RabbitMQ defaults: they delegate to
  `plainHandlerWith` and `handlerWith` with the RabbitMQ profile value and have
  unchanged names, signatures, and behavior.
* `ConnectionStringError` is the typed refusal of a connection string: a
  malformed segment, a duplicate or unsupported field, a missing or invalid
  endpoint, or a missing or empty key name or key. Every constructor is
  payload-free and its `Repr` and `ToString` carry a fixed label only.
* `parseConnectionString` is the pure connection-string rule: it splits on `;`,
  reads the case-sensitive fields `Endpoint`, `SharedAccessKeyName`,
  `SharedAccessKey` and an optional ignored `EntityPath`, validates the endpoint
  against `sb://<namespace>.servicebus.windows.net`, and yields opaque
  `Credentials` or a `ConnectionStringError` holding no input text.
* For a publish-only Service Bus connection, the caller supplies
  `Options.senderOnly := true` with
  `plainHandlerWith SpecAMQP.Client.Profile.ServiceBus.serviceBus creds`, where
  `creds` comes from `parseConnectionString`.

The exchange uses the pure `SpecAMQP.Client.Sasl` engine, parameterised over a
`SpecAMQP.Client.BrokerProfile.BrokerProfile` profile type and value so mechanism
selection is the supplied profile's; the defaults use the RabbitMQ profile. It
uses `AmqpLeanIn.Channel` for reads and writes, and the frame layer for
framing and performative identification. A refused authentication is reported
as `.authentication "PLAIN"` with the declared outcome name; a challenge after
the PLAIN initial response is refused with `"challenge"` and sends no response;
malformed frames and protocol-layer refusals are `.protocol` failures; carrier
failures and a clean end of stream before completion are `.transport` failures.
No credential or initial-response byte is rendered, logged, or placed in an
error.
-/

namespace AmqpLeanIn.Auth

open SpecAMQP.Spec.Connection (Refusal framingError Layer SaslPhase)
open SpecAMQP.Spec.Frame (Frame headerOctets readFrame sizeOctets typeOfDescriptor)

-- `Pinned` has no public `Inhabited` instance; the recursive exchange loop below is
-- `partial` and only returns through its pinned error channel.
private instance : Inhabited (LeanIn.Runtime.Pinned α) :=
  ⟨LeanIn.Runtime.Pinned.fail default⟩

/-! ## Environment variable names and credentials -/

/-- The environment variable carrying the policy name. -/
def nameVariable : String := "AMQP_LEANIN_POLICY_NAME"

/-- The environment variable carrying the policy key. -/
def keyVariable : String := "AMQP_LEANIN_POLICY_KEY"

/-- A policy name and key. The constructor and both fields are private; the
representation withholds both values. -/
structure Credentials where
  private mk ::
  private name : String
  private key : String

instance : Repr Credentials where
  reprPrec _ _ := "AmqpLeanIn.Auth.Credentials <redacted>"

/-! ## Loading and PLAIN construction -/

/-- The pure environment rule. Both variables absent selects no authentication;
both present and non-empty selects the credentials; every other combination is a
configuration failure. A present-but-empty value is present, so one absent and
the other present is never a silent downgrade to no authentication. -/
def load (env : String → Option String) :
    Except AmqpLeanIn.Client.Error (Option Credentials) :=
  match env nameVariable, env keyVariable with
  | none, none => .ok none
  | some name, some key =>
    if !name.isEmpty && !key.isEmpty then
      .ok (some ⟨name, key⟩)
    else
      .error .config
  | _, _ => .error .config

/-- The RFC 4616 PLAIN message: empty authorization identity, NUL, the policy
name as UTF-8, NUL, and the key text as UTF-8, undecoded. -/
def plainResponse (creds : Credentials) : ByteArray :=
  let bytes : List UInt8 :=
    [0] ++ creds.name.toUTF8.data.toList ++ [0] ++ creds.key.toUTF8.data.toList
  ByteArray.mk bytes.toArray

/-! ## Connection-string parsing -/

/-- Why a connection string was refused. Every constructor is payload-free, so no
part of the input, including the key or the full connection string, can appear in
an error value or rendering. -/
inductive ConnectionStringError where
  /-- A non-empty segment without `=`. -/
  | malformedSegment
  /-- A recognized field appears more than once. -/
  | duplicateField
  /-- A field name other than the recognized ones. -/
  | unsupportedField
  /-- The `Endpoint` field is absent. -/
  | missingEndpoint
  /-- The `Endpoint` value is not a valid Service Bus endpoint. -/
  | invalidEndpoint
  /-- The `SharedAccessKeyName` field is absent. -/
  | missingSharedAccessKeyName
  /-- The `SharedAccessKeyName` value is empty. -/
  | emptySharedAccessKeyName
  /-- The `SharedAccessKey` field is absent. -/
  | missingSharedAccessKey
  /-- The `SharedAccessKey` value is empty. -/
  | emptySharedAccessKey
deriving Repr, BEq, DecidableEq

instance : ToString ConnectionStringError where
  toString
    | .malformedSegment => "malformedSegment"
    | .duplicateField => "duplicateField"
    | .unsupportedField => "unsupportedField"
    | .missingEndpoint => "missingEndpoint"
    | .invalidEndpoint => "invalidEndpoint"
    | .missingSharedAccessKeyName => "missingSharedAccessKeyName"
    | .emptySharedAccessKeyName => "emptySharedAccessKeyName"
    | .missingSharedAccessKey => "missingSharedAccessKey"
    | .emptySharedAccessKey => "emptySharedAccessKey"

private structure ConnectionStringState where
  endpoint : Option String := none
  keyName : Option String := none
  key : Option String := none
  entityPathSeen : Bool := false

/-- Split one segment at its first `=`; a value keeps any further `=` verbatim. -/
private def splitField (segment : String) : Option (String × String) :=
  match segment.splitOn "=" with
  | name :: parts =>
      if parts.isEmpty then none
      else some (name, "=".intercalate parts)
  | [] => none

private def applySegment (state : ConnectionStringState) (segment : String) :
    Except ConnectionStringError ConnectionStringState :=
  if segment.isEmpty then .ok state
  else
    match splitField segment with
    | none => .error .malformedSegment
    | some (field, value) =>
        match field with
        | "Endpoint" =>
            match state.endpoint with
            | some _ => .error .duplicateField
            | none => .ok { state with endpoint := some value }
        | "SharedAccessKeyName" =>
            match state.keyName with
            | some _ => .error .duplicateField
            | none => .ok { state with keyName := some value }
        | "SharedAccessKey" =>
            match state.key with
            | some _ => .error .duplicateField
            | none => .ok { state with key := some value }
        | "EntityPath" =>
            if state.entityPathSeen then .error .duplicateField
            else .ok { state with entityPathSeen := true }
        | _ => .error .unsupportedField

private def scanSegments (state : ConnectionStringState) :
    List String → Except ConnectionStringError ConnectionStringState
  | [] => .ok state
  | segment :: rest =>
      match applySegment state segment with
      | .error e => .error e
      | .ok next => scanSegments next rest

private def serviceBusSuffix : String := ".servicebus.windows.net"

private def isNamespaceChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '-'

/-- `sb://<namespace>.servicebus.windows.net`, with an optional single trailing
`/`; the namespace is non-empty and contains only ASCII letters, digits and `-`. -/
private def validEndpoint (endpoint : String) : Bool :=
  let core : String :=
    if endpoint.endsWith "/" then
      (endpoint.dropEnd 1).copy
    else
      endpoint
  if core.startsWith "sb://" then
    let rest : String := (core.drop 5).copy
    if rest.endsWith serviceBusSuffix then
      let ns : String := (rest.dropEnd serviceBusSuffix.length).copy
      !ns.isEmpty && ns.toList.all isNamespaceChar
    else
      false
  else
    false

private def validateState (state : ConnectionStringState) :
    Except ConnectionStringError Credentials :=
  match state.endpoint with
  | none => .error .missingEndpoint
  | some endpoint =>
      if !validEndpoint endpoint then .error .invalidEndpoint
      else
        match state.keyName with
        | none => .error .missingSharedAccessKeyName
        | some name =>
            if name.isEmpty then .error .emptySharedAccessKeyName
            else
              match state.key with
              | none => .error .missingSharedAccessKey
              | some key =>
                  if key.isEmpty then .error .emptySharedAccessKey
                  else .ok ⟨name, key⟩

/-- Parse a Service Bus connection string into opaque credentials. Empty segments
are ignored. Each non-empty segment is split at its first `=`, keeping further
`=` in the value verbatim. Recognized field names are exact and case-sensitive:
`Endpoint`, `SharedAccessKeyName`, `SharedAccessKey`, and an optional `EntityPath`
that is accepted and ignored. An unknown field, a duplicate of any recognized
field, or a segment without `=` is refused. After scanning, the endpoint must
match `sb://<namespace>.servicebus.windows.net` with an optional single trailing
`/`, and the key name and key must both be present and non-empty. The error
carries no input text. -/
def parseConnectionString (connectionString : String) :
    Except ConnectionStringError Credentials :=
  match scanSegments {} (connectionString.splitOn ";") with
  | .error e => .error e
  | .ok state => validateState state

/-! ## The inline SASL exchange -/

private abbrev PM (α : Type) :=
  LeanIn.Runtime.Pinned (Except AmqpLeanIn.Client.Error α)

private def pmBind {α β : Type} (a : PM α) (f : α → PM β) : PM β :=
  LeanIn.Runtime.Pinned.bind a (fun result =>
    match result with
    | Except.ok value => f value
    | Except.error e => LeanIn.Runtime.Pinned.ret (Except.error e))

private def pmPure {α : Type} (value : α) : PM α :=
  LeanIn.Runtime.Pinned.ret (Except.ok value)

private def pmThrow {α : Type} (e : AmqpLeanIn.Client.Error) : PM α :=
  LeanIn.Runtime.Pinned.ret (Except.error e)

private instance : Monad PM where
  pure := pmPure
  bind := pmBind

private instance : MonadExcept AmqpLeanIn.Client.Error PM where
  throw := pmThrow
  tryCatch := fun a h =>
    LeanIn.Runtime.Pinned.bind a (fun result =>
      match result with
      | Except.ok value => LeanIn.Runtime.Pinned.ret (Except.ok value)
      | Except.error e => h e)

private def pmLift {α : Type} (a : LeanIn.Runtime.Pinned α) : PM α :=
  LeanIn.Runtime.Pinned.bind a (fun value =>
    LeanIn.Runtime.Pinned.ret (Except.ok value))

private def be32 (bytes : ByteArray) (start : Nat) : Nat :=
  (bytes.data.extract start (start + sizeOctets)).foldl
    (fun acc byte => acc * 256 + byte.toNat) 0

private def effectsBytes (effects : List (SpecAMQP.Client.State.Effect Empty)) :
    ByteArray :=
  Id.run do
    let mut acc := ByteArray.empty
    for effect in effects do
      match effect with
      | .octets data => acc := acc ++ ByteArray.mk data
      | _ => pure ()
    return acc

private def writeEffects (ch : AmqpLeanIn.Channel)
    (effects : List (SpecAMQP.Client.State.Effect Empty)) : PM Unit := do
  let bytes := effectsBytes effects
  if bytes.isEmpty then
    pure ()
  else
    let result ← pmLift (AmqpLeanIn.Channel.write ch bytes)
    match result with
    | .ok () => pure ()
    | .error e => throw (.transport e)

private def readSome (ch : AmqpLeanIn.Channel) : PM ByteArray := do
  let result ← pmLift (AmqpLeanIn.Channel.read ch { maxBytes := 65536 })
  match result with
  | .ok (.data bytes) => pure bytes
  | .ok .eof => throw (.transport .closed)
  | .error e => throw (.transport e)

/-- A protocol-layer refusal from a send or an arriving frame: a failed SASL
outcome carries no condition and reports the declared outcome name as the
authentication outcome; every other refusal is a protocol failure. -/
private def refusalError (refusal : Refusal) : AmqpLeanIn.Client.Error :=
  if refusal.condition == "" then
    .authentication "PLAIN" refusal.reasonClass
  else
    .protocol refusal.condition refusal.reasonClass refusal.detail

/-- A refusal of the initiation: mechanism selection or initiation refused is an
authentication failure named by the refusal's reason class. -/
private def initiationError (refusal : Refusal) : AmqpLeanIn.Client.Error :=
  .authentication "PLAIN" refusal.reasonClass

/-- Whether a decoded frame's performative is `sasl-challenge`, read through the
frame layer's descriptor lookup rather than a token comparison. -/
private def isSaslChallenge (frame : Frame) : Bool :=
  match frame.body with
  | some (.described descriptor _) =>
    match typeOfDescriptor descriptor with
    | some declaration => declaration.name == "sasl-challenge"
    | none => false
  | _ => false

/-- The inline exchange loop: the protocol header, then complete SASL frames
split by their four-octet size prefix, each fed to the pure engine with every
emitted octet written once. -/
private partial def exchangeLoop {Profile : Type}
    [SpecAMQP.Client.BrokerProfile.BrokerProfile Profile]
    (profile : Profile) (creds : Credentials)
    (ch : AmqpLeanIn.Channel) (engine : SpecAMQP.Client.Sasl.Engine)
    (buf : ByteArray) (headerDone sentInit : Bool) : PM Unit := do
  if !headerDone then
    if buf.size < headerOctets then
      let more ← readSome ch
      exchangeLoop profile creds ch engine (buf ++ more) false sentInit
    else do
      let header := buf.extract 0 headerOctets
      let rest := buf.extract headerOctets buf.size
      match SpecAMQP.Client.Sasl.step profile engine (.octets header.data) with
      | .error refusal => throw (refusalError refusal)
      | .ok (engine', effects) => do
          writeEffects ch effects
          exchangeLoop profile creds ch engine' rest true sentInit
  else if buf.size < sizeOctets then
    let more ← readSome ch
    exchangeLoop profile creds ch engine (buf ++ more) true sentInit
  else do
    let size := be32 buf 0
    if size < headerOctets then
      throw (.protocol framingError "sizeMismatch"
        s!"SIZE {size} is below the {headerOctets}-octet frame header")
    else if buf.size < size then
      let more ← readSome ch
      exchangeLoop profile creds ch engine (buf ++ more) true sentInit
    else do
      let frameBytes := buf.extract 0 size
      let rest := buf.extract size buf.size
      match readFrame frameBytes.data with
      | .error refusal =>
          throw (.protocol framingError refusal.reasonClass refusal.message)
      | .ok (frame, _) =>
          if sentInit && isSaslChallenge frame then
            throw (.authentication "PLAIN" "challenge")
          else
            match SpecAMQP.Client.Sasl.step profile engine
                (.octets frameBytes.data) with
            | .error refusal => throw (refusalError refusal)
            | .ok (engine', effects) => do
                writeEffects ch effects
                if engine'.endpoint.layer == Layer.amqp &&
                    engine'.endpoint.phase == SaslPhase.absent then
                  if rest.isEmpty then
                    pure ()
                  else
                    throw (.protocol framingError "malformed"
                      "unexpected octets after the SASL outcome")
                else if !sentInit &&
                    engine'.endpoint.phase == SaslPhase.mechanismsKnown then
                  match SpecAMQP.Client.Sasl.step profile engine'
                      (.request (.initiateWithResponse (plainResponse creds).data)) with
                  | .error refusal => throw (initiationError refusal)
                  | .ok (engine'', effects') => do
                      writeEffects ch effects'
                      exchangeLoop profile creds ch engine'' rest true true
                else
                  exchangeLoop profile creds ch engine' rest true sentInit

private def runPlain {Profile : Type}
    [SpecAMQP.Client.BrokerProfile.BrokerProfile Profile]
    (profile : Profile) (creds : Credentials) (ch : AmqpLeanIn.Channel) : PM Unit := do
  match SpecAMQP.Client.Sasl.step profile SpecAMQP.Client.Sasl.Engine.initial
      (.request .sendHeader) with
  | .error refusal => throw (refusalError refusal)
  | .ok (engine, effects) => do
      writeEffects ch effects
      exchangeLoop profile creds ch engine ByteArray.empty false false

/-- Run the SASL PLAIN exchange with these credentials and a broker profile value
on the connection's owner lane, after verified TLS and before any AMQP octet.
Every SASL engine step uses the supplied profile. -/
def plainHandlerWith {Profile : Type}
    [SpecAMQP.Client.BrokerProfile.BrokerProfile Profile]
    (profile : Profile) (creds : Credentials) : AmqpLeanIn.Client.SaslHandler := fun ch =>
  LeanIn.Runtime.Pinned.handle
    (runPlain profile creds ch)
    (fun ioErr => pure (.error (.transport (.net (.io (toString ioErr))))))

/-- The RabbitMQ profile value used by the default `plainHandler` and `handler`. -/
private def defaultProfile : SpecAMQP.Client.Profile.RabbitMQ.Profile := {}

/-- Run the SASL PLAIN exchange with these credentials using the default RabbitMQ
profile, on the connection's owner lane, after verified TLS and before any AMQP
octet. -/
def plainHandler (creds : Credentials) : AmqpLeanIn.Client.SaslHandler :=
  plainHandlerWith defaultProfile creds

/-- The authentication plug-in over a broker profile value: reads the two
environment variables on each invocation on the owner lane, selects no
authentication when both are absent, and otherwise runs the inline PLAIN exchange
with the supplied profile or reports the configuration failure before any
application byte is written. -/
def handlerWith {Profile : Type}
    [SpecAMQP.Client.BrokerProfile.BrokerProfile Profile]
    (profile : Profile) : AmqpLeanIn.Client.SaslHandler := fun ch =>
  LeanIn.Runtime.Pinned.handle
    (LeanIn.Runtime.Pinned.bind
      (LeanIn.Runtime.PinnedConn.liftIO (IO.getEnv nameVariable))
      (fun name? =>
        LeanIn.Runtime.Pinned.bind
          (LeanIn.Runtime.PinnedConn.liftIO (IO.getEnv keyVariable))
          (fun key? =>
            let env : String → Option String := fun varName =>
              if varName == nameVariable then name?
              else if varName == keyVariable then key?
              else none
            match load env with
            | .ok none => pure (.ok () : Except AmqpLeanIn.Client.Error Unit)
            | .ok (some creds) => plainHandlerWith profile creds ch
            | .error e => pure (.error e : Except AmqpLeanIn.Client.Error Unit))))
    (fun ioErr => pure (.error (.transport (.net (.io (toString ioErr))))))

/-- The supported authentication plug-in: the RabbitMQ-profile
`handlerWith`. Reads the two environment variables on each invocation on the
owner lane, selects no authentication when both are absent, and otherwise runs
the inline PLAIN exchange or reports the configuration failure before any
application byte is written. -/
def handler : AmqpLeanIn.Client.SaslHandler := handlerWith defaultProfile

end AmqpLeanIn.Auth
