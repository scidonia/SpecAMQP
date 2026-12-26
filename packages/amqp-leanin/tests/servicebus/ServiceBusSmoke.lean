import LeanIn
import LeanIn.Runtime.Net
import LeanIn.Runtime.Clock
import Tls
import AmqpLeanIn.Channel
import AmqpLeanIn.Error
import AmqpLeanIn.Client
import AmqpLeanIn.Auth
import Client.Message
import Client.BrokerProfile
import Client.Profile.ServiceBus
import Generated.Oasis.Types
import Spec.Codec

/-!
# Off-gate live Service Bus smoke driver

Compiled caller for the live Service Bus smoke steps. Each invocation takes one
step identifier, runs self-contained connection episodes against the configured
Service Bus namespace using runtime environment only, prints fixed labels,
synthetic parsed values, typed conditions and numeric counts, and exits:

* 0 when all assertions of the step hold,
* 1 when one of the step's own assertions fails, with a fixed relation label,
* 2 for a setup failure before any assertion, naming only the environment variable.

The steps are invoked by `scripts/servicebus-smoke.sh` in a fixed order, with
independent `az` queue count observations interleaved at state boundaries.
`SB5A`/`SB5B`, `SB7A`/`SB7B` and `SB9A`/`SB9B`/`SB9C` are state-boundary
substeps of the matching contract scenario. No credential, host, namespace,
resource group, subscription, queue or policy value is printed: provider
descriptions are sanitised with placeholders before output.
-/

open LeanIn
open AmqpLeanIn
open SpecAMQP.Spec.Codec (Value sameValue)
open SpecAMQP.Client (sectionByDescriptor? headerDeliveryCount? headerFirstAcquirer?
  propertiesField? applicationProperty? annotation?)
open SpecAMQP.Client.BrokerProfile

namespace ServiceBusSmoke

private abbrev Exec := LeanIn.Sched.Executor LeanIn.Task.Item 256
private abbrev ClientHandle := AmqpLeanIn.Client.Client
private abbrev ClientError := AmqpLeanIn.Client.Error
private abbrev COptions := AmqpLeanIn.Client.Options
private abbrev CMessage := AmqpLeanIn.Client.Message
private abbrev CDelivery := AmqpLeanIn.Client.Delivery
private abbrev CSendOutcome := AmqpLeanIn.Client.SendOutcome

private instance : Inhabited (Runtime.Pinned α) :=
  ⟨Runtime.Pinned.fail default⟩

private abbrev EA (α : Type) := LeanIn.Task.EAsync IO.Error α

private def failAssert {α : Type} (msg : String) : EA α :=
  throw (IO.userError ("ASSERT: " ++ msg))

private def failSetup {α : Type} (msg : String) : EA α :=
  throw (IO.userError ("SETUP: " ++ msg))

private def ioA {α : Type} (act : IO α) : EA α :=
  LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.ofIO act)

private def capture {α : Type} (a : LeanIn.Task.EAsync ClientError α) :
    EA (Except ClientError α) :=
  LeanIn.Task.EAsync.ofAsync a

private def require (cond : Bool) (msg : String) : EA Unit :=
  if cond then pure () else failAssert msg

private def requireSome {α : Type} (o : Option α) (label : String) : EA α :=
  match o with
  | some v => pure v
  | none => failAssert label

private def liveSleep (clock : Runtime.Clock) (ms : Nat) : EA Unit :=
  LeanIn.Task.EAsync.ofAsync
    (Runtime.Time.sleep clock (Std.Time.Millisecond.Offset.ofNat ms))

private def timedReceiveDeferred (clock : Runtime.Clock) (ms : Nat)
    (client : ClientHandle) : EA (Option (Except ClientError CDelivery)) :=
  LeanIn.Task.EAsync.ofAsync
    (Runtime.Time.withTimeout clock (Std.Time.Millisecond.Offset.ofNat ms)
      (AmqpLeanIn.Client.receiveDeferred client))

/-! ## Runtime configuration and sanitisation -/

private structure Config where
  host : String
  port : Nat
  queue : String
  senderTarget : String
  receiverSource : String
  dlqSource : String
  policyName : String
  policyKey : String

private def insertPair (p : String × String) :
    List (String × String) → List (String × String)
  | [] => [p]
  | q :: qs =>
      if p.2.length > q.2.length then p :: q :: qs else q :: insertPair p qs

private def sortPairs (ps : List (String × String)) : List (String × String) :=
  ps.foldl (fun acc p => insertPair p acc) []

private def replaceLiteral (text needle repl : String) : String :=
  if needle.isEmpty then text else text.replace needle repl

private def sanitize (cfg : Config) (text : String) : String :=
  let pairs :=
    [("<host>", cfg.host),
     ("<queue>", cfg.queue),
     ("<policy>", cfg.policyName),
     ("<key>", cfg.policyKey)].filter (fun (_, v) => !v.isEmpty)
  (sortPairs pairs).foldl (fun acc (placeholder, value) =>
    replaceLiteral acc value placeholder) text

private def emit (cfg : Config) (line : String) : EA Unit :=
  ioA (IO.println (sanitize cfg line))

private def sanitizeOneLine (cfg : Config) (text : String) : String :=
  ((sanitize cfg text).replace "\n" " ").replace "\r" " "

/-- Keep the provider's static refusal text while redacting its dynamic tracking
identifiers (TrackingId, SystemTracker, link instance and Timestamp). -/
private def sanitizeProviderDescription (cfg : Config) (text : String) : String :=
  let cleaned := sanitizeOneLine cfg text
  let rec strip : List String → String
    | [] => cleaned
    | marker :: rest =>
        match (cleaned.splitOn marker).head? with
        | some headText =>
            if headText.length < cleaned.length then headText else strip rest
        | none => strip rest
  strip [" TrackingId:", " SystemTracker:", " bi::", " Timestamp:"]

private def errorClass (cfg : Config) (err : ClientError) : String :=
  match err with
  | .protocol condition reasonClass _ =>
      s!"protocol condition={sanitizeOneLine cfg condition} reason-class={sanitizeOneLine cfg reasonClass}"
  | .transport _ => "transport"
  | .closed => "closed"
  | .authentication mechanism outcome =>
      s!"authentication mechanism={sanitizeOneLine cfg mechanism} outcome={sanitizeOneLine cfg outcome}"
  | .config => "config"

/-! ## Values, sections and message helpers -/

private def sectionOf (typeName : String) (body : Value) : Value :=
  match SpecAMQP.Generated.Oasis.descriptorOf typeName with
  | some descriptor =>
      .described (.ulong (descriptor.domain * 2 ^ 32 + descriptor.code)) body
  | none => .described (.symbol ("internal-missing-descriptor:" ++ typeName)) body

private def smokeCondition : String := "com.smoke:reject-probe"
private def smokeRejectDescription : String := "synthetic smoke rejection"
private def smokeCreationTime : Int := 1700000000000
private def smokeUuidBits : Array UInt8 :=
  #[0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef,
    0x10, 0x32, 0x54, 0x76, 0x98, 0xba, 0xdc, 0xfe]
private def smokeBody : Array UInt8 :=
  #[0, 1, 2, 3, 17, 34, 51, 68, 85, 102, 119, 136, 153, 170, 187, 204, 221, 238, 255]

private def fullHeaderBody : Value :=
  .list [.boolean true, .ubyte 5, .uint 60000]

private def clientAnnotationsBody : Value :=
  .map [(.symbol "x-smoke-client-ann", .string "keep-fid-1")]

private def fullPropertiesBody : Value :=
  .list [
    .ulong 1234567890123,                 -- message-id
    .null,                                -- user-id
    .null,                                -- to
    .null,                                -- subject
    .null,                                -- reply-to
    .uuid smokeUuidBits,                  -- correlation-id
    .symbol "application/octet-stream",   -- content-type
    .symbol "identity",                   -- content-encoding
    .null,                                -- absolute-expiry-time
    .timestamp smokeCreationTime,         -- creation-time
    .string "smoke-group-1",              -- group-id
    .null,                                -- group-sequence
    .string "smoke-reply-group-1"         -- reply-to-group-id
  ]

private def propertiesWithIds (messageId correlationId : Value) : Value :=
  .list [
    messageId, .null, .null, .null, .null, correlationId,
    .symbol "application/octet-stream", .symbol "identity"
  ]

private def fullAppPropertiesBody : Value :=
  .map [
    (.string "str-key", .string "synthetic-string"),
    (.string "u32-key", .uint 7),
    (.string "u64-key", .ulong 9007199254740993),
    (.string "bool-key", .boolean true),
    (.string "i32-key", .int (-42))
  ]

private def fullMessage : CMessage :=
  { sections :=
      [ sectionOf "header" fullHeaderBody,
        sectionOf "message-annotations" clientAnnotationsBody,
        sectionOf "properties" fullPropertiesBody,
        sectionOf "application-properties" fullAppPropertiesBody,
        sectionOf "data" (.binary smokeBody) ] }

private def markedMessage (id : Nat) (marker : String)
    (payload : Array UInt8 := smokeBody) : CMessage :=
  { sections :=
      [ sectionOf "properties" (.list [
          .ulong id, .null, .null, .null, .null, .null,
          .symbol "application/octet-stream", .symbol "identity"]),
        sectionOf "application-properties" (.map [
          (.string "smoke-marker", .string marker)]),
        sectionOf "data" (.binary payload) ] }

private def idMessage (messageId correlationId : Value) : CMessage :=
  { sections :=
      [ sectionOf "properties" (propertiesWithIds messageId correlationId),
        sectionOf "application-properties" (.map [
          (.string "smoke-marker", .string "id-probe")]),
        sectionOf "data" (.binary smokeBody) ] }

private def binaryAppPropertyMessage : CMessage :=
  { sections :=
      [ sectionOf "properties" (.list [
          .ulong 909, .null, .null, .null, .null, .null,
          .symbol "application/octet-stream", .symbol "identity"]),
        sectionOf "application-properties" (.map [
          (.string "bin-key", .binary #[0x02, 0x04, 0x06])]),
        sectionOf "data" (.binary smokeBody) ] }

private def stringContentTypeMessage : CMessage :=
  { sections :=
      [ sectionOf "properties" (.list [
          .ulong 910, .null, .null, .null, .null, .null,
          .string "application/octet-stream", .symbol "identity"]),
        sectionOf "data" (.binary smokeBody) ] }

private def stringContentEncodingMessage : CMessage :=
  { sections :=
      [ sectionOf "properties" (.list [
          .ulong 911, .null, .null, .null, .null, .null,
          .symbol "application/octet-stream", .string "identity"]),
        sectionOf "data" (.binary smokeBody) ] }

private def isUuidValue : Value → Bool
  | .uuid _ => true
  | _ => false

private def isTimestampValue : Value → Bool
  | .timestamp _ => true
  | _ => false

private def isIntegralValue : Value → Bool
  | .long _ => true
  | .ulong _ => true
  | .int _ => true
  | .uint _ => true
  | .short _ => true
  | .ushort _ => true
  | .byte _ => true
  | .ubyte _ => true
  | _ => false

private def isNonNull (o : Option Value) : Bool :=
  match o with
  | some v => !sameValue v .null
  | none => false

private partial def valueContainsText (needle : String) : Value → Bool
  | .string s => (s.splitOn needle).length > 1
  | .symbol s => (s.splitOn needle).length > 1
  | .list items => items.any (valueContainsText needle)
  | .map pairs => pairs.any (fun (k, v) =>
      valueContainsText needle k || valueContainsText needle v)
  | .array _ items => items.any (valueContainsText needle)
  | .described descriptor body =>
      valueContainsText needle descriptor || valueContainsText needle body
  | _ => false

private def messageContainsText (m : CMessage) (needle : String) : Bool :=
  m.sections.any (valueContainsText needle)

private def checkHeaderCount (m : CMessage) (expected : Nat)
    (label : String) : EA Unit :=
  match headerDeliveryCount? m with
  | some (.uint count) => require (count == expected) label
  | _ => failAssert label

private def checkFirstAcquirerNone (m : CMessage) (label : String) : EA Unit :=
  match headerFirstAcquirer? m with
  | none => pure ()
  | some _ => failAssert label

private def checkMessageStatePresent (m : CMessage) (label : String) : EA Unit :=
  require (isNonNull (annotation? m .message (.symbol "x-opt-message-state"))) label

private def checkHeaderField (m : CMessage) (fieldName : String)
    (expected : Value) (label : String) : EA Unit :=
  match SpecAMQP.Client.sectionField? m "header" fieldName with
  | some value => require (sameValue value expected) label
  | none => failAssert label

private def checkProperty (m : CMessage) (fieldName : String)
    (expected : Value) (label : String) : EA Unit :=
  match propertiesField? m fieldName with
  | some value => require (sameValue value expected) label
  | none => failAssert label

private def checkAppProperty (m : CMessage) (key : String)
    (expected : Value) (label : String) : EA Unit :=
  match applicationProperty? m key with
  | some value => require (sameValue value expected) label
  | none => failAssert label

private def checkAppPropertyAbsent (m : CMessage) (key : String)
    (label : String) : EA Unit :=
  match applicationProperty? m key with
  | none => pure ()
  | some _ => failAssert label

private def checkAnnotationPresent (m : CMessage) (which : SpecAMQP.Client.AnnotationSection)
    (key : String) (label : String) : EA Unit :=
  require (isNonNull (annotation? m which (.symbol key))) label

private def checkDataBody (m : CMessage) (payload : Array UInt8)
    (label : String) : EA Unit :=
  match sectionByDescriptor? m "data" with
  | some value =>
      require (sameValue value (sectionOf "data" (.binary payload))) label
  | none => failAssert label

private structure DeliveryMeta where
  lockToken : Value
  enqueued : Value
  sequence : Value
  lockedUntil : Value

private def deliveryMeta (m : CMessage) (tag : String) : EA DeliveryMeta := do
  let lockToken ← requireSome
    (annotation? m .delivery (.symbol "x-opt-lock-token"))
    s!"{tag}.lock-token=absent"
  require (isUuidValue lockToken) s!"{tag}.lock-token=not-uuid"
  let enqueued ← requireSome
    (annotation? m .message (.symbol "x-opt-enqueued-time"))
    s!"{tag}.enqueued-time=absent"
  require (isTimestampValue enqueued) s!"{tag}.enqueued-time=not-timestamp"
  let sequence ← requireSome
    (annotation? m .message (.symbol "x-opt-sequence-number"))
    s!"{tag}.sequence-number=absent"
  require (isIntegralValue sequence) s!"{tag}.sequence-number=not-integral"
  let lockedUntil ← requireSome
    (annotation? m .message (.symbol "x-opt-locked-until"))
    s!"{tag}.locked-until=absent"
  require (isTimestampValue lockedUntil) s!"{tag}.locked-until=not-timestamp"
  pure { lockToken := lockToken, enqueued := enqueued,
         sequence := sequence, lockedUntil := lockedUntil }

private def markerOf (m : CMessage) : Option String :=
  match applicationProperty? m "smoke-marker" with
  | some (.string text) => some text
  | _ => none

/-! ## Client helpers -/

private def clientOptions (clock : Runtime.Clock) (cfg : Config)
    (mode : AmqpLeanIn.Client.ReceiveMode) (openHostname : Option String)
    (receiverSource : String) (window : Option Nat := none)
    (timeoutMs : Nat := 30000) : COptions :=
  { clock := clock
    caFile := none
    timeout := some (Std.Time.Millisecond.Offset.ofNat timeoutMs)
    receiveMode := mode
    sasl := some (AmqpLeanIn.Auth.handlerWith
      SpecAMQP.Client.Profile.ServiceBus.serviceBus)
    openHostname := openHostname
    senderTarget := some cfg.senderTarget
    receiverSource := some receiverSource
    receiverCreditWindow := window }

private def connectOk (e : Exec) (cfg : Config) (addr : Std.Net.SocketAddress)
    (opts : COptions) (label : String) : EA ClientHandle := do
  match ← capture (AmqpLeanIn.Client.connect e addr cfg.host opts) with
  | .ok client => pure client
  | .error _ => failAssert label

private def connectAttempt (e : Exec) (cfg : Config) (addr : Std.Net.SocketAddress)
    (opts : COptions) : EA (Except ClientError ClientHandle) :=
  capture (AmqpLeanIn.Client.connect e addr cfg.host opts)

private def closeQuietly (client : ClientHandle) : EA Unit := do
  let _ ← capture (AmqpLeanIn.Client.close client)
  pure ()

private def closeOk (client : ClientHandle) (label : String) : EA Unit := do
  match ← capture (AmqpLeanIn.Client.close client) with
  | .ok _ => pure ()
  | .error _ => failAssert label

private def acceptOk (client : ClientHandle) (delivery : CDelivery)
    (label : String) : EA Unit := do
  match ← capture (AmqpLeanIn.Client.accept client delivery) with
  | .ok () => pure ()
  | .error _ => failAssert label

private def sendOk (client : ClientHandle) (message : CMessage)
    (label : String) : EA Unit := do
  match ← capture (AmqpLeanIn.Client.send client message) with
  | .ok _ => pure ()
  | .error _ => failAssert label

private def sendOutcomeSent (client : ClientHandle) (message : CMessage)
    (label : String) : EA Unit := do
  match ← capture (AmqpLeanIn.Client.sendOutcome client message) with
  | .ok .sent => pure ()
  | _ => failAssert label

private def pollForDelivery (fuel : Nat) (e : Exec) (cfg : Config)
    (clock : Runtime.Clock) (addr : Std.Net.SocketAddress) (receiverSource : String)
    (label : String) : EA (ClientHandle × CDelivery) := do
  match fuel with
  | 0 => failAssert s!"{label}.watchdog=expired"
  | fuel + 1 =>
      liveSleep clock 3000
      let opts := clientOptions clock cfg .deferred (some cfg.host) receiverSource
        none 30000
      let client ← connectOk e cfg addr opts s!"{label}.connect=failed"
      let outcome ← timedReceiveDeferred clock 12000 client
      match outcome with
      | some (.ok delivery) => pure (client, delivery)
      | _ =>
          closeQuietly client
          pollForDelivery fuel e cfg clock addr receiverSource label

/-! ## Steps SB1–SB9 -/

private def scenarioSB1 (e : Exec) (cfg : Config) (clock : Runtime.Clock)
    (addr : Std.Net.SocketAddress) : EA Unit := do
  emit cfg "sb1.sender-target=queue-node-name"
  emit cfg "sb1.receiver-source=queue-node-name"
  let opts := clientOptions clock cfg .deferred (some cfg.host) cfg.receiverSource
  let client ← connectOk e cfg addr opts "sb1.connect=failed"
  emit cfg "sb1.connect=ok"
  emit cfg "sb1.open-hostname=accepted"
  emit cfg "sb1.sasl=plain-profile-selected"
  emit cfg "sb1.addressing=accepted"
  closeOk client "sb1.close=failed"
  let negativeOpts := clientOptions clock cfg .deferred none cfg.receiverSource
    none 15000
  match ← connectAttempt e cfg addr negativeOpts with
  | .ok client =>
      closeQuietly client
      failAssert "sb1.omitted-open-hostname=accepted"
  | .error err =>
      match err with
      | .protocol _ _ _ =>
          emit cfg s!"sb1.omitted-open-hostname=refused kind={errorClass cfg err}"
      | .transport _ =>
          emit cfg s!"sb1.omitted-open-hostname=refused kind={errorClass cfg err}"
      | _ =>
          failAssert s!"sb1.omitted-open-hostname=refused-unexpected kind={errorClass cfg err}"

private def scenarioSB2 (e : Exec) (cfg : Config) (clock : Runtime.Clock)
    (addr : Std.Net.SocketAddress) : EA Unit := do
  let opts := clientOptions clock cfg .deferred (some cfg.host) cfg.receiverSource
  let client ← connectOk e cfg addr opts "sb2.connect=failed"
  sendOk client fullMessage "sb2.send=failed"
  let delivery ← match ← capture (AmqpLeanIn.Client.receiveDeferred client) with
    | .ok d => pure d
    | .error _ => failAssert "sb2.receive=failed"
  let m := delivery.message
  checkHeaderField m "durable" (.boolean true) "sb2.header.durable=mismatch"
  checkHeaderField m "priority" (.ubyte 5) "sb2.header.priority=mismatch"
  checkHeaderField m "ttl" (.uint 60000) "sb2.header.ttl=mismatch"
  checkHeaderCount m 0 "sb2.header.delivery-count=mismatch"
  checkFirstAcquirerNone m "sb2.header.first-acquirer=present"
  checkProperty m "message-id" (.ulong 1234567890123) "sb2.properties.message-id=mismatch"
  checkProperty m "correlation-id" (.uuid smokeUuidBits)
    "sb2.properties.correlation-id=mismatch"
  checkProperty m "content-type" (.symbol "application/octet-stream")
    "sb2.properties.content-type=mismatch"
  checkProperty m "content-encoding" (.symbol "identity")
    "sb2.properties.content-encoding=mismatch"
  checkProperty m "creation-time" (.timestamp smokeCreationTime)
    "sb2.properties.creation-time=mismatch"
  checkProperty m "group-id" (.string "smoke-group-1")
    "sb2.properties.group-id=mismatch"
  checkProperty m "reply-to-group-id" (.string "smoke-reply-group-1")
    "sb2.properties.reply-to-group-id=mismatch"
  checkAnnotationPresent m .message "x-smoke-client-ann" "sb2.annotation.client=absent"
  match annotation? m .message (.symbol "x-smoke-client-ann") with
  | some (.string "keep-fid-1") => pure ()
  | _ => failAssert "sb2.annotation.client=mismatch"
  checkAnnotationPresent m .message "x-opt-enqueued-time"
    "sb2.annotation.enqueued-time=absent"
  checkAnnotationPresent m .message "x-opt-sequence-number"
    "sb2.annotation.sequence-number=absent"
  checkAnnotationPresent m .message "x-opt-locked-until"
    "sb2.annotation.locked-until=absent"
  match annotation? m .message (.symbol "x-opt-enqueued-time") with
  | some (.timestamp _) => pure ()
  | _ => failAssert "sb2.annotation.enqueued-time=not-timestamp"
  match annotation? m .message (.symbol "x-opt-sequence-number") with
  | some v => require (isIntegralValue v) "sb2.annotation.sequence-number=not-integral"
  | none => failAssert "sb2.annotation.sequence-number=absent"
  match annotation? m .message (.symbol "x-opt-locked-until") with
  | some (.timestamp _) => pure ()
  | _ => failAssert "sb2.annotation.locked-until=not-timestamp"
  match annotation? m .message (.symbol "x-opt-partition-key") with
  | some (.string "smoke-group-1") => emit cfg "sb2.annotation.partition-key=present"
  | some _ => emit cfg "sb2.annotation.partition-key=present-other"
  | none => emit cfg "sb2.annotation.partition-key=absent"
  match annotation? m .delivery (.symbol "x-opt-lock-token") with
  | some v => require (isUuidValue v) "sb2.annotation.lock-token=not-uuid"
  | none => failAssert "sb2.annotation.lock-token=absent"
  checkAppProperty m "str-key" (.string "synthetic-string")
    "sb2.app-property.str=mismatch"
  checkAppProperty m "u32-key" (.uint 7) "sb2.app-property.u32=mismatch"
  checkAppProperty m "u64-key" (.ulong 9007199254740993)
    "sb2.app-property.u64=mismatch"
  checkAppProperty m "bool-key" (.boolean true) "sb2.app-property.bool=mismatch"
  checkAppProperty m "i32-key" (.int (-42)) "sb2.app-property.i32=mismatch"
  checkDataBody m smokeBody "sb2.body.data=mismatch"
  acceptOk client delivery "sb2.accept=failed"
  emit cfg "sb2.fidelity=preserved"
  -- Non-string message-id/correlation-id constructors across three messages.
  let idCases : List (Value × Value × String × String) := [
    (.ulong 1234567890123, .uuid smokeUuidBits,
      "sb2.msg-id-ulong=preserved", "sb2.correlation-id-uuid=preserved"),
    (.uuid smokeUuidBits, .binary #[4, 5, 6, 7],
      "sb2.msg-id-uuid=preserved", "sb2.correlation-id-binary=preserved"),
    (.binary #[1, 2, 3, 4], .ulong 1234567890123,
      "sb2.msg-id-binary=preserved", "sb2.correlation-id-ulong=preserved")
  ]
  for (messageId, correlationId, idLabel, corrLabel) in idCases do
    sendOk client (idMessage messageId correlationId) "sb2.id-probe.send=failed"
    let idDelivery ← match ← capture (AmqpLeanIn.Client.receiveDeferred client) with
      | .ok d => pure d
      | .error _ => failAssert "sb2.id-probe.receive=failed"
    checkProperty idDelivery.message "message-id" messageId
      "sb2.id-probe.message-id=mismatch"
    checkProperty idDelivery.message "correlation-id" correlationId
      "sb2.id-probe.correlation-id=mismatch"
    acceptOk client idDelivery "sb2.id-probe.accept=failed"
    emit cfg idLabel
    emit cfg corrLabel
  closeOk client "sb2.close=failed"

private def scenarioSB3 (e : Exec) (cfg : Config) (clock : Runtime.Clock)
    (addr : Std.Net.SocketAddress) : EA Unit := do
  let opts := clientOptions clock cfg .deferred (some cfg.host) cfg.receiverSource
  let client ← connectOk e cfg addr opts "sb3.connect=failed"
  sendOutcomeSent client (markedMessage 303 "sb3") "sb3.send-outcome=not-sent"
  emit cfg "sb3.send-outcome=sent"
  let delivery ← match ← capture (AmqpLeanIn.Client.receiveDeferred client) with
    | .ok d => pure d
    | .error _ => failAssert "sb3.receive=failed"
  checkHeaderCount delivery.message 0 "sb3.header.delivery-count=mismatch"
  checkFirstAcquirerNone delivery.message "sb3.header.first-acquirer=present"
  acceptOk client delivery "sb3.accept=failed"
  emit cfg "sb3.accept=ok"
  emit cfg "sb3.delivery-count=0"
  emit cfg "sb3.first-acquirer=absent"
  closeOk client "sb3.close=failed"

private def scenarioSB4 (e : Exec) (cfg : Config) (clock : Runtime.Clock)
    (addr : Std.Net.SocketAddress) : EA Unit := do
  let opts := clientOptions clock cfg .deferred (some cfg.host) cfg.receiverSource
  let client ← connectOk e cfg addr opts "sb4.connect=failed"
  sendOk client (markedMessage 404 "sb4") "sb4.send=failed"
  let delivery0 ← match ← capture (AmqpLeanIn.Client.receiveDeferred client) with
    | .ok d => pure d
    | .error _ => failAssert "sb4.receive=failed"
  checkHeaderCount delivery0.message 0 "sb4.delivery1.delivery-count=mismatch"
  checkFirstAcquirerNone delivery0.message "sb4.delivery1.first-acquirer=present"
  let meta0 ← deliveryMeta delivery0.message "sb4.delivery1"
  let mut previous := delivery0
  let mut previousMeta := meta0
  let mut deliveryCount := 1
  for cycle in [0:3] do
    match ← capture (AmqpLeanIn.Client.release client previous) with
    | .ok () => pure ()
    | .error _ => failAssert s!"sb4.release{cycle + 1}=failed"
    let next ← match ← capture (AmqpLeanIn.Client.receiveDeferred client) with
      | .ok d => pure d
      | .error _ => failAssert s!"sb4.redelivery{cycle + 1}.receive=failed"
    let tag := s!"sb4.redelivery{cycle + 1}"
    checkHeaderCount next.message 0 s!"{tag}.delivery-count=mismatch"
    checkFirstAcquirerNone next.message s!"{tag}.first-acquirer=present"
    let dm ← deliveryMeta next.message tag
    require (!sameValue dm.lockToken previousMeta.lockToken)
      s!"{tag}.lock-token=unchanged"
    require (sameValue dm.enqueued previousMeta.enqueued)
      s!"{tag}.enqueued-time=changed"
    require (sameValue dm.sequence previousMeta.sequence)
      s!"{tag}.sequence-number=changed"
    previous := next
    previousMeta := dm
    deliveryCount := deliveryCount + 1
    emit cfg s!"{tag}.delivery-count=0"
    emit cfg s!"{tag}.first-acquirer=absent"
    emit cfg s!"{tag}.lock-token=new"
  acceptOk client previous "sb4.accept=failed"
  emit cfg s!"sb4.deliveries={deliveryCount}"
  emit cfg "sb4.provider-limit=release-no-increment-no-max"
  closeOk client "sb4.close=failed"

private def scenarioSB5A (e : Exec) (cfg : Config) (clock : Runtime.Clock)
    (addr : Std.Net.SocketAddress) : EA Unit := do
  let opts := clientOptions clock cfg .deferred (some cfg.host) cfg.receiverSource
  let client ← connectOk e cfg addr opts "sb5a.connect=failed"
  sendOk client (markedMessage 505 "sb5-reject") "sb5a.send=failed"
  let delivery ← match ← capture (AmqpLeanIn.Client.receiveDeferred client) with
    | .ok d => pure d
    | .error _ => failAssert "sb5a.receive=failed"
  checkHeaderCount delivery.message 0 "sb5a.header.delivery-count=mismatch"
  match ← capture (AmqpLeanIn.Client.rejectWithError client delivery
      smokeCondition smokeRejectDescription) with
  | .ok () => pure ()
  | .error _ => failAssert "sb5a.reject-with-error=failed"
  emit cfg "sb5a.reject-with-error=ok"
  let redelivery ← timedReceiveDeferred clock 2000 client
  match redelivery with
  | none => emit cfg "sb5a.redelivery=absent"
  | some (.ok _) => failAssert "sb5a.redelivery=unexpected"
  | some (.error _) => failAssert "sb5a.redelivery=connection-error"
  emit cfg "sb5.provider-limit=reject-deadletters-immediately-no-reason"
  closeOk client "sb5a.close=failed"

private def scenarioSB5B (e : Exec) (cfg : Config) (clock : Runtime.Clock)
    (addr : Std.Net.SocketAddress) : EA Unit := do
  let opts := clientOptions clock cfg .deferred (some cfg.host) cfg.dlqSource
    none 30000
  let client ← connectOk e cfg addr opts "sb5b.connect=failed"
  let outcome ← timedReceiveDeferred clock 20000 client
  let delivery ← match outcome with
    | some (.ok d) => pure d
    | some (.error _) =>
        closeQuietly client
        failAssert "sb5b.receive=error"
    | none =>
        closeQuietly client
        failAssert "sb5b.receive=timeout"
  let m := delivery.message
  checkProperty m "message-id" (.ulong 505) "sb5b.properties.message-id=mismatch"
  checkProperty m "content-type" (.symbol "application/octet-stream")
    "sb5b.properties.content-type=mismatch"
  checkProperty m "content-encoding" (.symbol "identity")
    "sb5b.properties.content-encoding=mismatch"
  checkAppProperty m "smoke-marker" (.string "sb5-reject")
    "sb5b.app-property.marker=mismatch"
  checkAppPropertyAbsent m "DeadLetterReason" "sb5b.dead-letter-reason=present"
  checkAppPropertyAbsent m "DeadLetterErrorDescription"
    "sb5b.dead-letter-description=present"
  require (!messageContainsText m smokeCondition)
    "sb5b.rejected-condition=present"
  require (!messageContainsText m smokeRejectDescription)
    "sb5b.rejected-description=present"
  checkMessageStatePresent m "sb5b.message-state=absent"
  checkDataBody m smokeBody "sb5b.body.data=mismatch"
  acceptOk client delivery "sb5b.accept=failed"
  emit cfg "sb5b.dlq-message=received"
  emit cfg "sb5b.dead-letter-reason=absent"
  emit cfg "sb5b.dead-letter-description=absent"
  emit cfg "sb5b.rejected-condition=absent"
  emit cfg "sb5b.message-state=present"
  emit cfg "sb5b.accept=ok"
  closeOk client "sb5b.close=failed"

private def scenarioSB6 (e : Exec) (cfg : Config) (clock : Runtime.Clock)
    (addr : Std.Net.SocketAddress) : EA Unit := do
  let opts := clientOptions clock cfg .deferred (some cfg.host) cfg.receiverSource
  let client ← connectOk e cfg addr opts "sb6.connect=failed"
  sendOk client (markedMessage 606 "sb6") "sb6.send=failed"
  let delivery1 ← match ← capture (AmqpLeanIn.Client.receiveDeferred client) with
    | .ok d => pure d
    | .error _ => failAssert "sb6.receive1=failed"
  checkHeaderCount delivery1.message 0 "sb6.delivery1.delivery-count=mismatch"
  checkFirstAcquirerNone delivery1.message "sb6.delivery1.first-acquirer=present"
  let meta1 ← deliveryMeta delivery1.message "sb6.delivery1"
  closeQuietly client
  emit cfg "sb6.delivery1=count-0-unsettled-closed"
  let (client2, delivery2) ← pollForDelivery 20 e cfg clock addr cfg.receiverSource
    "sb6.redelivery"
  checkHeaderCount delivery2.message 1 "sb6.delivery2.delivery-count=mismatch"
  checkFirstAcquirerNone delivery2.message "sb6.delivery2.first-acquirer=present"
  checkMessageStatePresent delivery2.message "sb6.delivery2.message-state=absent"
  let meta2 ← deliveryMeta delivery2.message "sb6.delivery2"
  require (!sameValue meta2.lockToken meta1.lockToken)
    "sb6.delivery2.lock-token=unchanged"
  require (sameValue meta2.enqueued meta1.enqueued)
    "sb6.delivery2.enqueued-time=changed"
  require (sameValue meta2.sequence meta1.sequence)
    "sb6.delivery2.sequence-number=changed"
  acceptOk client2 delivery2 "sb6.accept=failed"
  emit cfg "sb6.redelivery=received"
  emit cfg "sb6.delivery2.delivery-count=1"
  emit cfg "sb6.delivery2.lock-token=new"
  emit cfg "sb6.delivery2.message-state=present"
  emit cfg "sb6.accept=ok"
  closeOk client2 "sb6.close=failed"

private def scenarioSB7A (e : Exec) (cfg : Config) (clock : Runtime.Clock)
    (addr : Std.Net.SocketAddress) : EA Unit := do
  let opts := clientOptions clock cfg .deferred (some cfg.host) cfg.receiverSource
  let client ← connectOk e cfg addr opts "sb7a.connect=failed"
  sendOk client (markedMessage 707 "sb7") "sb7a.send=failed"
  let delivery1 ← match ← capture (AmqpLeanIn.Client.receiveDeferred client) with
    | .ok d => pure d
    | .error _ => failAssert "sb7a.receive1=failed"
  checkHeaderCount delivery1.message 0 "sb7a.delivery1.delivery-count=mismatch"
  checkFirstAcquirerNone delivery1.message "sb7a.delivery1.first-acquirer=present"
  let meta1 ← deliveryMeta delivery1.message "sb7a.delivery1"
  closeQuietly client
  emit cfg "sb7a.delivery1=count-0-unsettled-closed"
  let (client2, delivery2) ← pollForDelivery 20 e cfg clock addr cfg.receiverSource
    "sb7a.redelivery"
  checkHeaderCount delivery2.message 1 "sb7a.delivery2.delivery-count=mismatch"
  checkFirstAcquirerNone delivery2.message "sb7a.delivery2.first-acquirer=present"
  let meta2 ← deliveryMeta delivery2.message "sb7a.delivery2"
  require (!sameValue meta2.lockToken meta1.lockToken)
    "sb7a.delivery2.lock-token=unchanged"
  require (sameValue meta2.enqueued meta1.enqueued)
    "sb7a.delivery2.enqueued-time=changed"
  require (sameValue meta2.sequence meta1.sequence)
    "sb7a.delivery2.sequence-number=changed"
  closeQuietly client2
  emit cfg "sb7a.delivery2=count-1-unsettled-closed"
  emit cfg "sb7.provider-limit=lock-expiry-increments-max-delivery-deadletters"

private def scenarioSB7B (e : Exec) (cfg : Config) (clock : Runtime.Clock)
    (addr : Std.Net.SocketAddress) : EA Unit := do
  let opts := clientOptions clock cfg .deferred (some cfg.host) cfg.dlqSource
    none 30000
  let client ← connectOk e cfg addr opts "sb7b.connect=failed"
  let outcome ← timedReceiveDeferred clock 20000 client
  let delivery ← match outcome with
    | some (.ok d) => pure d
    | some (.error _) =>
        closeQuietly client
        failAssert "sb7b.receive=error"
    | none =>
        closeQuietly client
        failAssert "sb7b.receive=timeout"
  let m := delivery.message
  checkHeaderCount m 2 "sb7b.header.delivery-count=mismatch"
  checkAppProperty m "DeadLetterReason" (.string "MaxDeliveryCountExceeded")
    "sb7b.dead-letter-reason=mismatch"
  checkAppProperty m "DeadLetterErrorDescription"
    (.string "Message could not be consumed after 2 delivery attempts.")
    "sb7b.dead-letter-description=mismatch"
  checkMessageStatePresent m "sb7b.message-state=absent"
  checkProperty m "message-id" (.ulong 707) "sb7b.properties.message-id=mismatch"
  checkProperty m "content-type" (.symbol "application/octet-stream")
    "sb7b.properties.content-type=mismatch"
  checkProperty m "content-encoding" (.symbol "identity")
    "sb7b.properties.content-encoding=mismatch"
  checkAppProperty m "smoke-marker" (.string "sb7")
    "sb7b.app-property.marker=mismatch"
  checkDataBody m smokeBody "sb7b.body.data=mismatch"
  acceptOk client delivery "sb7b.accept=failed"
  emit cfg "sb7b.dlq-message=received"
  emit cfg "sb7b.header.delivery-count=2"
  emit cfg "sb7b.dead-letter-reason=MaxDeliveryCountExceeded"
  emit cfg "sb7b.dead-letter-description=present"
  emit cfg "sb7b.message-state=present"
  emit cfg "sb7b.accept=ok"
  closeOk client "sb7b.close=failed"

private def scenarioSB8 (e : Exec) (cfg : Config) (clock : Runtime.Clock)
    (addr : Std.Net.SocketAddress) : EA Unit := do
  let opts := clientOptions clock cfg .deferred (some cfg.host) cfg.receiverSource
    (some 4)
  let client ← connectOk e cfg addr opts "sb8.connect=failed"
  sendOutcomeSent client (markedMessage 801 "sb8-a" #[1, 2, 3, 4])
    "sb8.send-a=failed"
  sendOutcomeSent client (markedMessage 802 "sb8-b" #[5, 6, 7, 8])
    "sb8.send-b=failed"
  emit cfg "sb8.send-a=sent"
  emit cfg "sb8.send-b=sent"
  match ← capture (AmqpLeanIn.Client.drainReceiver client) with
  | .ok () => pure ()
  | .error _ => failAssert "sb8.drain-receiver=failed"
  emit cfg "sb8.drain-receiver=emitted"
  let d1 ← match ← timedReceiveDeferred clock 15000 client with
    | some (.ok d) => pure d
    | some (.error _) => failAssert "sb8.receive1=error"
    | none => failAssert "sb8.receive1=timeout"
  let d2 ← match ← timedReceiveDeferred clock 15000 client with
    | some (.ok d) => pure d
    | some (.error _) => failAssert "sb8.receive2=error"
    | none => failAssert "sb8.receive2=timeout"
  let tags := [markerOf d1.message, markerOf d2.message]
  require (tags.contains (some "sb8-a") && tags.contains (some "sb8-b"))
    "sb8.delivered-both=mismatch"
  acceptOk client d1 "sb8.accept1=failed"
  acceptOk client d2 "sb8.accept2=failed"
  match ← capture (AmqpLeanIn.Client.accounting client) with
  | .ok acct => do
      require (acct.receivedUnsettled.isEmpty)
        "sb8.accounting.received-unsettled=nonempty"
      require (acct.outstanding.isEmpty) "sb8.accounting.outstanding=nonempty"
      require (acct.settled.length >= 2) "sb8.accounting.settled=missing"
  | .error _ => failAssert "sb8.accounting=failed"
  emit cfg "sb8.received=2"
  emit cfg "sb8.accepted=2"
  emit cfg "sb8.accounting=settled"
  emit cfg "sb8.provider-limit=drain-available-settled"
  closeOk client "sb8.close=failed"

private def probeRefusal (e : Exec) (cfg : Config) (clock : Runtime.Clock)
    (addr : Std.Net.SocketAddress) (message : CMessage)
    (expectedCondition : String) (tag : String) : EA Unit := do
  let opts := clientOptions clock cfg .deferred (some cfg.host) cfg.receiverSource
  let client ← connectOk e cfg addr opts s!"{tag}.connect=failed"
  let result ← capture (AmqpLeanIn.Client.sendOutcome client message)
  let (kind, condition, description) : String × String × String :=
    match result with
    | .ok .sent => ("sent", "none", "none")
    | .ok .unknown => ("unknown", "none", "none")
    | .ok (.failed condition? description?) =>
        ("failed",
         sanitizeOneLine cfg (condition?.getD "none"),
         sanitizeProviderDescription cfg (description?.getD "none"))
    | .error err =>
        match err with
        | .protocol cond reasonClass _ =>
            ("error-detach", sanitizeOneLine cfg cond,
             sanitizeOneLine cfg reasonClass)
        | .transport _ => ("error-transport", "none", "none")
        | .closed => ("error-closed", "none", "none")
        | .authentication mechanism outcome =>
            ("error-authentication", sanitizeOneLine cfg mechanism,
             sanitizeOneLine cfg outcome)
        | .config => ("error-config", "none", "none")
  closeQuietly client
  match result with
  | .ok .sent => failAssert s!"{tag}=accepted"
  | .ok .unknown => failAssert s!"{tag}=unknown"
  | .ok (.failed condition? description?) =>
      match condition? with
      | some cond =>
          require (cond == expectedCondition) s!"{tag}.condition=mismatch"
          require (description?.isSome) s!"{tag}.description=absent"
          emit cfg s!"{tag}.classification={kind} condition={condition} description={description}"
      | none => failAssert s!"{tag}.condition=absent"
  | .error err =>
      match err with
      | .protocol cond _ _ =>
          require (cond == expectedCondition) s!"{tag}.condition=mismatch"
          emit cfg s!"{tag}.classification={kind} condition={condition} description={description}"
      | _ => failAssert s!"{tag}.classification=unexpected"

private def scenarioSB9A (e : Exec) (cfg : Config) (clock : Runtime.Clock)
    (addr : Std.Net.SocketAddress) : EA Unit := do
  probeRefusal e cfg clock addr binaryAppPropertyMessage
    "amqp:link:message-size-exceeded" "sb9a.binary-app-property"

private def scenarioSB9B (e : Exec) (cfg : Config) (clock : Runtime.Clock)
    (addr : Std.Net.SocketAddress) : EA Unit := do
  probeRefusal e cfg clock addr stringContentTypeMessage
    "amqp:invalid-field" "sb9b.string-content-type"

private def scenarioSB9C (e : Exec) (cfg : Config) (clock : Runtime.Clock)
    (addr : Std.Net.SocketAddress) : EA Unit := do
  probeRefusal e cfg clock addr stringContentEncodingMessage
    "amqp:invalid-field" "sb9c.string-content-encoding"

private def runStep (e : Exec) (cfg : Config) (clock : Runtime.Clock)
    (id : String) : EA Unit := do
  let addrs ←
    try LeanIn.Runtime.Io.resolveHost cfg.host cfg.port.toUInt16
    catch _ => failAssert "host=unresolved"
  let addr ← match addrs.toList with
    | address :: _ => pure address
    | [] => failAssert "host=unresolved"
  match id with
  | "SB1" => scenarioSB1 e cfg clock addr
  | "SB2" => scenarioSB2 e cfg clock addr
  | "SB3" => scenarioSB3 e cfg clock addr
  | "SB4" => scenarioSB4 e cfg clock addr
  | "SB5A" => scenarioSB5A e cfg clock addr
  | "SB5B" => scenarioSB5B e cfg clock addr
  | "SB6" => scenarioSB6 e cfg clock addr
  | "SB7A" => scenarioSB7A e cfg clock addr
  | "SB7B" => scenarioSB7B e cfg clock addr
  | "SB8" => scenarioSB8 e cfg clock addr
  | "SB9A" => scenarioSB9A e cfg clock addr
  | "SB9B" => scenarioSB9B e cfg clock addr
  | "SB9C" => scenarioSB9C e cfg clock addr
  | _ => failSetup "usage: ServiceBusSmoke SB1..SB9C"

/-! ## Owner-lane program runner -/

private def mkCtx (e : Exec) (tok : LeanIn.Task.Cancel) : LeanIn.Task.Ctx :=
  LeanIn.Task.Ctx.at tok
    (fun _ it => Runtime.sharedPush e it)
    (Runtime.sharedPush e)
    (fun n it => Sched.Executor.tryPushPinnedRaw e n (LeanIn.Task.Item.sendable it).val)
    (Sched.Executor.ownerToken e)
    ({} : LeanIn.Task.Local)
    0
    none
    (some (Sched.Executor.ownerStop e (Sched.Executor.workerId e 0)))
    (Runtime.ownerIdentities e)

private def awaitJoin {α : Type} (cell : LeanIn.Task.Join α) : LeanIn.Task.Async α :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady cell ctx k⟩

private def runProgramOn (e : Exec) (prog : EA Unit) : IO (Except IO.Error Unit) := do
  let tok ← LeanIn.Task.Cancel.new
  let resultCell ← Std.Mutex.new (none : Option (Except IO.Error Unit))
  let caller : LeanIn.Task.Async Unit := do
    let ctx := mkCtx e tok
    let cell ← LeanIn.Task.Join.new (α := Except IO.Error Unit)
    prog.step (fun r _ => do
      let _ ← LeanIn.Task.Join.resolveFirst? cell (Runtime.sharedPush e) r
      pure ()) ctx
    let r ← awaitJoin cell
    LeanIn.Task.Async.ofIO do
      resultCell.atomically do
        set (some r)
    LeanIn.Task.Async.ofIO (Sched.Executor.stop e)
    pure ()
  Runtime.runFresh e caller
  let r ← resultCell.atomically do pure (← get)
  pure (r.getD (.error (IO.userError "owner program produced no result")))

private def requireEnv (name : String) : IO String := do
  match ← IO.getEnv name with
  | some value => if value.isEmpty then throw (IO.userError s!"SETUP: {name}") else pure value
  | none => throw (IO.userError s!"SETUP: {name}")

private def renderAddresses (queue : String) : IO (String × String) := do
  let profile := SpecAMQP.Client.Profile.ServiceBus.serviceBus
  let address : Address := { segments := [queue] }
  match BrokerProfile.renderAddress profile address .target,
      BrokerProfile.renderAddress profile address .source with
  | .ok target, .ok source => pure (target, source)
  | _, _ => throw (IO.userError "ASSERT: sb1.render-address=failed")

end ServiceBusSmoke

open ServiceBusSmoke

public def main (args : List String) : IO UInt32 := do
  let id := match args with
    | [id] => id
    | _ => ""
  let status ←
    try
      if id.isEmpty then throw (IO.userError "SETUP: usage")
      let host ← requireEnv "SB_HOST"
      let portText ← requireEnv "SB_PORT"
      let port ← match portText.toNat? with
        | some value =>
            if value > 0 && value <= 65535 then pure value
            else throw (IO.userError "SETUP: SB_PORT")
        | none => throw (IO.userError "SETUP: SB_PORT")
      let queue ← requireEnv "SB_QUEUE"
      let (target, source) ← renderAddresses queue
      let policyName := ((← IO.getEnv "AMQP_LEANIN_POLICY_NAME").getD "")
      let policyKey := ((← IO.getEnv "AMQP_LEANIN_POLICY_KEY").getD "")
      let cfg : Config :=
        { host := host, port := port, queue := queue,
          senderTarget := target, receiverSource := source,
          dlqSource := queue ++ "/$deadletterqueue",
          policyName := policyName, policyKey := policyKey }
      let hooks ← Runtime.Hooks.new
      let clock := Runtime.Clock.live hooks
      let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
      match ← runProgramOn e (runStep e cfg clock id) with
      | .ok () =>
          IO.println s!"{id}: pass"
          pure (0 : UInt32)
      | .error err =>
          let msg := toString err
          if msg.startsWith "SETUP:" then
            IO.eprintln s!"{id}: {msg}"
            pure (2 : UInt32)
          else if msg.startsWith "ASSERT:" then
            IO.eprintln s!"{id}: {msg}"
            pure (1 : UInt32)
          else
            IO.eprintln s!"{id}: fail"
            pure (1 : UInt32)
    catch err =>
      let msg := toString err
      if msg.startsWith "SETUP:" then
        IO.eprintln s!"{id}: {msg}"
        pure (2 : UInt32)
      else if msg.startsWith "ASSERT:" then
        IO.eprintln s!"{id}: {msg}"
        pure (1 : UInt32)
      else
        IO.eprintln s!"{id}: fail"
        pure (1 : UInt32)
  try Runtime.Io.stop catch _ => pure ()
  pure status
