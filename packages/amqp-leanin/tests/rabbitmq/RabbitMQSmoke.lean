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
import Client.Profile.RabbitMQ
import Generated.Oasis.Types
import Spec.Codec

/-!
# RabbitMQ live-smoke driver

Compiled caller for the off-gate RabbitMQ live smoke. The single command-line
argument selects one scenario, `RMQ1` through `RMQ5`. Exit status 0 means the
scenario's own assertions hold, 1 means one of its assertions failed, and 2
means a setup failure before or around the scenario.

Every scenario drives the public `AmqpLeanIn.Client` and `AmqpLeanIn.Auth`
boundary against the configured local RabbitMQ TLS listener, addressing the
scratch vhost through `open.hostname = "vhost:<name>"` and the queue through
the RabbitMQ profile's `/queues/<queue>` rendering. Runtime configuration comes
from the untracked environment; the driver never prints environment values.
The fixed message and its parsed checks use the raw `SpecAMQP.Client.Message`
accessors rather than token matches on rendered text. No assertion reads
elapsed host time; the harness clock supplies the client's clock and no
timeout or stop deadline is configured.
-/

open LeanIn
open AmqpLeanIn
open SpecAMQP.Spec.Codec (Value)
open SpecAMQP.Client (sectionByDescriptor? sectionField? headerDeliveryCount?
  headerFirstAcquirer? propertiesField? applicationProperty? annotation?)

namespace RabbitMQSmoke

private abbrev Exec := LeanIn.Sched.Executor LeanIn.Task.Item 256

private abbrev ClientHandle := AmqpLeanIn.Client.Client
private abbrev ClientError := AmqpLeanIn.Client.Error
private abbrev COptions := AmqpLeanIn.Client.Options
private abbrev CMessage := AmqpLeanIn.Client.Message
private abbrev CDelivery := AmqpLeanIn.Client.Delivery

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

private def note (line : String) : EA Unit :=
  ioA (IO.println line)

private def envRequired (name : String) : EA String := do
  match ← ioA (IO.getEnv name) with
  | some value =>
      if value.isEmpty then failSetup s!"environment variable {name} is empty"
      else pure value
  | none => failSetup s!"environment variable {name} is unset"

private structure Config where
  port : Nat
  caFile : String
  vhost : String
  queue : String
  dlq : String

private def readConfig : EA Config := do
  let portText ← envRequired "RABBITMQ_SMOKE_PORT"
  let port ← match portText.toNat? with
    | some n => if 1 ≤ n && n ≤ 65535 then pure n else failSetup "RABBITMQ_SMOKE_PORT is outside the port range"
    | none => failSetup "RABBITMQ_SMOKE_PORT is not a number"
  let caFile ← envRequired "RABBITMQ_SMOKE_CA"
  let vhost ← envRequired "RABBITMQ_SMOKE_VHOST"
  let queue ← envRequired "RABBITMQ_SMOKE_QUEUE"
  let dlq ← envRequired "RABBITMQ_SMOKE_DLQ"
  pure { port := port, caFile := caFile, vhost := vhost, queue := queue, dlq := dlq }

private def expectOk {α : Type} (res : Except ClientError α)
    (what : String) : EA α :=
  match res with
  | .ok value => pure value
  | .error err => failAssert s!"{what} returned {repr err}"

private def expectConnected (res : Except ClientError ClientHandle)
    (what : String) : EA ClientHandle :=
  match res with
  | .ok client => pure client
  | .error err => failSetup s!"{what} failed: {repr err}"

/-! ## Fixed synthetic message and field assertions -/

private def fixedPayload (size mul add : Nat) : Array UInt8 :=
  Id.run do
    let mut arr : Array UInt8 := Array.emptyWithCapacity size
    for i in [0:size] do
      arr := arr.push (UInt8.ofNat ((i * mul + add) % 256))
    return arr

private def smokePayload : Array UInt8 := fixedPayload 29 17 5

private def descriptorCode (typeName : String) : Nat :=
  match SpecAMQP.Generated.Oasis.descriptorOf typeName with
  | some descriptor => descriptor.domain * 2 ^ 32 + descriptor.code
  | none => 0

private def messageSection (typeName : String) (body : Value) : Value :=
  .described (.ulong (descriptorCode typeName)) body

private def smokeHeader : Value :=
  .list [.boolean true, .ubyte 5, .uint 60000]

private def smokeMessageAnnotations : Value :=
  .map [(.symbol "x-smoke-marker", .string "synthetic-marker")]

private def smokeProperties : Value :=
  .list [
    .ulong 4242,
    .null,
    .string "smoke-q",
    .string "rabbitmq smoke",
    .null,
    .binary #[0xCA, 0xFE, 0xBA, 0xBE],
    .symbol "application/smoke",
    .symbol "identity",
    .null,
    .timestamp 1700000000000,
    .string "smoke-group",
    .null,
    .string "smoke-reply-group"
  ]

private def smokeApplicationProperties : Value :=
  .map [
    (.string "text", .string "value"),
    (.string "uint", .uint 7),
    (.string "ulong", .ulong 9),
    (.string "flag", .boolean true),
    (.string "bytes", .binary #[2, 4, 6])
  ]

private def smokeMessage : CMessage :=
  { sections := [
      messageSection "header" smokeHeader,
      messageSection "message-annotations" smokeMessageAnnotations,
      messageSection "properties" smokeProperties,
      messageSection "application-properties" smokeApplicationProperties,
      messageSection "data" (.binary smokePayload)
    ] }

private def requireValue (actual : Option Value) (expected : Value)
    (what : String) : EA Unit :=
  match actual with
  | some value =>
      require (value == expected)
        s!"{what} is {repr value}, expected {repr expected}"
  | none => failAssert s!"{what} is absent, expected {repr expected}"

private def requireHeaderField (message : CMessage) (name : String)
    (expected : Value) (label : String) : EA Unit :=
  requireValue (sectionField? message "header" name) expected
    s!"{label} header {name}"

private def requireHeaderCounters (message : CMessage)
    (expectedCount : Nat) (firstAcquirer : Bool) (label : String) :
    EA Unit := do
  requireValue (headerDeliveryCount? message) (.uint expectedCount)
    s!"{label} header delivery-count"
  requireValue (headerFirstAcquirer? message) (.boolean firstAcquirer)
    s!"{label} header first-acquirer"

private def requireDataBody (message : CMessage) (what : String) : EA Unit :=
  match sectionByDescriptor? message "data" with
  | some (.described _ (.binary payload)) =>
      require (payload == smokePayload)
        s!"{what} data body differs from the fixed {smokePayload.size}-byte payload"
  | some other =>
      failAssert s!"{what} data section is {repr other}, expected a binary body"
  | none => failAssert s!"{what} has no data section"

private def requireMessageFidelity (message : CMessage) (label : String) :
    EA Unit := do
  requireValue (propertiesField? message "message-id") (.ulong 4242)
    s!"{label} properties message-id"
  requireValue (propertiesField? message "to") (.string "smoke-q")
    s!"{label} properties to"
  requireValue (propertiesField? message "subject") (.string "rabbitmq smoke")
    s!"{label} properties subject"
  requireValue (propertiesField? message "correlation-id")
    (.binary #[0xCA, 0xFE, 0xBA, 0xBE]) s!"{label} properties correlation-id"
  requireValue (propertiesField? message "content-type")
    (.symbol "application/smoke") s!"{label} properties content-type"
  requireValue (propertiesField? message "content-encoding")
    (.symbol "identity") s!"{label} properties content-encoding"
  requireValue (propertiesField? message "creation-time")
    (.timestamp 1700000000000) s!"{label} properties creation-time"
  requireValue (propertiesField? message "group-id") (.string "smoke-group")
    s!"{label} properties group-id"
  requireValue (propertiesField? message "reply-to-group-id")
    (.string "smoke-reply-group") s!"{label} properties reply-to-group-id"
  requireValue (applicationProperty? message "text") (.string "value")
    s!"{label} application-property text"
  requireValue (applicationProperty? message "uint") (.uint 7)
    s!"{label} application-property uint"
  requireValue (applicationProperty? message "ulong") (.ulong 9)
    s!"{label} application-property ulong"
  requireValue (applicationProperty? message "flag") (.boolean true)
    s!"{label} application-property flag"
  requireValue (applicationProperty? message "bytes") (.binary #[2, 4, 6])
    s!"{label} application-property bytes"
  requireValue (annotation? message .message (.symbol "x-smoke-marker"))
    (.string "synthetic-marker") s!"{label} message-annotation marker"
  requireDataBody message label

private def requireQueueHeader (message : CMessage) (label : String) : EA Unit := do
  requireHeaderField message "durable" (.boolean true) label
  requireHeaderField message "priority" (.ubyte 5) label
  requireHeaderField message "ttl" (.uint 60000) label

/-! ## DLQ death annotations and absence scan -/

private def mapEntry? (value : Value) (name : String) : Option Value :=
  match value with
  | .map pairs =>
      (pairs.find? fun (key, _) =>
        key == .string name || key == .symbol name).map Prod.snd
  | _ => none

private def isRejectedValue : Value → Bool
  | .string "rejected" => true
  | .symbol "rejected" => true
  | _ => false

private def deathArrayRecords (value : Value) (queue : String) : Bool :=
  match value with
  | .array _ items =>
      items.any fun item =>
        match mapEntry? item "reason", mapEntry? item "queue" with
        | some reason, some q =>
            isRejectedValue reason &&
              (q == .string queue || q == .symbol queue)
        | _, _ => false
  | _ => false

private partial def valueMentionsString (needle : String) (value : Value) : Bool :=
  match value with
  | .string text => text == needle
  | .symbol text => text == needle
  | .list items => items.any (fun item => valueMentionsString needle item)
  | .map pairs => pairs.any fun (key, item) =>
      valueMentionsString needle key || valueMentionsString needle item
  | .array _ items => items.any (fun item => valueMentionsString needle item)
  | .described descriptor item =>
      valueMentionsString needle descriptor || valueMentionsString needle item
  | _ => false

private def messageMentionsString (message : CMessage) (needle : String) : Bool :=
  message.sections.any (fun sec => valueMentionsString needle sec)

/-! ## Client helpers -/

private def rabbitProfile : SpecAMQP.Client.Profile.RabbitMQ.Profile := {}

private def renderQueueAddress (role : SpecAMQP.Client.BrokerProfile.AddressRole)
    (queue : String) : EA String := do
  let address : SpecAMQP.Client.BrokerProfile.Address := { segments := ["queues", queue] }
  match SpecAMQP.Client.BrokerProfile.BrokerProfile.renderAddress
      rabbitProfile address role with
  | .ok rendered => pure rendered
  | .error err => failSetup s!"RabbitMQ address render failed: {err.message}"

private def newClock : EA Runtime.Clock :=
  ioA (do
    let hc ← Runtime.HarnessClock.new
    pure (Runtime.HarnessClock.clock hc))

private def connectClient (e : Exec) (cfg : Config) (clock : Runtime.Clock)
    (senderQueue receiverQueue : String) (what : String) : EA ClientHandle := do
  let senderTarget ← renderQueueAddress .target senderQueue
  let receiverSource ← renderQueueAddress .source receiverQueue
  let opts : COptions :=
    { clock := clock
      caFile := some cfg.caFile
      receiveMode := .deferred
      epoch := 1
      sasl := some AmqpLeanIn.Auth.handler
      openHostname := some ("vhost:" ++ cfg.vhost)
      senderTarget := some senderTarget
      receiverSource := some receiverSource }
  let res ← capture
    (AmqpLeanIn.Client.connect e (Runtime.loopback cfg.port.toUInt16)
      "localhost" opts)
  expectConnected res what

private def sendOutcomeSent (client : ClientHandle) (message : CMessage)
    (what : String) : EA Unit := do
  match ← capture (AmqpLeanIn.Client.sendOutcome client message) with
  | .ok .sent => pure ()
  | .ok other =>
      failAssert s!"{what} sendOutcome returned {repr other}, expected sent"
  | .error err => failAssert s!"{what} sendOutcome returned error {repr err}"

private def receiveDeferredOk (client : ClientHandle) (what : String) :
    EA CDelivery := do
  match ← capture (AmqpLeanIn.Client.receiveDeferred client) with
  | .ok delivery => pure delivery
  | .error err => failAssert s!"{what} receiveDeferred returned error {repr err}"

private def acceptOk (client : ClientHandle) (delivery : CDelivery)
    (what : String) : EA Unit := do
  match ← capture (AmqpLeanIn.Client.accept client delivery) with
  | .ok () => pure ()
  | .error err => failAssert s!"{what} accept returned error {repr err}"

private def releaseOk (client : ClientHandle) (delivery : CDelivery)
    (what : String) : EA Unit := do
  match ← capture (AmqpLeanIn.Client.release client delivery) with
  | .ok () => pure ()
  | .error err => failAssert s!"{what} release returned error {repr err}"

private def rejectWithErrorOk (client : ClientHandle) (delivery : CDelivery)
    (condition description what : String) : EA Unit := do
  match ← capture (AmqpLeanIn.Client.rejectWithError client delivery condition description) with
  | .ok () => pure ()
  | .error err => failAssert s!"{what} rejectWithError returned error {repr err}"

private def closeOk (client : ClientHandle) (what : String) : EA Unit := do
  match ← capture (AmqpLeanIn.Client.close client) with
  | .ok _ => pure ()
  | .error err => failAssert s!"{what} close returned error {repr err}"

/-! ## Scenarios -/

private def rejectCondition : String := "synthetic:rabbitmq-reject"
private def rejectDescription : String := "synthetic rabbitmq rejection description"

private def scenarioRMQ1 (e : Exec) (cfg : Config) : EA Unit := do
  let clock ← newClock
  let client ← connectClient e cfg clock cfg.queue cfg.queue "RMQ1 connect"
  let target ← renderQueueAddress .target cfg.queue
  let source ← renderQueueAddress .source cfg.queue
  note s!"RMQ1: open-hostname=vhost:{cfg.vhost} sender-target={target} receiver-source={source}"
  sendOutcomeSent client smokeMessage "RMQ1"
  note "RMQ1: sendOutcome=sent"
  let delivery ← receiveDeferredOk client "RMQ1"
  let message := delivery.message
  requireQueueHeader message "RMQ1"
  requireHeaderCounters message 0 true "RMQ1"
  requireMessageFidelity message "RMQ1"
  note "RMQ1: header durable=true priority=5 ttl=60000 delivery-count=0 first-acquirer=true"
  note "RMQ1: properties content-type=symbol:application/smoke content-encoding=symbol:identity message-id=ulong:4242 correlation-id=binary:cafebabe"
  note "RMQ1: application-properties text/uint/ulong/flag/bytes preserved"
  note "RMQ1: message-annotation x-smoke-marker preserved"
  note s!"RMQ1: data-bytes={smokePayload.size}"
  acceptOk client delivery "RMQ1"
  note "RMQ1: accept=ok"
  closeOk client "RMQ1"
  note "RMQ1: close=ok"

private def scenarioRMQ2 (e : Exec) (cfg : Config) : EA Unit := do
  let clock ← newClock
  let client ← connectClient e cfg clock cfg.queue cfg.queue "RMQ2 connect"
  sendOutcomeSent client smokeMessage "RMQ2"
  let firstDelivery ← receiveDeferredOk client "RMQ2 first"
  requireQueueHeader firstDelivery.message "RMQ2 first"
  requireHeaderCounters firstDelivery.message 0 true "RMQ2 first"
  requireMessageFidelity firstDelivery.message "RMQ2 first"
  releaseOk client firstDelivery "RMQ2"
  note "RMQ2: release=ok"
  let secondDelivery ← receiveDeferredOk client "RMQ2 redelivery"
  requireQueueHeader secondDelivery.message "RMQ2 redelivery"
  requireHeaderCounters secondDelivery.message 0 false "RMQ2 redelivery"
  requireMessageFidelity secondDelivery.message "RMQ2 redelivery"
  note "RMQ2: redelivery delivery-count=0 first-acquirer=false same body and properties"
  acceptOk client secondDelivery "RMQ2"
  note "RMQ2: accept=ok"
  closeOk client "RMQ2"
  note "RMQ2: close=ok"

private def scenarioRMQ3 (e : Exec) (cfg : Config) : EA Unit := do
  let clock ← newClock
  let client ← connectClient e cfg clock cfg.queue cfg.queue "RMQ3 connect"
  sendOutcomeSent client smokeMessage "RMQ3"
  let delivery ← receiveDeferredOk client "RMQ3"
  rejectWithErrorOk client delivery rejectCondition rejectDescription "RMQ3"
  note s!"RMQ3: rejectWithError condition={rejectCondition} description-present=true"
  closeOk client "RMQ3"
  let dlqClient ← connectClient e cfg clock cfg.queue cfg.dlq "RMQ3 dlq connect"
  let dlqDelivery ← receiveDeferredOk dlqClient "RMQ3 dlq"
  let dlqMessage := dlqDelivery.message
  requireMessageFidelity dlqMessage "RMQ3 dlq"
  match annotation? dlqMessage .message (.symbol "x-last-death-reason") with
  | some reason =>
      require (isRejectedValue reason)
        s!"RMQ3 dlq x-last-death-reason is {repr reason}, expected rejected"
  | none => failAssert "RMQ3 dlq x-last-death-reason is absent"
  match annotation? dlqMessage .message (.symbol "x-last-death-queue") with
  | some queueValue =>
      require (queueValue == .string cfg.queue)
        s!"RMQ3 dlq x-last-death-queue is {repr queueValue}, expected {cfg.queue}"
  | none => failAssert "RMQ3 dlq x-last-death-queue is absent"
  match annotation? dlqMessage .message (.symbol "x-opt-deaths") with
  | some deaths =>
      require (deathArrayRecords deaths cfg.queue)
        s!"RMQ3 dlq x-opt-deaths does not record reason rejected for queue {cfg.queue}: {repr deaths}"
  | none => failAssert "RMQ3 dlq x-opt-deaths is absent"
  require (!messageMentionsString dlqMessage rejectCondition)
    "RMQ3 dlq message carries the supplied error condition"
  require (!messageMentionsString dlqMessage rejectDescription)
    "RMQ3 dlq message carries the supplied error description"
  note "RMQ3: dlq body and properties preserved"
  note "RMQ3: x-last-death-reason=rejected x-opt-deaths-reason=rejected"
  note "RMQ3: supplied-condition-present=false supplied-description-present=false"
  releaseOk dlqClient dlqDelivery "RMQ3 dlq"
  note "RMQ3: dlq release=ok (for independent observer)"
  closeOk dlqClient "RMQ3 dlq"
  note "RMQ3: close=ok"

private def scenarioRMQ4 (e : Exec) (cfg : Config) : EA Unit := do
  let clock ← newClock
  let firstClient ← connectClient e cfg clock cfg.queue cfg.queue "RMQ4 first connect"
  sendOutcomeSent firstClient smokeMessage "RMQ4"
  let delivery ← receiveDeferredOk firstClient "RMQ4"
  requireMessageFidelity delivery.message "RMQ4"
  note "RMQ4: unsettled delivery received then connection closed"
  closeOk firstClient "RMQ4 first"
  let secondClient ← connectClient e cfg clock cfg.queue cfg.queue "RMQ4 reconnect"
  let redelivery ← receiveDeferredOk secondClient "RMQ4 redelivery"
  requireQueueHeader redelivery.message "RMQ4 redelivery"
  requireHeaderCounters redelivery.message 1 false "RMQ4 redelivery"
  requireMessageFidelity redelivery.message "RMQ4 redelivery"
  note "RMQ4: redelivery delivery-count=1 first-acquirer=false same body and properties"
  acceptOk secondClient redelivery "RMQ4"
  note "RMQ4: accept=ok"
  closeOk secondClient "RMQ4"
  note "RMQ4: close=ok"

private def scenarioRMQ5 (e : Exec) (cfg : Config) : EA Unit := do
  let clock ← newClock
  let client ← connectClient e cfg clock cfg.queue cfg.queue "RMQ5 connect"
  sendOutcomeSent client smokeMessage "RMQ5"
  note "RMQ5: sendOutcome=sent"
  match ← capture (AmqpLeanIn.Client.drainReceiver client) with
  | .ok () => pure ()
  | .error err => failAssert s!"RMQ5 drainReceiver returned error {repr err}"
  note "RMQ5: drainReceiver=ok"
  let delivery ← receiveDeferredOk client "RMQ5"
  requireMessageFidelity delivery.message "RMQ5"
  acceptOk client delivery "RMQ5"
  note "RMQ5: accept=ok"
  let accounting ← match ← capture (AmqpLeanIn.Client.drain client) with
    | .ok ledger => pure ledger
    | .error err => failAssert s!"RMQ5 drain returned error {repr err}"
  require (accounting.outstanding.isEmpty)
    s!"RMQ5 drain accounting has {accounting.outstanding.length} outstanding delivery/deliveries"
  require (accounting.receivedUnsettled.isEmpty)
    s!"RMQ5 drain accounting has {accounting.receivedUnsettled.length} received-unsettled delivery/deliveries"
  note s!"RMQ5: drain accounting settled={accounting.settled.length} outstanding=0 received-unsettled=0"
  match ← capture (AmqpLeanIn.Client.sendOutcome client smokeMessage) with
  | .ok outcome =>
      failAssert s!"RMQ5 send after drain returned {repr outcome}, expected Error.closed"
  | .error .closed => pure ()
  | .error err =>
      failAssert s!"RMQ5 send after drain returned error {repr err}, expected Error.closed"
  note "RMQ5: send-after-drain=Error.closed"
  match ← capture (AmqpLeanIn.Client.close client) with
  | .ok _ => pure ()
  | .error .closed => pure ()
  | .error err => failAssert s!"RMQ5 close returned error {repr err}"
  note "RMQ5: close=ok"

/-! ## Executor episode helpers -/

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

private def runScenario (_id : String) (scenario : Exec → Config → EA Unit) : IO Unit := do
  let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
  match ← runProgramOn e (do
      let cfg ← readConfig
      scenario e cfg) with
  | .ok () => pure ()
  | .error err => throw err

end RabbitMQSmoke

open RabbitMQSmoke

public def main (args : List String) : IO UInt32 := do
  let id := match args with
    | [id] => id
    | _ => ""
  let runOne (id : String) : IO Unit :=
    match id with
    | "RMQ1" => runScenario "RMQ1" scenarioRMQ1
    | "RMQ2" => runScenario "RMQ2" scenarioRMQ2
    | "RMQ3" => runScenario "RMQ3" scenarioRMQ3
    | "RMQ4" => runScenario "RMQ4" scenarioRMQ4
    | "RMQ5" => runScenario "RMQ5" scenarioRMQ5
    | _ => throw (IO.userError s!"SETUP: unknown scenario '{id}'")
  let status ←
    try
      if id.isEmpty then
        throw (IO.userError "SETUP: usage: amqp-leanin-rabbitmq-smoke RMQ1|RMQ2|RMQ3|RMQ4|RMQ5")
      runOne id
      IO.println s!"{id}: pass"
      pure (0 : UInt32)
    catch e =>
      let msg := toString e
      IO.eprintln s!"{id}: {msg}"
      if msg.startsWith "ASSERT:" then pure (1 : UInt32)
      else pure (2 : UInt32)
  try Runtime.Io.stop catch _ => pure ()
  pure status
