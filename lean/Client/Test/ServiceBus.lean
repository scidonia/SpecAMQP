import Client.Profile.ServiceBus
import Client.BrokerProfile
import Client.Message
import Generated.Oasis.Types

/-!
# The Service Bus address's role evidence

A downstream client of the public Service Bus profile builds a logical address and asks
the public `BrokerProfile.renderAddress` operation for the link's `target` and `source`
address. Each scenario is set up independently: it binds its own names, builds its own
address from those values, and compares the operation's complete
`Except ProfileError String` result with the exact value the address was built from, so a
near-miss rendering cannot pass.

The queue scenarios build a one-segment address whose sole segment is a queue name and
expect that name for either role. The topic target scenario builds a two-segment
`<topic>`/`<subscription>` address, as a sender does when it sends to a topic, and expects
the first segment, the topic's node name. The subscription source scenario builds that
same two-segment address, as a receiver does when it listens on a subscription, and
expects the subscription's node path, `<topic>/subscriptions/<subscription>`.

The scheduled-enqueue and partition-key scenarios carry a message annotation through the
profile and the public message codec: the downstream client asks the public
`BrokerProfile.annotate` operation for the annotations to send, builds the
message-annotations section from that answer, and round-trips it through `encodeMessage`
and `decodeMessage`. The section each scenario expects is built independently from its
own key and value, a timestamp for scheduled-enqueue and a string for partition-key, so an
annotation the profile drops, renames, or retypes cannot pass.

The delivery-count scenario carries a Header through the same public codec: the
downstream client builds a Header section whose fifth field is the AMQP `uint` delivery
count, round-trips it, and compares the complete decoded section list with a Header built
independently from its own delivery-count value, so a Header field that is lost, moved, or
retyped cannot pass.

Every scenario is evaluated and reported whether it passes or fails. Nothing here reads a
clock, a network, or a random source. Descriptors come from `Generated.Oasis.Types`,
never from a code written in this file.
-/

namespace SpecAMQP.Client.Test.ServiceBus

open SpecAMQP.Client
open SpecAMQP.Client.BrokerProfile
open SpecAMQP.Client.Profile.ServiceBus (serviceBus)
open SpecAMQP.Generated.Oasis (types)
open SpecAMQP.Spec.Codec (Value sameValue)

/-- One scenario's outcome, reported whether it passed or not. -/
structure Finding where
  label : String
  passed : Bool
  detail : String

/-- A rendered result, for a failure's detail. -/
def renderResult : Except ProfileError String → String
  | .ok rendered => s!"ok {repr rendered}"
  | .error reason => s!"error {repr reason.message}"

/-- Equality of two complete results: the response is the same constructor, and its
payloads are equal. An `.ok` never matches an `.error`, and a differing name or refusal
never matches. -/
def sameResult : Except ProfileError String → Except ProfileError String → Bool
  | .ok left, .ok right => left == right
  | .error left, .error right => left == right
  | _, _ => false

/-- The queue name the scenarios build their addresses from. -/
def queueName : String := "<queue>"

/-- One role's scenario: the downstream client builds an address whose sole segment is
the queue name and asks the public renderer for that role. The comparison binds the role
and the input segment to the complete result, so a result that names a different role or
a different entity fails. -/
def queueRoleFinding (label : String) (role : AddressRole) : Finding :=
  let address : Address := { segments := [queueName] }
  let expected : Except ProfileError String := .ok queueName
  let actual := BrokerProfile.renderAddress serviceBus address role
  { label := label,
    passed := sameResult actual expected,
    detail :=
      if sameResult actual expected then ""
      else s!"rendered {renderResult actual}, expected {renderResult expected}" }

/-- A queue's target address names the queue entity. -/
def targetScenarioFinding : Finding :=
  queueRoleFinding "Service Bus queue target address names the queue entity"
    AddressRole.target

/-- A queue's source address names the same queue entity, independently initialized. -/
def sourceScenarioFinding : Finding :=
  queueRoleFinding "Service Bus queue source address names the queue entity"
    AddressRole.source

/-- The topic name the two-segment scenarios build their addresses from. -/
def topicName : String := "<topic>"

/-- The subscription name the two-segment scenarios' second address segment is built
from. -/
def subscriptionName : String := "<subscription>"

/-- The topic target scenario: a downstream sender builds an address whose segments are
exactly the topic then the subscription and asks the public renderer for the link's
target. The comparison binds the two-segment input and the `.target` role to the complete
result, so a result naming anything but that same topic entity fails. -/
def topicTargetScenarioFinding : Finding :=
  let address : Address := { segments := [topicName, subscriptionName] }
  let expected : Except ProfileError String := .ok topicName
  let actual := BrokerProfile.renderAddress serviceBus address AddressRole.target
  { label := "Service Bus topic target address names the topic entity",
    passed := sameResult actual expected,
    detail :=
      if sameResult actual expected then ""
      else s!"rendered {renderResult actual}, expected {renderResult expected}" }

/-- The subscription source scenario: a downstream receiver builds an address whose
segments are exactly the topic then the subscription and asks the public renderer for the
link's source. The comparison binds the two-segment input and the `.source` role to the
complete subscription node path, so a result naming only the topic, the subscription
alone, or a different topic fails. -/
def subscriptionSourceScenarioFinding : Finding :=
  let address : Address := { segments := [topicName, subscriptionName] }
  let expected : Except ProfileError String :=
    .ok (topicName ++ "/subscriptions/" ++ subscriptionName)
  let actual := BrokerProfile.renderAddress serviceBus address AddressRole.source
  { label := "Service Bus subscription source address names the subscription node",
    passed := sameResult actual expected,
    detail :=
      if sameResult actual expected then ""
      else s!"rendered {renderResult actual}, expected {renderResult expected}" }

/-- The descriptor code the declared surface gives a type, by type name. -/
def descriptorCodeOf (name : String) : Except String Nat :=
  match types.find? (fun entry => entry.name == name) with
  | none => .error s!"the declared surface has no type named {name}"
  | some decl =>
    match decl.descriptor with
    | none => .error s!"the declared surface gives {name} no descriptor"
    | some descriptor => .ok descriptor.code

/-- A section: the declared descriptor of a section type, then the body. -/
def sectionOf (name : String) (body : Value) : Except String Value :=
  match descriptorCodeOf name with
  | .error message => .error message
  | .ok code => .ok (.described (.ulong code) body)

/-- The annotation key the scheduled-enqueue scenario supplies and expects. -/
def scheduledEnqueueKey : String := "x-opt-scheduled-enqueue-time"

/-- The fixed synthetic timestamp the scheduled-enqueue scenario supplies and expects. -/
def scheduledEnqueueTimestamp : Int := 1700000000123

/-- The scheduled-enqueue scenario: the downstream client supplies one annotation to the
public `BrokerProfile.annotate` operation, builds the actual message-annotations section
from what the profile returned, and round-trips it through the public `encodeMessage` and
`decodeMessage`. The expected section is built independently from the same key and fixed
timestamp, so the complete-list comparison binds the symbol key to that timestamp through
both the profile and the codec; a dropped, renamed, mistyped, or changed annotation cannot
pass. -/
def scheduledEnqueueScenarioFinding : Finding :=
  let label := "Service Bus scheduled enqueue annotation survives the message round trip"
  let supplied : Annotation :=
    { key := scheduledEnqueueKey, value := .timestamp scheduledEnqueueTimestamp }
  let annotated := BrokerProfile.annotate serviceBus [supplied]
  let actualBody : Value :=
    .map (annotated.map (fun annotation => (.symbol annotation.key, annotation.value)))
  let expectedBody : Value :=
    .map [(.symbol scheduledEnqueueKey, .timestamp scheduledEnqueueTimestamp)]
  match sectionOf "message-annotations" actualBody,
      sectionOf "message-annotations" expectedBody with
  | .ok actualSection, .ok expectedSection' =>
    match encodeMessage ⟨[actualSection]⟩ with
    | .error reason =>
      { label := label, passed := false, detail := s!"encoding refused: {reason.message}" }
    | .ok octets =>
      match decodeMessage octets with
      | .error reason =>
        { label := label, passed := false, detail := s!"decoding refused: {reason.message}" }
      | .ok message =>
        let expected := [expectedSection']
        let passed := sameValue (.list message.sections) (.list expected)
        { label := label,
          passed := passed,
          detail :=
            if passed then ""
            else s!"decoded {repr message.sections}, expected {repr expected}" }
  | .error message, _ =>
    { label := label, passed := false,
      detail := s!"no actual message-annotations section: {message}" }
  | _, .error message =>
    { label := label, passed := false,
      detail := s!"no expected message-annotations section: {message}" }

/-- The annotation key the partition-key scenario supplies and expects. -/
def partitionKeyAnnotationKey : String := "x-opt-partition-key"

/-- The fixed partition key the partition-key scenario supplies and expects as a string
value. -/
def partitionKeyValue : String := "<partition-key>"

/-- The partition-key scenario: the downstream client supplies one annotation with the
partition-key symbol key and a string value to the public `BrokerProfile.annotate`
operation, builds the actual message-annotations section from what the profile returned,
and round-trips it through the public `encodeMessage` and `decodeMessage`. The expected
section is built independently from the literal key and the same fixed value, so the
complete-list comparison binds that symbol key to a string value through both the profile
and the codec; a dropped, renamed, or retyped annotation cannot pass. -/
def partitionKeyScenarioFinding : Finding :=
  let label := "Service Bus partition key annotation survives the message round trip"
  let supplied : Annotation :=
    { key := partitionKeyAnnotationKey, value := .string partitionKeyValue }
  let annotated := BrokerProfile.annotate serviceBus [supplied]
  let actualBody : Value :=
    .map (annotated.map (fun annotation => (.symbol annotation.key, annotation.value)))
  let expectedBody : Value :=
    .map [(.symbol partitionKeyAnnotationKey, .string partitionKeyValue)]
  match sectionOf "message-annotations" actualBody,
      sectionOf "message-annotations" expectedBody with
  | .ok actualSection, .ok expectedSection' =>
    match encodeMessage ⟨[actualSection]⟩ with
    | .error reason =>
      { label := label, passed := false, detail := s!"encoding refused: {reason.message}" }
    | .ok octets =>
      match decodeMessage octets with
      | .error reason =>
        { label := label, passed := false, detail := s!"decoding refused: {reason.message}" }
      | .ok message =>
        let expected := [expectedSection']
        let passed := sameValue (.list message.sections) (.list expected)
        { label := label,
          passed := passed,
          detail :=
            if passed then ""
            else s!"decoded {repr message.sections}, expected {repr expected}" }
  | .error message, _ =>
    { label := label, passed := false,
      detail := s!"no actual message-annotations section: {message}" }
  | _, .error message =>
    { label := label, passed := false,
      detail := s!"no expected message-annotations section: {message}" }

/-- The fixed delivery count the Header scenario supplies as an AMQP `uint`. -/
def deliveryCount : Nat := 7

/-- The delivery count the Header scenario expects, independently initialized. -/
def expectedDeliveryCount : Nat := 7

/-- The Header delivery-count scenario: the downstream client builds a message whose only
section is a Header (`0x70`) whose fifth field is the AMQP `uint` delivery count, and
round-trips it through the public `encodeMessage` and `decodeMessage`. The expected Header
is built independently from its own delivery-count value, so the complete-section
comparison binds that fifth field to the `uint` value through the codec; a Header that
loses, moves, or retypes the field cannot pass. The value is a Header field, not an
annotation: no `x-opt-delivery-count` key is involved. -/
def deliveryCountScenarioFinding : Finding :=
  let label := "Service Bus Header delivery count survives the message round trip"
  let actualBody : Value :=
    .list [.boolean true, .ubyte 7, .uint 30000, .boolean false, .uint deliveryCount]
  let expectedBody : Value :=
    .list [.boolean true, .ubyte 7, .uint 30000, .boolean false,
      .uint expectedDeliveryCount]
  match sectionOf "header" actualBody, sectionOf "header" expectedBody with
  | .ok actualSection, .ok expectedSection' =>
    match encodeMessage ⟨[actualSection]⟩ with
    | .error reason =>
      { label := label, passed := false, detail := s!"encoding refused: {reason.message}" }
    | .ok octets =>
      match decodeMessage octets with
      | .error reason =>
        { label := label, passed := false, detail := s!"decoding refused: {reason.message}" }
      | .ok message =>
        let expected := [expectedSection']
        let passed := sameValue (.list message.sections) (.list expected)
        { label := label,
          passed := passed,
          detail :=
            if passed then ""
            else s!"decoded {repr message.sections}, expected {repr expected}" }
  | .error message, _ =>
    { label := label, passed := false,
      detail := s!"no actual header section: {message}" }
  | _, .error message =>
    { label := label, passed := false,
      detail := s!"no expected header section: {message}" }

/-- A mechanism a server offers, by the name its frame carries. -/
def mechanism (name : String) : Mechanism := { name := name }

/-- The selection the profile makes when it can use `PLAIN`. -/
def plainAuthentication : Authentication := .sasl (mechanism "PLAIN")

/-- One selectAuthentication case: the offered mechanism list and the exact
expected answer. -/
structure AuthenticationCase where
  label : String
  offered : List Mechanism
  expected : Authentication

/-- The offered lists bind the exact `Authentication` result: exact `PLAIN`
at any position selects `.sasl` with the `PLAIN` mechanism; every absent,
differently cased, longer, or non-PLAIN offer selects `.none`. -/
def authenticationCases : List AuthenticationCase := [
  { label := "exact PLAIN offered alone",
    offered := [mechanism "PLAIN"],
    expected := plainAuthentication },
  { label := "exact PLAIN offered after ANONYMOUS",
    offered := [mechanism "ANONYMOUS", mechanism "PLAIN"],
    expected := plainAuthentication },
  { label := "Service Bus offered list MSSBCBS PLAIN ANONYMOUS EXTERNAL",
    offered := [mechanism "MSSBCBS", mechanism "PLAIN",
      mechanism "ANONYMOUS", mechanism "EXTERNAL"],
    expected := plainAuthentication },
  { label := "no mechanisms offered",
    offered := [], expected := .none },
  { label := "only MSSBCBS offered",
    offered := [mechanism "MSSBCBS"], expected := .none },
  { label := "only ANONYMOUS and EXTERNAL offered",
    offered := [mechanism "ANONYMOUS", mechanism "EXTERNAL"], expected := .none },
  { label := "only lowercase plain offered",
    offered := [mechanism "plain"], expected := .none },
  { label := "only PLAIN-ish longer symbol offered",
    offered := [mechanism "PLAINX"], expected := .none }
]

def authenticationFindings : List Finding :=
  authenticationCases.map fun authenticationCase =>
    let actual := BrokerProfile.selectAuthentication serviceBus authenticationCase.offered
    { label := s!"authentication: {authenticationCase.label}",
      passed := actual == authenticationCase.expected,
      detail :=
        s!"selected {repr actual}, expected {repr authenticationCase.expected}" }

def report (findings : List Finding) : IO UInt32 := do
  for finding in findings do
    if finding.passed then IO.println s!"ok   {finding.label}"
    else IO.println s!"FAIL {finding.label}: {finding.detail}"
  let failures := findings.filter (fun finding => !finding.passed)
  if failures.isEmpty then
    IO.println s!"service bus addresses: {findings.length} check(s) passed"
    return 0
  else
    IO.println s!"service bus addresses: {failures.length} of {findings.length} \
      check(s) failed"
    IO.Process.exit 1

def main : IO UInt32 :=
  report
    ([ targetScenarioFinding,
       sourceScenarioFinding,
       topicTargetScenarioFinding,
       subscriptionSourceScenarioFinding,
       scheduledEnqueueScenarioFinding,
       partitionKeyScenarioFinding,
       deliveryCountScenarioFinding ] ++ authenticationFindings)

end SpecAMQP.Client.Test.ServiceBus

/-- The module's entry point: `lean --run` looks for a root `main`. -/
def main : IO UInt32 := SpecAMQP.Client.Test.ServiceBus.main
