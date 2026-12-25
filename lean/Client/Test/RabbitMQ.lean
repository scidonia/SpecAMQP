import Client.Profile.RabbitMQ

/-!
# The RabbitMQ profile's mapping evidence

`main` sends the values a client engine holds through the public broker-profile methods
of the RabbitMQ profile and reports one finding per promised mapping:

* target and source queue routes, the two target exchange routes, percent-encoding of a
  raw name, and the refusal of an exchange source;
* selection of exactly `PLAIN` from a server's offered SASL mechanisms;
* identity of every `Outcome`, both `modified` flags included;
* preservation of a caller's annotation list, in order, with no broker-owned annotation
  added;
* the declared capabilities, read through `supports`.

Each group ends with an aggregate finding over its cases, so a mismatch both localizes
to the case and fails the group. Every value is local. Nothing here opens a socket,
reads a credential, consults a clock, uses a random source, or touches a file.
-/

namespace SpecAMQP.Client.Test

open SpecAMQP.Client.BrokerProfile
open SpecAMQP.Client.Profile.RabbitMQ
open SpecAMQP.Spec.Codec (Value sameValue)

/-- One check's outcome, reported whether it passed or not. -/
structure Finding where
  label : String
  passed : Bool
  detail : String

/-- The profile value every check goes through. -/
def rabbit : Profile := {}

/-- An aggregate: the conjunction of its parts, failing with the part count. -/
def conjunction (label : String) (findings : List Finding) : Finding :=
  let failures := findings.filter fun finding => !finding.passed
  { label := label, passed := failures.isEmpty,
    detail :=
      if failures.isEmpty then ""
      else s!"{failures.length} of {findings.length} check(s) failed" }

/-! ## Address rendering -/

/-- The expected shape of a rendered address: an exact string or a refusal. -/
inductive AddressExpectation where
  | rendered (address : String)
  | refused

/-- An expectation's description, for a failure's detail. -/
def AddressExpectation.describe : AddressExpectation → String
  | .rendered address => s!"{repr address}"
  | .refused => "a ProfileError"

/-- A rendering result's description, for a failure's detail. -/
def addressResultDescribe : Except ProfileError String → String
  | .ok address => s!"{repr address}"
  | .error error => s!"ProfileError {repr error.message}"

/-- Whether a rendering result is the expected one. A refusal is compared by shape: the
error message is the profile's wording, which this module does not pin. -/
def addressMatches (expected : AddressExpectation)
    (actual : Except ProfileError String) : Bool :=
  match expected, actual with
  | .rendered address, .ok rendered => address == rendered
  | .refused, .error _ => true
  | _, _ => false

/-- One address case: the role and raw segments a client engine supplies, and the
result the profile must return. -/
structure AddressCase where
  label : String
  role : AddressRole
  segments : List String
  expected : AddressExpectation

def addressCases : List AddressCase := [
  { label := "target queue name containing a slash",
    role := .target, segments := ["queues", "orders/2026"],
    expected := .rendered "/queues/orders%2F2026" },
  { label := "source queue name containing a slash",
    role := .source, segments := ["queues", "orders/2026"],
    expected := .rendered "/queues/orders%2F2026" },
  { label := "target exchange",
    role := .target, segments := ["exchanges", "amq.direct"],
    expected := .rendered "/exchanges/amq.direct" },
  { label := "target exchange with a routing key containing a slash",
    role := .target, segments := ["exchanges", "amq.direct", "my-routing_key/123"],
    expected := .rendered "/exchanges/amq.direct/my-routing_key%2F123" },
  { label := "target queue name carrying a raw percent sign",
    role := .target, segments := ["queues", "orders%2F2026"],
    expected := .rendered "/queues/orders%252F2026" },
  { label := "source exchange route is refused",
    role := .source, segments := ["exchanges", "amq.direct"],
    expected := .refused }
]

/-- The public profile rendering for one case. -/
def runAddress (addressCase : AddressCase) : Except ProfileError String :=
  BrokerProfile.renderAddress rabbit { segments := addressCase.segments } addressCase.role

def addressFindings : List Finding :=
  addressCases.map fun addressCase =>
    let actual := runAddress addressCase
    { label := s!"address: {addressCase.label}",
      passed := addressMatches addressCase.expected actual,
      detail :=
        s!"rendered {addressResultDescribe actual}, expected {addressCase.expected.describe}" }

/-! ## Authentication -/

/-- A mechanism a server offers, by the name its frame carries. -/
def mechanism (name : String) : Mechanism := { name := name }

/-- The selection the profile makes when it can use `PLAIN`. -/
def plainAuthentication : Authentication := .sasl (mechanism "PLAIN")

structure AuthenticationCase where
  label : String
  offered : List Mechanism
  expected : Authentication

def authenticationCases : List AuthenticationCase := [
  { label := "exact PLAIN offered after ANONYMOUS",
    offered := [mechanism "ANONYMOUS", mechanism "PLAIN"],
    expected := plainAuthentication },
  { label := "no mechanisms offered",
    offered := [], expected := .none },
  { label := "only lowercase plain offered",
    offered := [mechanism "plain"], expected := .none }
]

def authenticationFindings : List Finding :=
  authenticationCases.map fun authenticationCase =>
    let actual := BrokerProfile.selectAuthentication rabbit authenticationCase.offered
    { label := s!"authentication: {authenticationCase.label}",
      passed := actual == authenticationCase.expected,
      detail := s!"selected {repr actual}, expected {repr authenticationCase.expected}" }

/-! ## Delivery outcomes -/

structure OutcomeCase where
  label : String
  input : Outcome
  expected : Outcome

def outcomeCases : List OutcomeCase := [
  { label := "accepted", input := .accepted, expected := .accepted },
  { label := "rejected", input := .rejected, expected := .rejected },
  { label := "released", input := .released, expected := .released },
  { label := "modified with delivery-failed only",
    input := .modified true false, expected := .modified true false },
  { label := "modified with undeliverable-here only",
    input := .modified false true, expected := .modified false true },
  { label := "modified with neither flag",
    input := .modified false false, expected := .modified false false },
  { label := "modified with both flags",
    input := .modified true true, expected := .modified true true }
]

def outcomeFindings : List Finding :=
  outcomeCases.map fun outcomeCase =>
    let actual := BrokerProfile.mapOutcome rabbit outcomeCase.input
    { label := s!"outcome: {outcomeCase.label} is preserved",
      passed := actual == outcomeCase.expected,
      detail := s!"mapped {repr actual}, expected {repr outcomeCase.expected}" }

/-! ## Annotations -/

/-- A caller's annotations, ordinary keys only. -/
def callerAnnotations : List Annotation := [
  { key := "x-caller-sequence", value := .ulong 42 },
  { key := "x-caller-note", value := .string "keep me" }
]

/-- The public profile's returned list. -/
def returnedAnnotations : List Annotation :=
  BrokerProfile.annotate rabbit callerAnnotations

/-- One annotation preserved: same key and same value. -/
def annotationsMatch (expected actual : Annotation) : Bool :=
  expected.key == actual.key && sameValue expected.value actual.value

/-- The broker-owned annotation keys a publisher must not add. -/
def brokerOwnedKeys : List String := ["x-exchange", "x-routing-key"]

/-- The broker-owned keys present in the output but absent from the input: an annotation
the profile synthesized rather than preserved. -/
def synthesizedBrokerOwnedKeys (input output : List Annotation) : List String :=
  brokerOwnedKeys.filter fun key =>
    (output.any fun annotation => annotation.key == key) &&
    !(input.any fun annotation => annotation.key == key)

/-- A control output carrying both broker-owned keys while the caller supplied neither:
the detector must find both before its quiet answer for the real output means anything. -/
def brokerOwnedControl : List Annotation := [
  { key := "x-exchange", value := .string "amq.direct" },
  { key := "x-routing-key", value := .string "orders" }
]

def brokerOwnedControlFinding : Finding :=
  let detected := synthesizedBrokerOwnedKeys callerAnnotations brokerOwnedControl
  { label := "annotation: the broker-owned-key detector finds both keys when present",
    passed := detected == brokerOwnedKeys,
    detail := s!"detected {repr detected}, expected {repr brokerOwnedKeys}" }

def annotationEntryFindings : List Finding :=
  (List.range callerAnnotations.length).map fun index =>
    let label := s!"annotation: entry {index} is preserved"
    match callerAnnotations[index]?, returnedAnnotations[index]? with
    | some expected, some actual =>
      { label := label, passed := annotationsMatch expected actual,
        detail := s!"returned {repr actual}, expected {repr expected}" }
    | some _, none =>
      { label := label, passed := false,
        detail := s!"the profile returned {returnedAnnotations.length} annotation(s)" }
    | none, _ =>
      { label := label, passed := false,
        detail := "the caller's annotation is absent from the input list" }

def annotationLengthFinding : Finding :=
  { label := "annotation: list length is unchanged",
    passed := returnedAnnotations.length == callerAnnotations.length,
    detail :=
      s!"returned {returnedAnnotations.length} annotation(s), expected {callerAnnotations.length}" }

def noBrokerOwnedFinding : Finding :=
  let detected := synthesizedBrokerOwnedKeys callerAnnotations returnedAnnotations
  { label := "annotation: no broker-owned annotation is added",
    passed := detected.isEmpty,
    detail := s!"synthesized {repr detected}" }

def annotationFindings : List Finding :=
  annotationLengthFinding :: annotationEntryFindings
    ++ [brokerOwnedControlFinding, noBrokerOwnedFinding]

/-! ## Capabilities -/

/-- Every current capability and whether this profile declares it. -/
def capabilityCases : List (Capability × Bool) := [
  (.sourceAddress, true),
  (.targetAddress, true),
  (.annotations, true),
  (.transactions, false),
  (.deferredSettlement, false),
  (.scheduledEnqueue, false),
  (.messageFilters, false)
]

def capabilityDescribe : Capability → String
  | .sourceAddress => "source address"
  | .targetAddress => "target address"
  | .annotations => "annotation pass-through"
  | .transactions => "transactions"
  | .deferredSettlement => "deferred settlement"
  | .scheduledEnqueue => "scheduled enqueue"
  | .messageFilters => "message filters"

def capabilityFindings : List Finding :=
  capabilityCases.map fun (capability, expected) =>
    let actual := BrokerProfile.supports rabbit capability
    { label := s!"capability: {capabilityDescribe capability}",
      passed := actual == expected,
      detail := s!"supports returned {actual}, expected {expected}" }

/-! ## Report -/

def report (findings : List Finding) : IO UInt32 := do
  for finding in findings do
    if finding.passed then IO.println s!"ok   {finding.label}"
    else IO.println s!"FAIL {finding.label}: {finding.detail}"
  let failures := findings.filter fun finding => !finding.passed
  if failures.isEmpty then
    IO.println s!"RabbitMQ profile: {findings.length} check(s) passed"
    return 0
  else
    IO.println s!"RabbitMQ profile: {failures.length} of {findings.length} check(s) failed"
    IO.Process.exit 1

def main : IO UInt32 :=
  report
    (addressFindings
      ++ [conjunction "address rendering matches the RabbitMQ v2 routes" addressFindings]
      ++ authenticationFindings
      ++ [conjunction "authentication selects exactly PLAIN when offered" authenticationFindings]
      ++ outcomeFindings
      ++ [conjunction "outcomes are preserved with both modified flags" outcomeFindings]
      ++ annotationFindings
      ++ [conjunction "annotations are preserved exactly and in order" annotationFindings]
      ++ capabilityFindings
      ++ [conjunction
        "capabilities declare source and target addresses and annotation pass-through only"
        capabilityFindings])

end SpecAMQP.Client.Test

/-- The module's entry point: `lean --run` looks for a root `main`. -/
def main : IO UInt32 := SpecAMQP.Client.Test.main
