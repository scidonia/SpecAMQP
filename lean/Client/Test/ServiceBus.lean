import Client.Profile.ServiceBus
import Client.BrokerProfile

/-!
# The Service Bus queue address's role evidence

A downstream client of the public Service Bus profile builds a logical address whose sole
segment is a queue name and asks the public `BrokerProfile.renderAddress` operation for the
link's `target` and `source` address. Each scenario is set up independently: it binds its
own queue name, builds its own address from that value, and compares the operation's
complete `Except ProfileError String` result with the exact value the address was built
from, so a near-miss rendering cannot pass either check.

Both scenarios are evaluated and reported whether they pass or fail. Nothing here reads a
clock, a network, or a random source.
-/

namespace SpecAMQP.Client.Test.ServiceBus

open SpecAMQP.Client
open SpecAMQP.Client.BrokerProfile
open SpecAMQP.Client.Profile.ServiceBus (serviceBus)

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

def report (findings : List Finding) : IO UInt32 := do
  for finding in findings do
    if finding.passed then IO.println s!"ok   {finding.label}"
    else IO.println s!"FAIL {finding.label}: {finding.detail}"
  let failures := findings.filter (fun finding => !finding.passed)
  if failures.isEmpty then
    IO.println s!"service bus queue addresses: {findings.length} check(s) passed"
    return 0
  else
    IO.println s!"service bus queue addresses: {failures.length} of {findings.length} \
      check(s) failed"
    IO.Process.exit 1

def main : IO UInt32 :=
  report [targetScenarioFinding, sourceScenarioFinding]

end SpecAMQP.Client.Test.ServiceBus

/-- The module's entry point: `lean --run` looks for a root `main`. -/
def main : IO UInt32 := SpecAMQP.Client.Test.ServiceBus.main
