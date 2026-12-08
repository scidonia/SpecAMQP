import Client.Session
import Client.Settlement
import Generated.Oasis.Types
import Spec.Codec
import Spec.Connection
import Spec.Frame

/-!
# A settlement caller's accepted outcome

`main` drives what a downstream settlement caller observes from `Client.Settlement`.

The caller creates a session on synthetic channel 17, begins it through
`Client.Session.Session.step`, builds a settlement policy on that session with
`Settlement.new`, and submits `.request (.accept delivery)` for a receiver delivery
number 29 to `Settlement.step`. Everything asserted afterwards belongs to the caller: the
one channel buffer the step emitted, parsed with `Spec.Frame.readFrame`, and the ordered
effects the step returned.

Each parsed field is bound to the request value it represents: the performative is a
`disposition` on channel 17, the role bit is the generated `role` choice for the supplied
`.receiver`, `first` and `last` are the supplied delivery number, `settled` is true, and
`state` is the declared `accepted` delivery-state with an empty field list, resolved from
the generated types table rather than typed here. The notification beside the octets is
exactly `.disposed 29 29`.

Nothing here reads a socket, a clock, a random source, or a file; the session and the
frame parser run in memory.
-/

namespace SpecAMQP.Client.Test.Settlement

open SpecAMQP.Client.State (Event Effect)
open SpecAMQP.Harness (Octets)

/-- One check's outcome, reported whether it passed or not. -/
structure Finding where
  label : String
  passed : Bool
  detail : String

/-- A check that did not pass, with what was observed instead. -/
def failed (label detail : String) : Finding := { label, passed := false, detail }

/-- Record the answer a check produced: a detail on success, the observation on failure. -/
def checked (label : String) (result : Except String String) : Finding :=
  match result with
  | .ok detail => { label, passed := true, detail }
  | .error detail => { label, passed := false, detail }

/-- The client session a downstream caller holds. -/
abbrev ClientSession := SpecAMQP.Client.Session.Session

/-- The settlement policy a downstream caller holds. -/
abbrev Settlement := SpecAMQP.Client.Settlement.Settlement

/-- The delivery a settlement decision is about. -/
abbrev Delivery := SpecAMQP.Client.Settlement.Delivery

/-- A link endpoint role, from the link layer's vocabulary. -/
abbrev LinkRole := SpecAMQP.Client.Link.Role

/-- The notification the settlement policy emits, which is the disposition layer's. -/
abbrev SettlementNotification := SpecAMQP.Client.Settlement.Notification

/-- The channel the session and the settlement run on. -/
def settlementChannel : Nat := 17

/-- The delivery number the caller settles. -/
def deliveryNumber : Nat := 29

/-- The role of the link endpoint whose deliveries the disposition settles. -/
def settlementRole : LinkRole := .receiver

/-- Begin a session on the given channel, as a downstream caller does. -/
def begunSession (channel : Nat) : Except String ClientSession := do
  let session ←
    match SpecAMQP.Client.Session.Session.new channel with
    | .ok session => .ok session
    | .error refusal => .error s!"the caller's session was refused: {refusal.message}"
  match SpecAMQP.Client.Session.Session.step session
      (Event.request (.begin 0 5000 5000)) with
  | .ok (begun, _) => .ok begun
  | .error refusal => .error s!"the begin request was refused: {refusal.message}"

/-- The channel buffers one operation emitted, in order. -/
def buffersOf {Notification : Type} (effects : List (Effect Notification)) : List Octets :=
  effects.filterMap (fun effect =>
    match effect with
    | .octets data => some data
    | _ => none)

/-- The one channel buffer an operation emitted, which is the frame it wrote. -/
def singleFrame (buffers : List Octets) : Except String Octets :=
  match buffers with
  | [data] => .ok data
  | [] => .error "the request emitted no channel octets"
  | bytes =>
      .error s!"the request emitted {bytes.length} channel buffers, and one frame was \
        expected"

/-- Read one complete frame from a buffer, refusing a parse that leaves octets behind:
a valid prefix with trailing bytes is not the one frame the operation wrote. -/
def readOneFrame (octets : Octets) : Except String SpecAMQP.Spec.Frame.Frame := do
  let (frame, consumed) ←
    match SpecAMQP.Spec.Frame.readFrame octets with
    | .ok result => .ok result
    | .error refusal => .error s!"the frame reader refused the octets: {refusal.message}"
  if consumed ≠ octets.size then
    .error s!"the frame reader consumed {consumed} of the {octets.size} octets, leaving \
      {octets.size - consumed} unconsumed; one complete frame was expected"
  .ok frame

/-- The performative name a frame's body declares. -/
def performativeName (frame : SpecAMQP.Spec.Frame.Frame) : Except String String :=
  match frame.body with
  | none => .error "the frame carries no performative body"
  | some (.described descriptor _) =>
      match SpecAMQP.Spec.Frame.typeOfDescriptor descriptor with
      | some declaration => .ok declaration.name
      | none => .error "the frame body's descriptor names no declared type"
  | some _ => .error "the frame body is not a described value"

/-- One field of a frame's performative body, by the generated field table's name. -/
def fieldOfFrame (frame : SpecAMQP.Spec.Frame.Frame) (typeName fieldName : String) :
    Except String SpecAMQP.Spec.Codec.Value :=
  match frame.body with
  | none => .error s!"the {typeName} frame carries no performative body"
  | some body =>
      match SpecAMQP.Spec.Connection.fieldValue typeName fieldName body with
      | some value => .ok value
      | none => .error s!"the {typeName} frame carries no {fieldName} field"

/-- One integer field of a frame's performative body. -/
def parsedNat (frame : SpecAMQP.Spec.Frame.Frame) (typeName fieldName : String) :
    Except String Nat :=
  (fieldOfFrame frame typeName fieldName).bind (fun value =>
    match SpecAMQP.Spec.Connection.valueNat value with
    | some number => .ok number
    | none => .error s!"the {typeName} frame's {fieldName} field is not an integer")

/-- One boolean field of a frame's performative body. -/
def parsedBool (frame : SpecAMQP.Spec.Frame.Frame) (typeName fieldName : String) :
    Except String Bool :=
  (fieldOfFrame frame typeName fieldName).bind (fun value =>
    match value with
    | .boolean bit => .ok bit
    | _ => .error s!"the {typeName} frame's {fieldName} field is not a boolean")

/-- The `role` field's boolean for a link endpoint, read from the generated choice table
rather than typed: `sender` and `receiver` are the two choices the declared type names. -/
def roleBool (role : LinkRole) : Bool :=
  match role with
  | .sender =>
      (SpecAMQP.Spec.Connection.choiceValue? "role" "sender").getD "false" == "true"
  | .receiver =>
      (SpecAMQP.Spec.Connection.choiceValue? "role" "receiver").getD "true" == "true"

/-- A role's name, for a failure's detail. -/
def roleName : LinkRole → String
  | .sender => "sender"
  | .receiver => "receiver"

/-- The frame a check expects is the performative it names on the channel it names. -/
def frameShape (frame : SpecAMQP.Spec.Frame.Frame) (expectedType : String)
    (expectedChannel : Nat) : Except String String := do
  let name ← performativeName frame
  if name ≠ expectedType then
    .error s!"the frame carries {name}, and {expectedType} was expected"
  else if frame.channel ≠ expectedChannel then
    .error s!"the frame carries channel {frame.channel}, and {expectedChannel} was expected"
  else .ok s!"{name} on channel {frame.channel}"

/-- The `accepted` delivery state: the descriptor the generated table declares for
`accepted` and an empty field list, which is the outcome's whole body. -/
def acceptedState : Except String SpecAMQP.Spec.Codec.Value :=
  match SpecAMQP.Generated.Oasis.descriptorOf "accepted" with
  | some descriptor =>
      .ok (.described (.ulong (descriptor.domain * 2 ^ 32 + descriptor.code)) (.list []))
  | none => .error "the declared surface has no accepted outcome"

/-- The declared type a delivery state's descriptor names, for a failure's detail. -/
def stateTypeName (value : SpecAMQP.Spec.Codec.Value) : String :=
  match value with
  | .described descriptor _ =>
      match SpecAMQP.Spec.Frame.typeOfDescriptor descriptor with
      | some declaration => declaration.name
      | none => "an undeclared described value"
  | other => SpecAMQP.Spec.Codec.typeName other

/-- The checks a settlement caller's accept request produces: one complete disposition
frame on the caller's channel, the caller's role and delivery range, the policy's
settlement, the declared accepted state, and the disposition notification beside the
octets. -/
def acceptSteps : Except String (List Finding) := do
  let session ← begunSession settlementChannel
  let settlement := SpecAMQP.Client.Settlement.Settlement.new session
  let delivery : Delivery := { role := settlementRole, deliveryNumber := deliveryNumber }
  let (_, effects) ←
    match SpecAMQP.Client.Settlement.Settlement.step session settlement
        (Event.request (.accept delivery)) with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the accept request was refused: {refusal.condition} {refusal.message}"
  let octets ← singleFrame (buffersOf effects)
  let frame ← readOneFrame octets
  let accepted ← acceptedState
  .ok
    [ checked "the accept emits one disposition frame on the caller's channel"
        (frameShape frame "disposition" settlementChannel),
      checked "the disposition names the caller's receiver role"
        (parsedBool frame "disposition" "role" |>.bind (fun bit =>
          if bit == roleBool settlementRole then .ok (roleName settlementRole)
          else
            .error s!"the role bit is {bit}, and {roleName settlementRole} \
              ({roleBool settlementRole}) was expected")),
      checked "the disposition names the caller's first delivery"
        (parsedNat frame "disposition" "first" |>.bind (fun parsed =>
          if parsed == deliveryNumber then .ok s!"delivery {parsed}"
          else .error s!"the first delivery is {parsed}, and {deliveryNumber} was expected")),
      checked "the disposition names the caller's last delivery"
        (parsedNat frame "disposition" "last" |>.bind (fun parsed =>
          if parsed == deliveryNumber then .ok s!"delivery {parsed}"
          else .error s!"the last delivery is {parsed}, and {deliveryNumber} was expected")),
      checked "the disposition settles the delivery"
        (parsedBool frame "disposition" "settled" |>.bind (fun bit =>
          if bit then .ok "settled true"
          else .error "the settled flag is false, and true was expected")),
      checked "the disposition state is accepted"
        ((fieldOfFrame frame "disposition" "state").bind (fun decoded =>
          if decoded == accepted then .ok "accepted with an empty field list"
          else
            .error s!"the disposition state is {stateTypeName decoded}, and accepted with \
              an empty field list was expected")),
      checked "the accept reports the disposed delivery range after its octets"
        (match effects with
         | [.octets _, .notification (.disposed first last)] =>
             if first == deliveryNumber && last == deliveryNumber then
               .ok s!"disposed {first} {last}"
             else
               .error s!"the disposition reports deliveries {first} to {last}, and \
                 {deliveryNumber} to {deliveryNumber} were expected"
         | other =>
             .error s!"the accept's effects are {repr other}, and one disposition frame \
               followed by .disposed {deliveryNumber} {deliveryNumber} was expected") ]

/-- Every check the module makes, in the order the report names them. -/
def allFindings : List Finding :=
  match acceptSteps with
  | .ok findings => findings
  | .error message =>
      [failed "the accept emits the accepted disposition" message]

/-- Report every check, then the count, and fail the run if any check did not pass. -/
def report (findings : List Finding) : IO UInt32 := do
  for finding in findings do
    if finding.passed then IO.println s!"ok   {finding.label}"
    else IO.println s!"FAIL {finding.label}: {finding.detail}"
  let failures := findings.filter (fun finding => !finding.passed)
  if failures.isEmpty then
    IO.println s!"client settlement checks: {findings.length} check(s) passed"
    return 0
  else
    IO.println s!"client settlement checks: {failures.length} of {findings.length} \
      check(s) failed"
    IO.Process.exit 1

def main : IO UInt32 := report allFindings

end SpecAMQP.Client.Test.Settlement

/-- The module's entry point: `lean --run` looks for a root `main`. -/
def main : IO UInt32 := SpecAMQP.Client.Test.Settlement.main
