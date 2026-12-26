import Client.Session
import Client.Settlement
import Generated.Oasis.Types
import Spec.Codec
import Spec.Connection
import Spec.Frame

/-!
# A settlement caller's accepted, released, rejected, and modified outcomes

`main` drives what a downstream settlement caller observes from `Client.Settlement`.

The caller creates a session on synthetic channel 17, begins it through
`Client.Session.Session.step`, builds a settlement policy on that session with
`Settlement.new`, and submits one decision to `Settlement.step`: `.request (.accept
delivery)` for receiver delivery number 29, `.request (.release delivery)` for receiver
delivery number 31, `.request (.reject delivery)` for receiver delivery number 37, and
`.request (.modify delivery)` for receiver delivery number 43. A fifth step, with a
receiver delivery number 47 carrying delivery count 7, is accepted for the count it
carries, and a sixth, with a receiver delivery number 53 carrying the synthetic placeholder
lock token `#[0xa1, 0xb2, 0xc3]`, is accepted for the token it carries. Everything asserted
afterwards belongs to the caller: the one channel buffer the step emitted, parsed with
`Spec.Frame.readFrame`, the ordered effects the step returned, and, for the delivery-count
and lock-token steps, `Settlement.deliveryCount` and `Settlement.lockToken` on the policy
the step returned.

Each parsed field is bound to the request value it represents: the performative is a
`disposition` on channel 17, the role bit is the generated `role` choice for the supplied
`.receiver`, `first` and `last` are the supplied delivery number, `settled` is true, and
`state` is the declared delivery-state the decision names — `accepted`, `released`,
`rejected`, or `modified` — with an empty field list, resolved from the generated types
table rather than typed here. The rejected state omits the outcome's optional `error`
field, and the modified state omits that outcome's optional `delivery-failed`,
`undeliverable-here`, and `message-annotations` fields.
The notification beside the octets is exactly `.disposed` over the supplied delivery
range.

The release decision reports that this transfer was not and will not be acted upon; the
reject decision reports that the receiver rejected the message. The modified outcome
reports that this transfer was not and will not be acted upon and that the message SHOULD
be modified in the specified ways at the node. This policy omits all optional modified
fields and therefore specifies no changes. All are settled under the current default-first
API. Nothing here asserts that the message becomes eligible for redelivery or is delivered
again; the receive engine, the flow layer, and the peer own redelivery.
The delivery count and the lock token are the caller's metadata, and the accessors above
report them for the delivery the policy just settled. No check asserts a delivery count on
the frame or in a message Header, and no check asserts a lock token on the disposition
frame or in a refusal: this test claims no acquisition, renewal, or matching of a lock
token, no reading of it as a Service Bus token or an AMQP `delivery-tag`.
The mode cases cross the configured inputs on independent sessions: with the sender
mode fixed at `.settled`, a first-mode accept is compared with the second-mode accept,
and with the receiver mode fixed at `.first` and the decision fixed at accept, a sender
`.settled` case is compared with a sender `.unsettled` case. Each asserts the returned
receiver mode and the disposition's `settled` bit, so `.first` settles and `.second`
leaves the disposition unsettled. Second-mode accept, release, reject, and modify each
emit their declared outcome with `settled=false`. These cases join the existing union of
settlement findings. Nothing here asserts attach negotiation, sender-mode-dependent
transfer or disposition-frame behavior, or exactly-once delivery.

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

/-- The delivery number the caller accepts. It differs from the released delivery's, so
the release frame's range cannot be satisfied by the accept scenario's value. -/
def deliveryNumber : Nat := 29

/-- The delivery number the caller releases. -/
def releaseDeliveryNumber : Nat := 31

/-- The delivery number the caller rejects. It differs from both other decisions'
delivery numbers, so the reject frame's range cannot be satisfied by their values. -/
def rejectDeliveryNumber : Nat := 37

/-- The delivery number the caller rejects with an error. It differs from every other
decision's delivery number, so the reject-with-error frame's range cannot be satisfied
by another scenario's value. -/
def rejectWithErrorDeliveryNumber : Nat := 71

/-- The error condition symbol the caller supplies with the reject-with-error decision. -/
def rejectWithErrorCondition : String := "synthetic:rejected-condition"

/-- The error description the caller supplies with the reject-with-error decision. -/
def rejectWithErrorDescription : String := "synthetic rejection description"

/-- The delivery number the caller modifies. It differs from every other decision's
delivery number, so the modify frame's range cannot be satisfied by their values. -/
def modifyDeliveryNumber : Nat := 43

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

/-- The `released` delivery state: the descriptor the generated table declares for
`released` and an empty field list, which is the outcome's whole body. It differs from
`accepted`, so a released decision cannot be satisfied by the accepted state. -/
def releasedState : Except String SpecAMQP.Spec.Codec.Value :=
  match SpecAMQP.Generated.Oasis.descriptorOf "released" with
  | some descriptor =>
      .ok (.described (.ulong (descriptor.domain * 2 ^ 32 + descriptor.code)) (.list []))
  | none => .error "the declared surface has no released outcome"

/-- The `rejected` delivery state: the descriptor the generated table declares for
`rejected` and an empty field list, which omits the outcome's optional `error` field. It
differs from `accepted` and `released`, so a rejected decision cannot be satisfied by
either other state. -/
def rejectedState : Except String SpecAMQP.Spec.Codec.Value :=
  match SpecAMQP.Generated.Oasis.descriptorOf "rejected" with
  | some descriptor =>
      .ok (.described (.ulong (descriptor.domain * 2 ^ 32 + descriptor.code)) (.list []))
  | none => .error "the declared surface has no rejected outcome"

/-- The `modified` delivery state: the descriptor the generated table declares for
`modified` and an empty field list, which omits the outcome's optional `delivery-failed`,
`undeliverable-here`, and `message-annotations` fields. It differs from every other
outcome, so a modify decision cannot be satisfied by any of them. -/
def modifiedState : Except String SpecAMQP.Spec.Codec.Value :=
  match SpecAMQP.Generated.Oasis.descriptorOf "modified" with
  | some descriptor =>
      .ok (.described (.ulong (descriptor.domain * 2 ^ 32 + descriptor.code)) (.list []))
  | none => .error "the declared surface has no modified outcome"

/-- The `rejected` delivery state carrying one `error` composite: the generated
descriptors for `rejected` and `error`, with the error's two-item field list holding the
supplied condition symbol and description string and the optional `info` map omitted. -/
def rejectedStateWithError (condition description : String) :
    Except String SpecAMQP.Spec.Codec.Value := do
  let rejected ←
    match SpecAMQP.Generated.Oasis.descriptorOf "rejected" with
    | some descriptor =>
        .ok (.ulong (descriptor.domain * 2 ^ 32 + descriptor.code))
    | none => .error "the declared surface has no rejected outcome"
  let error ←
    match SpecAMQP.Generated.Oasis.descriptorOf "error" with
    | some descriptor =>
        .ok (.ulong (descriptor.domain * 2 ^ 32 + descriptor.code))
    | none => .error "the declared surface has no error composite"
  .ok (.described rejected
    (.list [.described error (.list [.symbol condition, .string description])]))

/-- The `rejected` state's one-error shape, refusing any other outcome, any other field
count, and any non-`error` described field, with a detail naming the observed shape. -/
def rejectedErrorShape (state : SpecAMQP.Spec.Codec.Value) : Except String String :=
  match state with
  | .described stateDescriptor (.list fields) =>
      match SpecAMQP.Spec.Frame.typeOfDescriptor stateDescriptor with
      | some declaration =>
          if declaration.name ≠ "rejected" then
            .error s!"the state is a {declaration.name}, and rejected was expected"
          else
            match fields with
            | [error] =>
                match error with
                | .described errorDescriptor (.list errorFields) =>
                    match SpecAMQP.Spec.Frame.typeOfDescriptor errorDescriptor with
                    | some errorDeclaration =>
                        if errorDeclaration.name ≠ "error" then
                          .error s!"the rejected state's field is a \
                            {errorDeclaration.name}, and error was expected"
                        else if errorFields.length ≠ 2 then
                          .error s!"the error composite carries {errorFields.length} \
                            field(s), and exactly two (condition symbol and description \
                            string, with info omitted) were expected"
                        else
                          .ok s!"rejected carrying one error with \
                            {errorFields.length} fields and info omitted"
                    | none =>
                        .error "the rejected state's error descriptor names no declared type"
                | other =>
                    .error s!"the rejected state's field is a \
                      {SpecAMQP.Spec.Codec.typeName other}, and a described error was \
                      expected"
            | other =>
                .error s!"the rejected state carries {other.length} field(s), and exactly \
                  one error field was expected"
      | none => .error "the state descriptor names no declared type"
  | other =>
      .error s!"the state is a {SpecAMQP.Spec.Codec.typeName other}, and a described \
        rejected state was expected"

/-- Parse a rejected delivery state's error composite: require a described `rejected`
outcome with one described `error` field whose field list is exactly
`[.symbol condition, .string description]`, and return both strings. Wrong constructors,
wrong counts, a wrong field type, and a present third or `info` field are refused with
the observed shape. -/
def parsedRejectedError (state : SpecAMQP.Spec.Codec.Value) :
    Except String (String × String) := do
  let _ ← rejectedErrorShape state
  match state with
  | .described _ (.list [.described _ (.list [.symbol condition, .string description])]) =>
      .ok (condition, description)
  | .described _ (.list [.described _ (.list fields)]) =>
      .error s!"the error composite's fields are {repr fields}, and [condition symbol, \
        description string] was expected"
  | _ =>
      .error "the state is not a described rejected outcome carrying one described error"

/-- The frame a check expects for a rejected disposition with the empty rejected state,
built from the generated `disposition` descriptor and written through the frame writer. -/
def expectedRejectWithoutErrorFrame (role : LinkRole) (number : Nat) (settled : Bool) :
    Except String SpecAMQP.Spec.Frame.Frame := do
  let rejected ← rejectedState
  let descriptor ←
    match SpecAMQP.Generated.Oasis.descriptorOf "disposition" with
    | some descriptor =>
        .ok (.ulong (descriptor.domain * 2 ^ 32 + descriptor.code))
    | none => .error "the declared surface has no disposition performative"
  let body : SpecAMQP.Spec.Codec.Value :=
    .described descriptor
      (.list [.boolean (roleBool role), .uint number, .uint number, .boolean settled,
        rejected])
  .ok
    { doff := 2
      frameType := .amqp
      channel := settlementChannel
      extended := #[]
      body := some body
      payload := #[] }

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

/-- The checks a settlement caller's release request produces: one complete disposition
frame on the caller's channel, the caller's role and delivery range, the policy's
settlement under the current default-first API, the declared released state, and the
disposition notification beside the octets. The delivery number is the caller's, distinct
from the accept scenario's, so every field is bound to this request's input. -/
def releaseSteps : Except String (List Finding) := do
  let session ← begunSession settlementChannel
  let settlement := SpecAMQP.Client.Settlement.Settlement.new session
  let delivery : Delivery :=
    { role := settlementRole, deliveryNumber := releaseDeliveryNumber }
  let (_, effects) ←
    match SpecAMQP.Client.Settlement.Settlement.step session settlement
        (Event.request (.release delivery)) with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the release request was refused: {refusal.condition} {refusal.message}"
  let octets ← singleFrame (buffersOf effects)
  let frame ← readOneFrame octets
  let released ← releasedState
  .ok
    [ checked "the release emits one disposition frame on the caller's channel"
        (frameShape frame "disposition" settlementChannel),
      checked "the disposition names the caller's receiver role"
        (parsedBool frame "disposition" "role" |>.bind (fun bit =>
          if bit == roleBool settlementRole then .ok (roleName settlementRole)
          else
            .error s!"the role bit is {bit}, and {roleName settlementRole} \
              ({roleBool settlementRole}) was expected")),
      checked "the disposition names the caller's first released delivery"
        (parsedNat frame "disposition" "first" |>.bind (fun parsed =>
          if parsed == releaseDeliveryNumber then .ok s!"delivery {parsed}"
          else
            .error s!"the first delivery is {parsed}, and {releaseDeliveryNumber} was \
              expected")),
      checked "the disposition names the caller's last released delivery"
        (parsedNat frame "disposition" "last" |>.bind (fun parsed =>
          if parsed == releaseDeliveryNumber then .ok s!"delivery {parsed}"
          else
            .error s!"the last delivery is {parsed}, and {releaseDeliveryNumber} was \
              expected")),
      checked "the release settles the delivery"
        (parsedBool frame "disposition" "settled" |>.bind (fun bit =>
          if bit then .ok "settled true"
          else .error "the settled flag is false, and true was expected")),
      checked "the disposition state is released"
        ((fieldOfFrame frame "disposition" "state").bind (fun decoded =>
          if decoded == released then .ok "released with an empty field list"
          else
            .error s!"the disposition state is {stateTypeName decoded}, and released with \
              an empty field list was expected")),
      checked "the release reports the disposed delivery range after its octets"
        (match effects with
         | [.octets _, .notification (.disposed first last)] =>
             if first == releaseDeliveryNumber && last == releaseDeliveryNumber then
               .ok s!"disposed {first} {last}"
             else
               .error s!"the disposition reports deliveries {first} to {last}, and \
                 {releaseDeliveryNumber} to {releaseDeliveryNumber} were expected"
         | other =>
             .error s!"the release's effects are {repr other}, and one disposition frame \
               followed by .disposed {releaseDeliveryNumber} {releaseDeliveryNumber} was \
               expected") ]

/-- The checks a settlement caller's reject request produces: one complete disposition
frame on the caller's channel, the caller's role and delivery range, the policy's
settlement under the current default-first API, the declared rejected state with its
optional `error` field omitted, and the disposition notification beside the octets. The
delivery number is the caller's, distinct from the accept and release scenarios', so
every field is bound to this request's input. -/
def rejectSteps : Except String (List Finding) := do
  let session ← begunSession settlementChannel
  let settlement := SpecAMQP.Client.Settlement.Settlement.new session
  let delivery : Delivery :=
    { role := settlementRole, deliveryNumber := rejectDeliveryNumber }
  let (_, effects) ←
    match SpecAMQP.Client.Settlement.Settlement.step session settlement
        (Event.request (.reject delivery)) with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the reject request was refused: {refusal.condition} {refusal.message}"
  let octets ← singleFrame (buffersOf effects)
  let frame ← readOneFrame octets
  let rejected ← rejectedState
  .ok
    [ checked "the reject emits one disposition frame on the caller's channel"
        (frameShape frame "disposition" settlementChannel),
      checked "the disposition names the caller's receiver role"
        (parsedBool frame "disposition" "role" |>.bind (fun bit =>
          if bit == roleBool settlementRole then .ok (roleName settlementRole)
          else
            .error s!"the role bit is {bit}, and {roleName settlementRole} \
              ({roleBool settlementRole}) was expected")),
      checked "the disposition names the caller's first rejected delivery"
        (parsedNat frame "disposition" "first" |>.bind (fun parsed =>
          if parsed == rejectDeliveryNumber then .ok s!"delivery {parsed}"
          else .error s!"the first delivery is {parsed}, and {rejectDeliveryNumber} was \
            expected")),
      checked "the disposition names the caller's last rejected delivery"
        (parsedNat frame "disposition" "last" |>.bind (fun parsed =>
          if parsed == rejectDeliveryNumber then .ok s!"delivery {parsed}"
          else .error s!"the last delivery is {parsed}, and {rejectDeliveryNumber} was \
            expected")),
      checked "the reject settles the delivery"
        (parsedBool frame "disposition" "settled" |>.bind (fun bit =>
          if bit then .ok "settled true"
          else .error "the settled flag is false, and true was expected")),
      checked "the disposition state is rejected"
        ((fieldOfFrame frame "disposition" "state").bind (fun decoded =>
          if decoded == rejected then .ok "rejected with an empty field list"
          else
            .error s!"the disposition state is {stateTypeName decoded}, and rejected with \
              an empty field list was expected")),
      checked "the reject without error emits the expected writer octets for the empty \
          rejected state"
        (do
          let expected ← expectedRejectWithoutErrorFrame settlementRole
            rejectDeliveryNumber true
          match SpecAMQP.Spec.Frame.writeFrame expected with
          | .ok written =>
              if written == octets then .ok s!"{written.size} octets"
              else
                .error s!"the emitted buffer is {octets.size} octets, and the frame \
                  writer produces {written.size} for the expected empty rejected state \
                  frame"
          | .error refusal =>
              .error s!"the frame writer refused the expected empty rejected state \
                frame: {refusal.message}"),
      checked "the reject reports the disposed delivery range after its octets"
        (match effects with
         | [.octets _, .notification (.disposed first last)] =>
             if first == rejectDeliveryNumber && last == rejectDeliveryNumber then
               .ok s!"disposed {first} {last}"
             else
               .error s!"the disposition reports deliveries {first} to {last}, and \
                 {rejectDeliveryNumber} to {rejectDeliveryNumber} were expected"
         | other =>
             .error s!"the reject's effects are {repr other}, and one disposition frame \
               followed by .disposed {rejectDeliveryNumber} {rejectDeliveryNumber} was \
               expected") ]

/-- The checks a settlement caller's reject-with-error request produces: one complete
disposition frame on the caller's channel, the caller's role and delivery range, the
policy's settlement under the current default-first API, the rejected state carrying one
error whose condition symbol and description string are the exact supplied values, and
the disposition notification beside the octets. -/
def rejectWithErrorSteps : Except String (List Finding) := do
  let session ← begunSession settlementChannel
  let settlement := SpecAMQP.Client.Settlement.Settlement.new session
  let delivery : Delivery :=
    { role := settlementRole, deliveryNumber := rejectWithErrorDeliveryNumber }
  let (_, effects) ←
    match SpecAMQP.Client.Settlement.Settlement.step session settlement
        (Event.request (.rejectWithError delivery rejectWithErrorCondition
          rejectWithErrorDescription)) with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the reject-with-error request was refused: {refusal.condition} \
          {refusal.message}"
  let octets ← singleFrame (buffersOf effects)
  let frame ← readOneFrame octets
  .ok
    [ checked "the reject with error emits one disposition frame on the caller's channel"
        (frameShape frame "disposition" settlementChannel),
      checked "the disposition names the caller's receiver role"
        (parsedBool frame "disposition" "role" |>.bind (fun bit =>
          if bit == roleBool settlementRole then .ok (roleName settlementRole)
          else
            .error s!"the role bit is {bit}, and {roleName settlementRole} \
              ({roleBool settlementRole}) was expected")),
      checked "the disposition names the caller's first rejected delivery"
        (parsedNat frame "disposition" "first" |>.bind (fun parsed =>
          if parsed == rejectWithErrorDeliveryNumber then .ok s!"delivery {parsed}"
          else
            .error s!"the first delivery is {parsed}, and \
              {rejectWithErrorDeliveryNumber} was expected")),
      checked "the disposition names the caller's last rejected delivery"
        (parsedNat frame "disposition" "last" |>.bind (fun parsed =>
          if parsed == rejectWithErrorDeliveryNumber then .ok s!"delivery {parsed}"
          else
            .error s!"the last delivery is {parsed}, and \
              {rejectWithErrorDeliveryNumber} was expected")),
      checked "the reject with error settles the delivery"
        (parsedBool frame "disposition" "settled" |>.bind (fun bit =>
          if bit then .ok "settled true"
          else .error "the settled flag is false, and true was expected")),
      checked "the disposition state is the rejected outcome carrying one error field"
        (do
          let decoded ← fieldOfFrame frame "disposition" "state"
          let expected ← rejectedStateWithError rejectWithErrorCondition
            rejectWithErrorDescription
          let shape ← rejectedErrorShape decoded
          if decoded == expected then
            .ok s!"{shape}; state equals the constructed rejected-with-error state"
          else
            .error s!"the disposition state {shape} does not equal the constructed \
              rejected-with-error state"),
      checked "the rejected error carries the supplied condition symbol and description \
          string"
        ((fieldOfFrame frame "disposition" "state").bind parsedRejectedError |>.bind
          (fun (condition, description) =>
            if condition == rejectWithErrorCondition &&
                description == rejectWithErrorDescription then
              .ok s!"condition {condition} with description {description}"
            else
              .error s!"the rejected error carries condition {repr condition} and \
                description {repr description}, and {repr rejectWithErrorCondition} with \
                {repr rejectWithErrorDescription} was supplied")),
      checked "the reject with error reports the disposed delivery range after its octets"
        (match effects with
         | [.octets _, .notification (.disposed first last)] =>
             if first == rejectWithErrorDeliveryNumber &&
                 last == rejectWithErrorDeliveryNumber then
               .ok s!"disposed {first} {last}"
             else
               .error s!"the disposition reports deliveries {first} to {last}, and \
                 {rejectWithErrorDeliveryNumber} to {rejectWithErrorDeliveryNumber} \
                 were expected"
         | other =>
             .error s!"the reject's effects are {repr other}, and one disposition frame \
               followed by .disposed {rejectWithErrorDeliveryNumber} \
               {rejectWithErrorDeliveryNumber} was expected") ]

/-- The checks a settlement caller's modify request produces: one complete disposition
frame on the caller's channel, the caller's role and delivery range, the policy's
settlement under the current default-first API, the declared modified state with its three
optional fields omitted, and the disposition notification beside the octets. The delivery
number is the caller's, distinct from the other scenarios', so every field is bound to
this request's input. -/
def modifySteps : Except String (List Finding) := do
  let session ← begunSession settlementChannel
  let settlement := SpecAMQP.Client.Settlement.Settlement.new session
  let delivery : Delivery :=
    { role := settlementRole, deliveryNumber := modifyDeliveryNumber }
  let (_, effects) ←
    match SpecAMQP.Client.Settlement.Settlement.step session settlement
        (Event.request (.modify delivery)) with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the modify request was refused: {refusal.condition} {refusal.message}"
  let octets ← singleFrame (buffersOf effects)
  let frame ← readOneFrame octets
  let modified ← modifiedState
  .ok
    [ checked "the modify emits one disposition frame on the caller's channel"
        (frameShape frame "disposition" settlementChannel),
      checked "the disposition names the caller's receiver role"
        (parsedBool frame "disposition" "role" |>.bind (fun bit =>
          if bit == roleBool settlementRole then .ok (roleName settlementRole)
          else
            .error s!"the role bit is {bit}, and {roleName settlementRole} \
              ({roleBool settlementRole}) was expected")),
      checked "the disposition names the caller's first modified delivery"
        (parsedNat frame "disposition" "first" |>.bind (fun parsed =>
          if parsed == modifyDeliveryNumber then .ok s!"delivery {parsed}"
          else
            .error s!"the first delivery is {parsed}, and {modifyDeliveryNumber} was \
              expected")),
      checked "the disposition names the caller's last modified delivery"
        (parsedNat frame "disposition" "last" |>.bind (fun parsed =>
          if parsed == modifyDeliveryNumber then .ok s!"delivery {parsed}"
          else
            .error s!"the last delivery is {parsed}, and {modifyDeliveryNumber} was \
              expected")),
      checked "the modify settles the delivery"
        (parsedBool frame "disposition" "settled" |>.bind (fun bit =>
          if bit then .ok "settled true"
          else .error "the settled flag is false, and true was expected")),
      checked "the disposition state is modified"
        ((fieldOfFrame frame "disposition" "state").bind (fun decoded =>
          if decoded == modified then .ok "modified with an empty field list"
          else
            .error s!"the disposition state is {stateTypeName decoded}, and modified with \
              an empty field list was expected")),
      checked "the modify reports the disposed delivery range after its octets"
        (match effects with
         | [.octets _, .notification (.disposed first last)] =>
             if first == modifyDeliveryNumber && last == modifyDeliveryNumber then
               .ok s!"disposed {first} {last}"
             else
               .error s!"the disposition reports deliveries {first} to {last}, and \
                 {modifyDeliveryNumber} to {modifyDeliveryNumber} were expected"
         | other =>
             .error s!"the modify's effects are {repr other}, and one disposition frame \
               followed by .disposed {modifyDeliveryNumber} {modifyDeliveryNumber} was \
               expected") ]

/-- The delivery number the caller settles when it observes the delivery count. It differs
from every earlier scenario's delivery number, so the count it observes cannot belong to
another scenario's delivery. -/
def countDeliveryNumber : Nat := 47

/-- The delivery count the caller supplies with that delivery. It is not the declared
default of zero, so a policy that dropped the supplied count could not answer with it. -/
def suppliedDeliveryCount : Nat := 7

/-- A delivery number the caller did not settle: the settled number's successor. -/
def unsettledDeliveryNumber : Nat := 48

/-- The checks a settlement caller's delivery-count observation produces: the exact ordered
effects of the accept step, the caller's supplied count reported for the delivery that
step settled, and the same accessor reporting no count for a delivery number and a role
the caller did not settle. The positive check is the affirmative control for the two
absence checks. -/
def deliveryCountSteps : Except String (List Finding) := do
  let session ← begunSession settlementChannel
  let settlement := SpecAMQP.Client.Settlement.Settlement.new session
  let delivery : Delivery :=
    { role := settlementRole, deliveryNumber := countDeliveryNumber,
      deliveryCount := suppliedDeliveryCount }
  let (returned, effects) ←
    match SpecAMQP.Client.Settlement.Settlement.step session settlement
        (Event.request (.accept delivery)) with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the accept request was refused: {refusal.condition} {refusal.message}"
  .ok
    [ checked "the settlement emits the disposition frame and the disposed notification \
        in order"
        (match effects with
         | [.octets _, .notification (.disposed first last)] =>
             if first == countDeliveryNumber && last == countDeliveryNumber then
               .ok s!"disposed {first} {last} after its octets"
             else
               .error s!"the disposition reports deliveries {first} to {last}, and \
                 {countDeliveryNumber} to {countDeliveryNumber} were expected"
         | other =>
             .error s!"the effects are {repr other}, and one disposition frame followed \
               by .disposed {countDeliveryNumber} {countDeliveryNumber} was expected"),
      checked "the settlement returns the supplied count for the settled delivery"
        (match SpecAMQP.Client.Settlement.Settlement.deliveryCount returned
            settlementRole countDeliveryNumber with
         | some count =>
             if count == suppliedDeliveryCount then .ok s!"delivery count {count}"
             else
               .error s!"the delivery count is {count}, and {suppliedDeliveryCount} was \
                 expected"
         | none =>
             .error s!"the settlement reports no count for delivery \
               {countDeliveryNumber}, and {suppliedDeliveryCount} was expected"),
      checked "the settlement reports no count for a delivery number it did not settle"
        (match SpecAMQP.Client.Settlement.Settlement.deliveryCount returned
            settlementRole unsettledDeliveryNumber with
         | none => .ok s!"no count for delivery {unsettledDeliveryNumber}"
         | some count =>
             .error s!"the settlement reports count {count} for delivery \
               {unsettledDeliveryNumber}, and none was expected"),
      checked "the settlement reports no count for a role it did not settle"
        (match SpecAMQP.Client.Settlement.Settlement.deliveryCount returned
            .sender countDeliveryNumber with
         | none => .ok s!"no count for the sender role at delivery {countDeliveryNumber}"
         | some count =>
             .error s!"the settlement reports count {count} for the sender role at \
               delivery {countDeliveryNumber}, and none was expected") ]

/-- The delivery number the caller settles when it observes the lock token it supplied. It
differs from every earlier scenario's delivery number, so the token it observes cannot
belong to another scenario's delivery. -/
def lockDeliveryNumber : Nat := 53

/-- The delivery number the caller did not settle: the settled number's successor. -/
def unsettledLockDeliveryNumber : Nat := 54

/-- The lock token the caller supplies with that delivery. It is a placeholder whose bytes
are distinctive, not a value the policy derives, so a policy that dropped it or reported
another token could not answer with it. -/
def suppliedLockToken : Octets := #[0xa1, 0xb2, 0xc3]

/-- The checks a settlement caller's lock-token observation produces: the exact ordered
effects of the accept step, the caller's supplied token reported by `Settlement.lockToken`
on the returned policy for the delivery that step settled, and the same accessor reporting
no token for a delivery number and a role the caller did not settle. The positive check is
the affirmative control for the two absence checks.

Only the policy's answer is checked: the disposition table declares no lock-token field, so
nothing here asserts the token on the frame or in a refusal, and nothing here claims that
the policy acquired, renewed, or matched a lock, or that the token is a Service Bus token
or an AMQP `delivery-tag`. -/
def lockTokenSteps : Except String (List Finding) := do
  let session ← begunSession settlementChannel
  let settlement := SpecAMQP.Client.Settlement.Settlement.new session
  let delivery : Delivery :=
    { role := settlementRole, deliveryNumber := lockDeliveryNumber,
      lockToken := some suppliedLockToken }
  let (returned, effects) ←
    match SpecAMQP.Client.Settlement.Settlement.step session settlement
        (Event.request (.accept delivery)) with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the accept request was refused: {refusal.condition} {refusal.message}"
  .ok
    [ checked "the settlement emits the disposition frame and the disposed notification \
        in order"
        (match effects with
         | [.octets _, .notification (.disposed first last)] =>
             if first == lockDeliveryNumber && last == lockDeliveryNumber then
               .ok s!"disposed {first} {last} after its octets"
             else
               .error s!"the disposition reports deliveries {first} to {last}, and \
                 {lockDeliveryNumber} to {lockDeliveryNumber} were expected"
         | other =>
             .error s!"the effects are {repr other}, and one disposition frame followed \
               by .disposed {lockDeliveryNumber} {lockDeliveryNumber} was expected"),
      checked "the policy returns the supplied lock token for the settled delivery"
        (match SpecAMQP.Client.Settlement.Settlement.lockToken returned
            settlementRole lockDeliveryNumber with
         | some token =>
             if token == suppliedLockToken then
               .ok s!"the supplied lock token {repr suppliedLockToken}"
             else
               .error s!"the lock token is {repr token}, and the supplied \
                 {repr suppliedLockToken} was expected"
         | none =>
             .error s!"the policy reports no lock token for delivery \
               {lockDeliveryNumber}, and the supplied {repr suppliedLockToken} was \
               expected"),
      checked "the policy reports no lock token for a delivery number it did not settle"
        (match SpecAMQP.Client.Settlement.Settlement.lockToken returned
            settlementRole unsettledLockDeliveryNumber with
         | none => .ok s!"no lock token for delivery {unsettledLockDeliveryNumber}"
         | some token =>
             .error s!"the policy reports the lock token {repr token} for delivery \
               {unsettledLockDeliveryNumber}, and none was expected"),
      checked "the policy reports no lock token for a role it did not settle"
        (match SpecAMQP.Client.Settlement.Settlement.lockToken returned
            .sender lockDeliveryNumber with
         | none =>
             .ok s!"no lock token for the sender role at delivery {lockDeliveryNumber}"
         | some token =>
             .error s!"the policy reports the lock token {repr token} for the sender role \
               at delivery {lockDeliveryNumber}, and none was expected") ]

/-- The sender settlement mode a settlement policy is configured with, as the policy's own
public accessor reports it. -/
abbrev SenderSettleMode := SpecAMQP.Client.Settlement.SenderSettleMode

/-- Build a policy with the caller's configured sender settle mode, settle one accepted
delivery with it, and answer the policy the step returned. The mode is the caller's
configuration, and the steps are the same public ones a caller takes, so the observation
afterwards is of a policy a step produced. -/
def modeStep (mode : SenderSettleMode) (deliveryNumber : Nat) : Except String Settlement := do
  let session ← begunSession settlementChannel
  let settlement :=
    SpecAMQP.Client.Settlement.Settlement.newWithSenderSettleMode session mode
  let delivery : Delivery := { role := settlementRole, deliveryNumber := deliveryNumber }
  let (returned, _) ←
    match SpecAMQP.Client.Settlement.Settlement.step session settlement
        (Event.request (.accept delivery)) with
    | .ok result => .ok result
    | .error refusal =>
        .error s!"the accept request was refused: {refusal.condition} {refusal.message}"
  .ok returned

/-- The mode the policy's public accessor answers, checked against the mode the caller
configured. -/
def checkedSenderSettleMode (settlement : Settlement) (configured : SenderSettleMode) :
    Except String String :=
  let observed := SpecAMQP.Client.Settlement.Settlement.senderSettleMode settlement
  if observed == configured then .ok s!"sender settle mode {repr observed}"
  else
    .error s!"the policy reports the sender settle mode {repr observed}, and \
      {repr configured} was configured"

/-- After one accept, the caller reads the configured mode from the returned policy. -/
def senderSettleModeFinding (label : String) (configured : SenderSettleMode)
    (deliveryNumber : Nat) : Finding :=
  checked label (do
    let returned ← modeStep configured deliveryNumber
    checkedSenderSettleMode returned configured)

/-- The original constructor still gives a caller a policy with the `mixed` default. -/
def defaultSenderSettleModeFinding : Finding :=
  checked "a policy built with the default sender settle mode reports mixed" (do
    let session ← begunSession settlementChannel
    let policy := SpecAMQP.Client.Settlement.Settlement.new session
    checkedSenderSettleMode policy .mixed)

/-- Each configured choice is observed after accepting a different delivery on its own
session, without inspecting the effects of the step. -/
def senderSettleModeFindings : List Finding :=
  [ senderSettleModeFinding "the accepted step retains the configured unsettled sender settle mode"
      .unsettled 61,
    senderSettleModeFinding "the accepted step retains the configured settled sender settle mode"
      .settled 62,
    senderSettleModeFinding "the accepted step retains the configured mixed sender settle mode"
      .mixed 63 ]

/-- The receiver settlement mode a downstream caller configures. -/
abbrev ReceiverSettleMode := SpecAMQP.Client.Settlement.ReceiverSettleMode

/-- Parse the disposition range and receiver role for this caller's delivery. -/
def modeDispositionRange (frame : SpecAMQP.Spec.Frame.Frame) (delivery : Delivery) :
    Except String String := do
  let role ← parsedBool frame "disposition" "role"
  let first ← parsedNat frame "disposition" "first"
  let last ← parsedNat frame "disposition" "last"
  if role == roleBool delivery.role && first == delivery.deliveryNumber &&
      last == delivery.deliveryNumber then
    .ok s!"{roleName delivery.role} deliveries {first} to {last}"
  else
    .error s!"the disposition names role bit {role} and range {first} to {last}; \
      role {roleName delivery.role} ({roleBool delivery.role}) and range \
      {delivery.deliveryNumber} to {delivery.deliveryNumber} were expected"

/-- The disposition octets must precede the notification for the same delivery. -/
def modeDisposedEffect (effects : List (Effect SettlementNotification)) (number : Nat) :
    Except String String :=
  match effects with
  | [.octets _, .notification (.disposed first last)] =>
      if first == number && last == number then .ok s!"disposed {first} {last} after its octets"
      else .error s!"the disposed range is {first} to {last}; {number} to {number} was expected"
  | other =>
      .error s!"the effects are {repr other}; disposition octets then .disposed {number} \
        {number} were expected"

/-- A caller configures both modes on a fresh session, submits one decision, and observes
the returned policy and its initial disposition. -/
def modeOutcomeFindings (label : String) (senderMode : SenderSettleMode)
    (receiverMode : ReceiverSettleMode) (number : Nat)
    (request : Delivery → SpecAMQP.Client.Settlement.Request)
    (expectedState : Except String SpecAMQP.Spec.Codec.Value) (stateFinding : String)
    (settled : Bool) (senderFinding : Option String := none) : List Finding :=
  let observed := do
    let session ← begunSession settlementChannel
    let policy := SpecAMQP.Client.Settlement.Settlement.newWithSettleModes
      session senderMode receiverMode
    let delivery : Delivery := { role := settlementRole, deliveryNumber := number }
    match SpecAMQP.Client.Settlement.Settlement.step session policy
        (Event.request (request delivery)) with
    | .ok (returned, effects) => .ok (delivery, returned, effects)
    | .error refusal => .error s!"the request was refused: {refusal.condition} {refusal.message}"
  match observed with
  | .error message => [failed s!"{label} returns a policy and effects" message]
  | .ok (delivery, returned, effects) =>
      let frame := (singleFrame (buffersOf effects)).bind readOneFrame
      let receiverFinding := match receiverMode with
        | .first => "retains receiver mode first"
        | .second => "returns receiver mode second"
      let settledFinding :=
        if settled then "settles the disposition" else "leaves disposition unsettled"
      [ checked s!"{label} {receiverFinding}" (do
          let mode := SpecAMQP.Client.Settlement.Settlement.receiverSettleMode returned
          if mode == receiverMode then .ok s!"receiver settle mode {repr mode}"
          else .error s!"the policy reports {repr mode}, and {repr receiverMode} was configured"),
        checked s!"{label} emits one disposition frame on the caller's channel"
          (frame.bind (fun parsed => frameShape parsed "disposition" settlementChannel)),
        checked s!"{label} emits the receiver disposition for the requested range"
          (frame.bind (fun parsed => modeDispositionRange parsed delivery)),
        checked s!"{label} {stateFinding}" (do
          let expected ← expectedState
          let parsed ← frame
          let state ← fieldOfFrame parsed "disposition" "state"
          if state == expected then .ok s!"{stateTypeName state} with an empty field list"
          else
            .error s!"the disposition state is {stateTypeName state} ({repr state}), and \
              {stateTypeName expected} ({repr expected}) was expected"),
        checked s!"{label} {settledFinding}" (do
          let parsed ← frame
          let bit ← parsedBool parsed "disposition" "settled"
          if bit == settled then .ok s!"settled {bit}"
          else .error s!"the settled flag is {bit}, and {settled} was expected"),
        checked s!"{label} reports the disposed delivery range after its octets"
          (modeDisposedEffect effects number) ]
      ++ (senderFinding.map (fun name => checked name (checkedSenderSettleMode returned senderMode))).toList

/-- Observe first-mode accept and all four second-mode decisions, each on its own session. -/
def receiverSettleModeFindings : List Finding :=
  modeOutcomeFindings "the first-mode accept" .settled .first 37 .accept
    acceptedState "emits accepted state" true
  ++ modeOutcomeFindings "the first-mode accept with sender unsettled" .unsettled .first 59 .accept
    acceptedState "emits accepted state" true
  ++ modeOutcomeFindings "the second-mode accept" .settled .second 41 .accept
    acceptedState "emits accepted state" false
    (some "the combined constructor retains sender mode settled after the second-mode accept")
  ++ modeOutcomeFindings "the second-mode release" .settled .second 43 .release
    releasedState "emits released state" false
  ++ modeOutcomeFindings "the second-mode reject" .settled .second 47 .reject
    rejectedState "emits rejected descriptor without optional fields" false
  ++ modeOutcomeFindings "the second-mode modify" .settled .second 53 .modify
    modifiedState "emits modified descriptor with empty fields" false

/-- Every check the module makes, in the order the report names them: the accept
scenario's checks, then the release scenario's, then the reject scenario's, then the
reject-with-error scenario's, then the modify scenario's, then the delivery-count
scenario's, then the lock-token scenario's, then the configured sender-settle-mode choices
and the default sender-settle-mode check, then the first-mode accept with a settled sender
and the first-mode accept with an unsettled sender, the four second-mode outcome
observations with their disposition outcomes and settled bits, and the second-mode accept's
configured sender mode. -/
def allFindings : List Finding :=
  (match acceptSteps with
   | .ok findings => findings
   | .error message =>
       [failed "the accept emits the accepted disposition" message])
  ++
  (match releaseSteps with
   | .ok findings => findings
   | .error message =>
       [failed "the release emits the released disposition" message])
  ++
  (match rejectSteps with
   | .ok findings => findings
   | .error message =>
       [failed "the reject emits the rejected disposition" message])
  ++
  (match rejectWithErrorSteps with
   | .ok findings => findings
   | .error message =>
       [failed "the reject with error emits the rejected error disposition" message])
  ++
  (match modifySteps with
   | .ok findings => findings
   | .error message =>
       [failed "the modify emits the modified disposition" message])
  ++
  (match deliveryCountSteps with
   | .ok findings => findings
   | .error message =>
       [failed "the settlement returns the supplied count for the settled delivery"
         message])
  ++
  (match lockTokenSteps with
   | .ok findings => findings
   | .error message =>
       [failed "the policy returns the supplied lock token for the settled delivery"
         message])
  ++ senderSettleModeFindings
  ++ [defaultSenderSettleModeFinding]
  ++ receiverSettleModeFindings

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
