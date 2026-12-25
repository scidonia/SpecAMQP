import Client.Message
import Generated.Oasis.Types
import Spec.Codec.Json

/-!
# The freeform message model's round-trip evidence

`main` builds one message carrying all nine section types in wire order, encodes it with
the value codec, decodes it, and compares the decoded sections with the values that were
encoded. The body variants are all present — `data` as a binary, `amqp-sequence` as a
list, `amqp-value` as any value — as are the properties, application-properties,
both annotation sections and the footer, each annotation map carrying symbol and ulong
keys the local tables do not interpret. Further checks carry a described type the
declared surface does not name, both as a section and inside an `amqp-value` body, and
feed the decoder a value that is not a section at all.

Descriptors come from `Generated.Oasis.Types`, never from a code written in this file, so
a changed table changes the sections this module builds and the descriptors it expects.

The comparison is value equality (`Spec.Codec.sameValue`), not byte identity: the codec
writes the narrowest form of each value, and a section a peer encoded in a wider form is
still the same section. Nothing here reads a clock, a network, or a random source.
-/

namespace SpecAMQP.Client.Test

open SpecAMQP.Client
open SpecAMQP.Spec.Codec (Value encodeValue sameValue toJson typeName)
open SpecAMQP.Generated.Oasis (types)

/-- One check's outcome, reported whether it passed or not. -/
structure Finding where
  label : String
  passed : Bool
  detail : String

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

/-- The nine standard section types, in the order the message format's structure list
presents them. -/
def standardSectionNames : List String :=
  ["header", "delivery-annotations", "message-annotations", "properties",
   "application-properties", "data", "amqp-sequence", "amqp-value", "footer"]

/-- The `data` section's payload. -/
def payload : Array UInt8 := #[0xde, 0xad, 0xbe, 0xef]

/-- A described value whose descriptor names no type in the declared surface. -/
def nestedUnknown : Value := .described (.ulong 424242) (.string "unknown described value")

def headerBody : Value :=
  .list [.boolean true, .ubyte 7, .uint 30000, .boolean false, .uint 3]

/-- Symbol and ulong keys, including a ulong key in the reserved range: the freeform
model preserves both rather than applying an annotation policy. -/
def deliveryAnnotationsBody : Value :=
  .map [
    (.symbol "x-opt-sequence-number", .ulong 42),
    (.ulong 12345, .string "reserved key"),
    (.symbol "x-custom-key", .boolean true)
  ]

def messageAnnotationsBody : Value :=
  .map [
    (.ulong 99, .symbol "annotation value"),
    (.symbol "x-message-key", .int (-7))
  ]

/-- The properties fields in declared order, ending at `reply-to-group-id`. -/
def propertiesBody : Value :=
  .list [
    .string "message-1",
    .binary #[1, 2, 3],
    .string "orders",
    .string "order created",
    .string "replies",
    .string "correlation-1",
    .symbol "application/json",
    .symbol "identity",
    .timestamp 1700000000000,
    .timestamp 1700000001000,
    .string "group-1",
    .uint 5,
    .string "group-1"
  ]

/-- String keys, as the application-properties type requires, with simple-typed values. -/
def applicationPropertiesBody : Value :=
  .map [
    (.string "x-app-key", .string "value"),
    (.string "count", .int 17),
    (.string "flag", .boolean true)
  ]

def dataBody : Value := .binary payload

def sequenceBody : Value := .list [.string "first", .uint 2, .symbol "third"]

/-- An `amqp-value` body of an arbitrary type, carrying an unknown described value. -/
def valueBody : Value :=
  .map [(.symbol "entries", .list [.int 1, .int 2, nestedUnknown])]

def footerBody : Value :=
  .map [(.symbol "x-footer", .string "trailing"), (.ulong 7, .boolean false)]

/-- The nine sections, built from the generated table's descriptors. -/
def standardSections : Except String (List Value) := do
  let header ← sectionOf "header" headerBody
  let deliveryAnnotations ← sectionOf "delivery-annotations" deliveryAnnotationsBody
  let messageAnnotations ← sectionOf "message-annotations" messageAnnotationsBody
  let properties ← sectionOf "properties" propertiesBody
  let applicationProperties ← sectionOf "application-properties" applicationPropertiesBody
  let data ← sectionOf "data" dataBody
  let sequence ← sectionOf "amqp-sequence" sequenceBody
  let value ← sectionOf "amqp-value" valueBody
  let footer ← sectionOf "footer" footerBody
  return [header, deliveryAnnotations, messageAnnotations, properties,
    applicationProperties, data, sequence, value, footer]

/-- Encoder then decoder, or the refusal that stopped either. -/
def roundTrip (sections : List Value) : Except String (List Value) :=
  match encodeMessage ⟨sections⟩ with
  | .error reason => .error s!"encode refused: {reason.message}"
  | .ok octets =>
    match decodeMessage octets with
    | .error reason => .error s!"decode refused: {reason.message}"
    | .ok message => .ok message.sections

/-- A value's corpus rendering, for a failure's detail. -/
def render (value : Value) : String := (toJson value).compress

def checkValue (label : String) (expected actual : Value) : Finding :=
  let same := sameValue expected actual
  { label := label, passed := same,
    detail := if same then "" else s!"decoded {render actual}, expected {render expected}" }

/-- Section-by-section comparison: the expected section at an index against the decoded
section at the same index, one finding per index and for a length mismatch. -/
def compareSections (heading : String) (index : Nat) : List Value → List Value → List Finding
  | [], [] => []
  | expected :: expectedRest, actual :: actualRest =>
    checkValue s!"{heading} section {index}" expected actual
      :: compareSections heading (index + 1) expectedRest actualRest
  | expected, actual =>
    [{ label := s!"{heading} section {index}", passed := false,
       detail := s!"decoded {actual.length} section(s), expected {expected.length}" }]

/-- A described value's body. -/
def bodyOf? (value : Value) : Option Value :=
  match value with
  | .described _ body => some body
  | _ => none

/-- The `index`th field of a field-list section. -/
def fieldOf? (value : Value) (index : Nat) : Option Value :=
  match value with
  | .described _ (.list fields) => fields[index]?
  | _ => none

/-- The descriptor code of a described value, when the descriptor is a ulong. -/
def descriptorCodeIn? (value : Value) : Option Nat :=
  match value with
  | .described (.ulong code) _ => some code
  | _ => none

def checkField (label : String) (sec : Option Value) (index : Nat)
    (expected : Value) : Finding :=
  let actual := sec.bind (fun value => fieldOf? value index)
  { label := label, passed := actual == some expected,
    detail := match actual with
      | some got => s!"field {index} is {typeName got}, expected {typeName expected}"
      | none => s!"field {index} is absent" }

def checkBody (label : String) (sec : Option Value) (expected : Value) : Finding :=
  match sec.bind bodyOf? with
  | some actual => checkValue label expected actual
  | none => { label := label, passed := false, detail := "the section has no described body" }

/-- The standard sections' round trip: the decoded message has the expected section
count, and each expected section is bound to the decoded section at the same index.
A refusal leaves no decoded sections, so every index's comparison fails instead of
being skipped. -/
def standardRoundTripFindings (sections : List Value) (expectedCodes : List Nat) :
    List Finding :=
  match roundTrip sections with
  | .error message =>
    let count :=
      { label := "standard sections round trip: section count", passed := false,
        detail := s!"the public round trip returned no sections: {message}" }
    count :: (List.range sections.length).map (fun index =>
      { label := s!"standard sections round trip: section {index}", passed := false,
        detail := s!"the public round trip returned no section at this index: {message}" })
  | .ok decoded =>
    let count :=
      { label := "standard sections round trip: section count",
        passed := decoded.length == sections.length,
        detail := s!"decoded {decoded.length} section(s), expected {sections.length}" }
    count :: (compareSections "standard sections round trip" 0 sections decoded ++ [
      checkField "header durable" decoded[0]? 0 (.boolean true),
      checkField "header priority" decoded[0]? 1 (.ubyte 7),
      checkBody "delivery-annotations annotation keys" decoded[1]? deliveryAnnotationsBody,
      checkBody "message-annotations annotation keys" decoded[2]? messageAnnotationsBody,
      checkField "properties content-type" decoded[3]? 6 (.symbol "application/json"),
      checkField "properties creation-time" decoded[3]? 9 (.timestamp 1700000001000),
      checkBody "application-properties map" decoded[4]? applicationPropertiesBody,
      checkBody "data body" decoded[5]? dataBody,
      checkBody "amqp-sequence body" decoded[6]? sequenceBody,
      checkBody "amqp-value body with an unknown described value" decoded[7]? valueBody,
      checkBody "footer annotation keys" decoded[8]? footerBody,
      { label := "nine section descriptors",
        passed := decoded.map descriptorCodeIn? == expectedCodes.map some,
        detail := "the decoded sections' descriptors differ from the declared surface's codes" }
    ])

/-- A section type the declared surface does not name, at the top level. -/
def unknownSection : Value :=
  .described (.ulong 424242) (.list [.string "opaque", .binary #[9, 9]])

def unknownSectionFindings : List Finding :=
  match roundTrip [unknownSection] with
  | .error message =>
    [{ label := "unknown described section round trip", passed := false,
       detail := s!"the public round trip returned no section: {message}" }]
  | .ok [only] => [checkValue "unknown described section round trip" unknownSection only]
  | .ok other =>
    [{ label := "unknown described section round trip", passed := false,
       detail := s!"decoded {other.length} section(s), expected 1" }]

/-- The annotation sections' round trip: each expected annotation map body is bound to
the decoded body at its own section index. A refusal leaves no decoded body, so each
comparison fails instead of being skipped. -/
def annotationRoundTripFindings (sections : List Value) : List Finding :=
  let expected : List (String × Nat × Value) :=
    [("delivery-annotations", 1, deliveryAnnotationsBody),
     ("message-annotations", 2, messageAnnotationsBody)]
  match roundTrip sections with
  | .error message =>
    expected.map (fun (name, index, _) =>
      { label := s!"annotation round trip: section {index} {name} body", passed := false,
        detail := s!"the public round trip returned no sections: {message}" })
  | .ok decoded =>
    expected.map (fun (name, index, body) =>
      match decoded[index]? with
      | some sec =>
        checkBody s!"annotation round trip: section {index} {name} body" (some sec) body
      | none =>
        { label := s!"annotation round trip: section {index} {name} body", passed := false,
          detail := s!"decoded {decoded.length} section(s)" })

/-- A decoded message section must be a described value; a bare value is not a section. -/
def nonSectionFindings : List Finding :=
  match encodeValue (.string "not a section") with
  | .error reason =>
    [{ label := "non-described top-level value is refused", passed := false,
       detail := s!"encoding refused: {reason.message}" }]
  | .ok octets =>
    match decodeMessage octets with
    | .error _ =>
      [{ label := "non-described top-level value is refused", passed := true, detail := "" }]
    | .ok message =>
      [{ label := "non-described top-level value is refused", passed := false,
         detail := s!"decoded {message.sections.length} section(s)" }]

/-- A message whose section is not a described value is refused by the encoder. -/
def encodeNonSectionFindings : List Finding :=
  match encodeMessage ⟨[.string "not a section"]⟩ with
  | .error _ =>
    [{ label := "encoding a non-described section is refused", passed := true, detail := "" }]
  | .ok _ =>
    [{ label := "encoding a non-described section is refused", passed := false,
       detail := "encoded a value that is not a described value" }]

def report (findings : List Finding) : IO UInt32 := do
  for finding in findings do
    if finding.passed then IO.println s!"ok   {finding.label}"
    else IO.println s!"FAIL {finding.label}: {finding.detail}"
  let failures := findings.filter (fun finding => !finding.passed)
  if failures.isEmpty then
    IO.println s!"message model: {findings.length} check(s) passed"
    return 0
  else
    IO.println s!"message model: {failures.length} of {findings.length} check(s) failed"
    IO.Process.exit 1

def main : IO UInt32 := do
  match standardSections with
  | .error message =>
    IO.println s!"FAIL setup: {message}"
    IO.Process.exit 2
  | .ok sections =>
    match standardSectionNames.mapM descriptorCodeOf with
    | .error message =>
      IO.println s!"FAIL setup: {message}"
      IO.Process.exit 2
    | .ok expectedCodes =>
      report (standardRoundTripFindings sections expectedCodes
        ++ unknownSectionFindings
        ++ annotationRoundTripFindings sections
        ++ nonSectionFindings
        ++ encodeNonSectionFindings)

end SpecAMQP.Client.Test

/-- The module's entry point: `lean --run` looks for a root `main`. -/
def main : IO UInt32 := SpecAMQP.Client.Test.main
