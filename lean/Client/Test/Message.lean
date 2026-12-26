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

/-! ## Raw accessor checks -/

/-- Option-valued comparison binding both the presence distinction and the exact value. -/
def checkOptionValue (label : String) (expected actual : Option Value) : Finding :=
  match expected, actual with
  | none, none => { label := label, passed := true, detail := "" }
  | some e, some a =>
    let same := sameValue e a
    { label := label, passed := same,
      detail := if same then "" else s!"decoded {render a}, expected {render e}" }
  | some e, none =>
    { label := label, passed := false, detail := s!"absent, expected {render e}" }
  | none, some a =>
    { label := label, passed := false, detail := s!"got {render a}, expected absent" }

def checkBool (label : String) (condition : Bool) (detail : String) : Finding :=
  { label := label, passed := condition, detail := if condition then "" else detail }

/-- A standard section built from the generated descriptor table. -/
def sectionByName (name : String) (body : Value) : Value :=
  match sectionOf name body with
  | .ok value => value
  | .error _ => .described (.ulong 0) body

def symbolicHeaderSection : Value :=
  .described (.symbol "amqp:header:list") headerBody

def duplicateHeaderFirst : Value :=
  sectionByName "header" (.list [.boolean false, .ubyte 1, .uint 9, .boolean true, .uint 2])

def duplicateHeaderSecond : Value :=
  sectionByName "header" (.list [.boolean true, .ubyte 2, .uint 8, .boolean false, .uint 4])

def nullPlaceholderHeaderSection : Value :=
  sectionByName "header" (.list [.null, .null, .null, .null, .null])

def explicitNullHeaderSection : Value :=
  sectionByName "header" (.list [.boolean true, .ubyte 7, .null, .boolean false, .null])

def zeroHeaderSection : Value :=
  sectionByName "header" (.list [.boolean true, .ubyte 7, .uint 10, .boolean false, .uint 0])

def emptyHeaderSection : Value :=
  sectionByName "header" (.list [])

def shortHeaderSection : Value :=
  sectionByName "header" (.list [.boolean true])

def mapHeaderSection : Value :=
  sectionByName "header" (.map [])

def nonStringPropertiesBody : Value :=
  .list [
    .ulong 77,
    .binary #[9, 8],
    .string "orders",
    .string "subject",
    .string "replies",
    .uuid #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
  ]

def nullPropertiesBody : Value :=
  .list [.string "id", .null, .null, .null, .null, .null, .null]

def applicationPropertiesFixtureBody : Value :=
  .map [
    (.string "string-key", .string "text"),
    (.string "uint-key", .uint 7),
    (.string "ulong-key", .ulong 9),
    (.string "long-key", .long (-3)),
    (.string "boolean-key", .boolean true),
    (.string "binary-key", .binary #[1, 2, 3]),
    (.string "null-key", .null)
  ]

def applicationPropertiesMixedKeyBody : Value :=
  .map [
    (.symbol "string-key", .string "symbol-value"),
    (.string "string-key", .string "string-value"),
    (.ulong 5, .string "ulong-key-value"),
    (.uint 5, .string "uint-key-value")
  ]

def annotationDeliveryBody : Value :=
  .map [
    (.symbol "symbol-key", .ulong 42),
    (.ulong 9223372036854775808, .string "reserved key"),
    (.ulong 5, .boolean true),
    (.string "string-key", .string "string-value"),
    (.uint 5, .uint 55),
    (.long 5, .long (-55)),
    (.symbol "null-key", .null)
  ]

def annotationMessageBody : Value :=
  .map [
    (.ulong 99, .symbol "annotation value"),
    (.symbol "x-message-key", .int (-7)),
    (.symbol "symbol-key", .string "message-value"),
    (.ulong 5, .null)
  ]

def dataSection : Value := sectionByName "data" dataBody

def headerSection : Value := sectionByName "header" headerBody

def propertiesSection : Value := sectionByName "properties" propertiesBody

def applicationPropertiesSection : Value :=
  sectionByName "application-properties" applicationPropertiesBody

def applicationPropertiesFixtureSection : Value :=
  sectionByName "application-properties" applicationPropertiesFixtureBody

def applicationPropertiesMixedKeySection : Value :=
  sectionByName "application-properties" applicationPropertiesMixedKeyBody

def annotationDeliverySection : Value :=
  sectionByName "delivery-annotations" annotationDeliveryBody

def annotationMessageSection : Value :=
  sectionByName "message-annotations" annotationMessageBody

def symbolicHeaderMessage : Message := ⟨[symbolicHeaderSection]⟩

def duplicateHeaderMessage : Message := ⟨[duplicateHeaderFirst, duplicateHeaderSecond]⟩

def mapHeaderMessage : Message := ⟨[mapHeaderSection]⟩

def shortHeaderMessage : Message := ⟨[shortHeaderSection]⟩

def nullHeaderMessage : Message := ⟨[nullPlaceholderHeaderSection]⟩

def explicitNullHeaderMessage : Message := ⟨[explicitNullHeaderSection]⟩

def zeroHeaderMessage : Message := ⟨[zeroHeaderSection]⟩

def emptyHeaderMessage : Message := ⟨[emptyHeaderSection]⟩

def dataOnlyMessage : Message := ⟨[dataSection]⟩

def nonStringPropertiesMessage : Message :=
  ⟨[sectionByName "properties" nonStringPropertiesBody]⟩

def nullPropertiesMessage : Message :=
  ⟨[sectionByName "properties" nullPropertiesBody]⟩

def applicationPropertiesFixtureMessage : Message :=
  ⟨[applicationPropertiesFixtureSection]⟩

def applicationPropertiesMixedKeyMessage : Message :=
  ⟨[applicationPropertiesMixedKeySection]⟩

def annotationFixtureMessage : Message :=
  ⟨[annotationDeliverySection, annotationMessageSection]⟩

def checkSectionFound (label : String) (expected actual : Option Value) : Finding :=
  checkOptionValue label expected actual

/-- PC1–PC5: descriptor resolution, raw field/header/properties/application-property and
annotation accessors, and their bindings over the freeform round trip. -/
def accessorFindings (sections : List Value) : List Finding :=
  let standardMessage : Message := ⟨sections⟩
  let descriptorFindings := (List.range standardSectionNames.length).map fun index =>
    let name := standardSectionNames.getD index ""
    checkSectionFound s!"sectionByDescriptor? finds standard {name}"
      sections[index]? (sectionByDescriptor? standardMessage name)
  let pc1 := descriptorFindings ++ [
    checkOptionValue "sectionByDescriptor? matches symbolic header descriptor"
      (some symbolicHeaderSection) (sectionByDescriptor? symbolicHeaderMessage "header"),
    checkOptionValue "sectionByDescriptor? returns the first duplicate in wire order"
      (some duplicateHeaderFirst) (sectionByDescriptor? duplicateHeaderMessage "header"),
    checkBool "duplicate sections remain in message.sections"
      (duplicateHeaderMessage.sections.length == 2)
      s!"sections length {duplicateHeaderMessage.sections.length}",
    checkOptionValue "duplicate sections retain the second section"
      (some duplicateHeaderSecond) duplicateHeaderMessage.sections[1]?,
    checkOptionValue "sectionByDescriptor? unknown type name is none"
      none (sectionByDescriptor? standardMessage "no-such-type"),
    checkOptionValue "sectionByDescriptor? absent section is none"
      none (sectionByDescriptor? dataOnlyMessage "header"),
    checkOptionValue "sectionField? unknown field name is none"
      none (sectionField? standardMessage "header" "redelivered"),
    checkOptionValue "sectionField? unmapped field name is none"
      none (sectionField? standardMessage "header" "bogus"),
    checkOptionValue "sectionField? field of another owner is none"
      none (sectionField? standardMessage "properties" "delivery-count"),
    checkOptionValue "sectionField? non-list body is none"
      none (sectionField? mapHeaderMessage "header" "durable"),
    checkOptionValue "sectionField? truncated list omits trailing field"
      none (sectionField? shortHeaderMessage "header" "delivery-count"),
    checkOptionValue "sectionField? explicit null placeholder is none"
      none (sectionField? explicitNullHeaderMessage "header" "ttl"),
    checkOptionValue "sectionField? header durable" (some (.boolean true))
      (sectionField? standardMessage "header" "durable"),
    checkOptionValue "sectionField? header priority" (some (.ubyte 7))
      (sectionField? standardMessage "header" "priority"),
    checkOptionValue "sectionField? header ttl" (some (.uint 30000))
      (sectionField? standardMessage "header" "ttl"),
    checkOptionValue "sectionField? header first-acquirer" (some (.boolean false))
      (sectionField? standardMessage "header" "first-acquirer"),
    checkOptionValue "sectionField? header delivery-count" (some (.uint 3))
      (sectionField? standardMessage "header" "delivery-count"),
    checkOptionValue "sectionField? symbolic header field"
      (some (.uint 3)) (sectionField? symbolicHeaderMessage "header" "delivery-count")
  ]
  let pc2 := [
    checkOptionValue "headerDeliveryCount? absent header is none"
      none (headerDeliveryCount? dataOnlyMessage),
    checkOptionValue "headerFirstAcquirer? absent header is none"
      none (headerFirstAcquirer? dataOnlyMessage),
    checkOptionValue "headerDeliveryCount? empty message is none"
      none (headerDeliveryCount? ⟨[]⟩),
    checkOptionValue "headerFirstAcquirer? empty message is none"
      none (headerFirstAcquirer? ⟨[]⟩),
    checkOptionValue "headerDeliveryCount? null placeholders are none"
      none (headerDeliveryCount? nullHeaderMessage),
    checkOptionValue "headerFirstAcquirer? null placeholders are none"
      none (headerFirstAcquirer? nullHeaderMessage),
    checkOptionValue "headerDeliveryCount? empty header list is none (no default)"
      none (headerDeliveryCount? emptyHeaderMessage),
    checkOptionValue "headerFirstAcquirer? empty header list is none (no default)"
      none (headerFirstAcquirer? emptyHeaderMessage),
    checkOptionValue "headerDeliveryCount? present uint 0 is some"
      (some (.uint 0)) (headerDeliveryCount? zeroHeaderMessage),
    checkOptionValue "headerFirstAcquirer? present boolean false is some"
      (some (.boolean false)) (headerFirstAcquirer? zeroHeaderMessage),
    checkOptionValue "headerDeliveryCount? existing header fixture"
      (some (.uint 3)) (headerDeliveryCount? standardMessage),
    checkOptionValue "headerFirstAcquirer? existing header fixture"
      (some (.boolean false)) (headerFirstAcquirer? standardMessage)
  ]
  let pc3 := [
    checkOptionValue "propertiesField? content-type is symbol"
      (some (.symbol "application/json"))
      (propertiesField? standardMessage "content-type"),
    checkOptionValue "propertiesField? content-encoding is symbol"
      (some (.symbol "identity"))
      (propertiesField? standardMessage "content-encoding"),
    checkOptionValue "propertiesField? existing group-sequence"
      (some (.uint 5))
      (propertiesField? standardMessage "group-sequence"),
    checkOptionValue "propertiesField? non-string message-id keeps ulong"
      (some (.ulong 77))
      (propertiesField? nonStringPropertiesMessage "message-id"),
    checkOptionValue "propertiesField? non-string user-id keeps binary"
      (some (.binary #[9, 8]))
      (propertiesField? nonStringPropertiesMessage "user-id"),
    checkOptionValue "propertiesField? non-string correlation-id keeps uuid"
      (some (.uuid #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]))
      (propertiesField? nonStringPropertiesMessage "correlation-id"),
    checkOptionValue "propertiesField? explicit null field is none"
      none (propertiesField? nullPropertiesMessage "content-type"),
    checkOptionValue "propertiesField? omitted trailing field is none"
      none (propertiesField? nullPropertiesMessage "reply-to-group-id"),
    checkOptionValue "propertiesField? absent section is none"
      none (propertiesField? dataOnlyMessage "content-type"),
    checkOptionValue "propertiesField? unknown field is none"
      none (propertiesField? standardMessage "bogus"),
    checkOptionValue "applicationProperty? string value"
      (some (.string "text"))
      (applicationProperty? applicationPropertiesFixtureMessage "string-key"),
    checkOptionValue "applicationProperty? uint value"
      (some (.uint 7))
      (applicationProperty? applicationPropertiesFixtureMessage "uint-key"),
    checkOptionValue "applicationProperty? ulong value"
      (some (.ulong 9))
      (applicationProperty? applicationPropertiesFixtureMessage "ulong-key"),
    checkOptionValue "applicationProperty? long value"
      (some (.long (-3)))
      (applicationProperty? applicationPropertiesFixtureMessage "long-key"),
    checkOptionValue "applicationProperty? boolean value"
      (some (.boolean true))
      (applicationProperty? applicationPropertiesFixtureMessage "boolean-key"),
    checkOptionValue "applicationProperty? binary value"
      (some (.binary #[1, 2, 3]))
      (applicationProperty? applicationPropertiesFixtureMessage "binary-key"),
    checkOptionValue "applicationProperty? present null map value is some null"
      (some .null)
      (applicationProperty? applicationPropertiesFixtureMessage "null-key"),
    checkOptionValue "applicationProperty? absent key is none"
      none (applicationProperty? applicationPropertiesFixtureMessage "absent"),
    checkOptionValue "applicationProperty? absent section is none"
      none (applicationProperty? dataOnlyMessage "string-key"),
    checkOptionValue "applicationProperty? string key wins over symbol key"
      (some (.string "string-value"))
      (applicationProperty? applicationPropertiesMixedKeyMessage "string-key"),
    checkOptionValue "applicationProperty? symbol key is not a string key"
      none (applicationProperty? applicationPropertiesMixedKeyMessage "5")
  ]
  let pc4 := [
    checkOptionValue "annotation? delivery symbol key"
      (some (.ulong 42))
      (annotation? annotationFixtureMessage .delivery (.symbol "symbol-key")),
    checkOptionValue "annotation? delivery reserved-range ulong key"
      (some (.string "reserved key"))
      (annotation? annotationFixtureMessage .delivery (.ulong 9223372036854775808)),
    checkOptionValue "annotation? delivery ulong key does not match uint key"
      (some (.boolean true))
      (annotation? annotationFixtureMessage .delivery (.ulong 5)),
    checkOptionValue "annotation? delivery symbol key does not match string key"
      none (annotation? annotationFixtureMessage .delivery (.symbol "string-key")),
    checkOptionValue "annotation? delivery absent key is none"
      none (annotation? annotationFixtureMessage .delivery (.symbol "absent")),
    checkOptionValue "annotation? delivery present null map value is some null"
      (some .null)
      (annotation? annotationFixtureMessage .delivery (.symbol "null-key")),
    checkOptionValue "annotation? message ulong key"
      (some (.symbol "annotation value"))
      (annotation? annotationFixtureMessage .message (.ulong 99)),
    checkOptionValue "annotation? message symbol key"
      (some (.int (-7)))
      (annotation? annotationFixtureMessage .message (.symbol "x-message-key")),
    checkOptionValue "annotation? message present null map value is some null"
      (some .null)
      (annotation? annotationFixtureMessage .message (.ulong 5)),
    checkOptionValue "annotation? message absent key is none"
      none (annotation? annotationFixtureMessage .message (.symbol "absent")),
    checkOptionValue "annotation? delivery section absent is none"
      none (annotation? dataOnlyMessage .delivery (.symbol "symbol-key")),
    checkOptionValue "annotation? message section absent is none"
      none (annotation? dataOnlyMessage .message (.ulong 99)),
    checkOptionValue "annotation? delivery map lookup does not use message keys"
      none (annotation? annotationFixtureMessage .delivery (.ulong 99))
  ]
  let pc5 :=
    match roundTrip sections with
    | .error message => [
        { label := "accessors over standard round trip", passed := false,
          detail := s!"the public round trip returned no sections: {message}" }]
    | .ok decoded =>
      let decodedMessage : Message := ⟨decoded⟩
      [
        checkBool "standard round trip preserves every value under accessors"
          (decodedMessage == standardMessage)
          "decoded sections differ from the encoded sections",
        checkOptionValue "decoded headerDeliveryCount?"
          (some (.uint 3)) (headerDeliveryCount? decodedMessage),
        checkOptionValue "decoded headerFirstAcquirer?"
          (some (.boolean false)) (headerFirstAcquirer? decodedMessage),
        checkOptionValue "decoded propertiesField? content-type"
          (some (.symbol "application/json"))
          (propertiesField? decodedMessage "content-type"),
        checkOptionValue "decoded propertiesField? content-encoding"
          (some (.symbol "identity"))
          (propertiesField? decodedMessage "content-encoding"),
        checkOptionValue "decoded applicationProperty? string"
          (some (.string "value"))
          (applicationProperty? decodedMessage "x-app-key"),
        checkOptionValue "decoded applicationProperty? int"
          (some (.int 17))
          (applicationProperty? decodedMessage "count"),
        checkOptionValue "decoded annotation? delivery symbol key"
          (some (.ulong 42))
          (annotation? decodedMessage .delivery (.symbol "x-opt-sequence-number")),
        checkOptionValue "decoded annotation? delivery ulong key"
          (some (.string "reserved key"))
          (annotation? decodedMessage .delivery (.ulong 12345)),
        checkOptionValue "decoded annotation? message ulong key"
          (some (.symbol "annotation value"))
          (annotation? decodedMessage .message (.ulong 99)),
        checkOptionValue "decoded annotation? message symbol key"
          (some (.int (-7)))
          (annotation? decodedMessage .message (.symbol "x-message-key"))
      ] ++
      let typedSections : List Value := [
        headerSection,
        sectionByName "properties" nonStringPropertiesBody,
        applicationPropertiesFixtureSection,
        annotationDeliverySection,
        annotationMessageSection,
        unknownSection,
        dataSection
      ]
      let typedMessage : Message := ⟨typedSections⟩
      match roundTrip typedSections with
      | .error message => [
          { label := "typed fixture round trip with unknown section", passed := false,
            detail := s!"the public round trip returned no sections: {message}" }]
      | .ok decodedTyped =>
        let decodedTypedMessage : Message := ⟨decodedTyped⟩
        [
          checkBool "typed fixture round trip preserves unknown described section"
            (decodedTypedMessage == typedMessage)
            "decoded typed sections differ from the encoded sections",
          checkOptionValue "decoded typed propertiesField? message-id ulong"
            (some (.ulong 77))
            (propertiesField? decodedTypedMessage "message-id"),
          checkOptionValue "decoded typed propertiesField? correlation-id uuid"
            (some (.uuid #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]))
            (propertiesField? decodedTypedMessage "correlation-id"),
          checkOptionValue "decoded typed applicationProperty? ulong"
            (some (.ulong 9))
            (applicationProperty? decodedTypedMessage "ulong-key"),
          checkOptionValue "decoded typed applicationProperty? long"
            (some (.long (-3)))
            (applicationProperty? decodedTypedMessage "long-key"),
          checkOptionValue "decoded typed applicationProperty? null map value"
            (some .null)
            (applicationProperty? decodedTypedMessage "null-key"),
          checkOptionValue "decoded typed annotation? reserved-range ulong"
            (some (.string "reserved key"))
            (annotation? decodedTypedMessage .delivery (.ulong 9223372036854775808)),
          checkOptionValue "decoded typed annotation? null map value"
            (some .null)
            (annotation? decodedTypedMessage .message (.ulong 5)),
          checkOptionValue "decoded typed unknown section retained at index 5"
            (some unknownSection) decodedTyped[5]?
        ]
  pc1 ++ pc2 ++ pc3 ++ pc4 ++ pc5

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
        ++ encodeNonSectionFindings
        ++ accessorFindings sections)

end SpecAMQP.Client.Test

/-- The module's entry point: `lean --run` looks for a root `main`. -/
def main : IO UInt32 := SpecAMQP.Client.Test.main
