import Harness.Runner
import Spec.Codec

/-!
# The value codec's corpus vocabulary

The harness compares values in the corpus's own vocabulary, never between the
specification's representation and another artefact's, so these translations are the
whole of the value codec's corpus interface: a decoded value rendered, and a corpus
value read.

They live beside `Spec.Codec` rather than inside it because `Spec.Codec` is the
client-facing value layer: its `Value` domain and its readers and writers are what a
consumer of the specification needs, and rendering that domain as corpus JSON is not.
Keeping the corpus vocabulary here leaves `Spec.Codec` free of `Json` and of the
runner's executable, while every in-repository caller that speaks the corpus imports
this module for the translations.
-/

namespace SpecAMQP.Spec.Codec

open Lean
open SpecAMQP.Harness

mutual

/-- A value in the corpus vocabulary. -/
def toJson : Value → Json
  | .null => Json.mkObj [("type", "null")]
  | .boolean b => Json.mkObj [("type", "boolean"), ("value", b)]
  | .ubyte n => Json.mkObj [("type", "ubyte"), ("value", n)]
  | .ushort n => Json.mkObj [("type", "ushort"), ("value", n)]
  | .uint n => Json.mkObj [("type", "uint"), ("value", n)]
  | .ulong n => Json.mkObj [("type", "ulong"), ("value", n)]
  | .byte i => Json.mkObj [("type", "byte"), ("value", i)]
  | .short i => Json.mkObj [("type", "short"), ("value", i)]
  | .int i => Json.mkObj [("type", "int"), ("value", i)]
  | .long i => Json.mkObj [("type", "long"), ("value", i)]
  | .float bits => Json.mkObj [("type", "float"), ("hex", toHex bits)]
  | .double bits => Json.mkObj [("type", "double"), ("hex", toHex bits)]
  | .decimal32 bits => Json.mkObj [("type", "decimal32"), ("hex", toHex bits)]
  | .decimal64 bits => Json.mkObj [("type", "decimal64"), ("hex", toHex bits)]
  | .decimal128 bits => Json.mkObj [("type", "decimal128"), ("hex", toHex bits)]
  | .char codepoint => Json.mkObj [("type", "char"), ("codepoint", codepoint)]
  | .timestamp milliseconds =>
    Json.mkObj [("type", "timestamp"), ("milliseconds", milliseconds)]
  | .uuid bits => Json.mkObj [("type", "uuid"), ("hex", toHex bits)]
  | .binary payload => Json.mkObj [("type", "binary"), ("hex", toHex payload)]
  | .string text => Json.mkObj [("type", "string"), ("text", text)]
  | .symbol text => Json.mkObj [("type", "symbol"), ("text", text)]
  | .list items => Json.mkObj [("type", "list"), ("items", Json.arr (toJsonList items).toArray)]
  | .map pairs => Json.mkObj [("type", "map"), ("pairs", Json.arr (toJsonPairs pairs).toArray)]
  | .array constructor items =>
    Json.mkObj [("type", "array"), ("constructor", toHex #[constructor]),
                ("items", Json.arr (toJsonList items).toArray)]
  | .described descriptor value =>
    Json.mkObj [("type", "described"), ("descriptor", toJson descriptor),
                ("value", toJson value)]

/-- Items in order. -/
def toJsonList : List Value → List Json
  | [] => []
  | item :: rest => toJson item :: toJsonList rest

/-- A map's pairs, each a two-element array, in wire order. -/
def toJsonPairs : List (Value × Value) → List Json
  | [] => []
  | (key, value) :: rest => Json.arr #[toJson key, toJson value] :: toJsonPairs rest

end

/-- A payload the corpus carries as raw hex, at the length the wire format fixes for
the type. What such a vector pins down is the framing, so the payload is octets
rather than a number that could not hold them exactly. -/
def hexPayloadOf (json : Json) (width : Nat) (kind : String) : Except String Octets := do
  let bytes ← ofHex (← json.getObjValAs? String "hex")
  if bytes.size = width then .ok bytes
  else .error s!"a {kind} payload is {width} octet(s); the value gives {bytes.size}"

/-- A code point only where Unicode defines one. -/
def codePointOf (json : Json) : Except String Nat := do
  let codepoint ← json.getObjValAs? Nat "codepoint"
  if codepoint ≤ 1114111 then .ok codepoint
  else .error s!"{codepoint} is not a Unicode code point"

/-- The corpus's value vocabulary, read as this specification's values. `fuel` bounds
the nesting so the reading is total: a corpus value nested deeper than this is
malformed for the corpus's purposes, and a partial function would leave the
executable's behaviour undefined exactly where a corpus defect lives. -/
def valueOfJson (fuel : Nat) (json : Json) : Except String Value :=
  match fuel with
  | 0 => .error "the corpus value is nested too deeply"
  | fuel + 1 => do
    let kind ← json.getObjValAs? String "type"
    match kind with
    | "null" => .ok .null
    | "boolean" => .ok (.boolean (← json.getObjValAs? Bool "value"))
    | "ubyte" => .ok (.ubyte (← unsignedOf json 255))
    | "ushort" => .ok (.ushort (← unsignedOf json 65535))
    | "uint" => .ok (.uint (← unsignedOf json 4294967295))
    | "ulong" => .ok (.ulong (← unsignedOf json 18446744073709551615))
    | "byte" => .ok (.byte (← signedOf json 8))
    | "short" => .ok (.short (← signedOf json 16))
    | "int" => .ok (.int (← signedOf json 32))
    | "long" => .ok (.long (← signedOf json 64))
    | "float" => .ok (.float (← hexPayloadOf json 4 "float"))
    | "double" => .ok (.double (← hexPayloadOf json 8 "double"))
    | "decimal32" => .ok (.decimal32 (← hexPayloadOf json 4 "decimal32"))
    | "decimal64" => .ok (.decimal64 (← hexPayloadOf json 8 "decimal64"))
    | "decimal128" => .ok (.decimal128 (← hexPayloadOf json 16 "decimal128"))
    | "char" => .ok (.char (← codePointOf json))
    | "timestamp" => .ok (.timestamp (← json.getObjValAs? Int "milliseconds"))
    | "uuid" => .ok (.uuid (← hexPayloadOf json 16 "uuid"))
    | "binary" => .ok (.binary (← ofHex (← json.getObjValAs? String "hex")))
    | "string" => .ok (.string (← json.getObjValAs? String "text"))
    | "symbol" => .ok (.symbol (← json.getObjValAs? String "text"))
    | "list" => do
      let items ← json.getObjValAs? (Array Json) "items"
      return (.list (← items.toList.mapM (valueOfJson fuel)))
    | "array" => do
      let items ← json.getObjValAs? (Array Json) "items"
      let constructor ← ofHex (← json.getObjValAs? String "constructor")
      match constructor.toList with
      | [code] => return (.array code (← items.toList.mapM (valueOfJson fuel)))
      | _ => .error "an array's constructor is one octet"
    | "described" => do
      let descriptorJson ← json.getObjVal? "descriptor"
      let valueJson ← json.getObjVal? "value"
      let descriptor ← valueOfJson fuel descriptorJson
      let value ← valueOfJson fuel valueJson
      return (.described descriptor value)
    | "map" => do
      let pairsJson ← json.getObjValAs? (Array (Array Json)) "pairs"
      let pairs ← pairsJson.toList.mapM (fun pair =>
        match pair.toList with
        | [key, value] => .ok (key, value)
        | _ => .error "a map pair is two values")
      let values ← pairs.mapM (fun (key, value) => do
        let key' ← valueOfJson fuel key
        let value' ← valueOfJson fuel value
        return (key', value'))
      return (.map values)
    | other => .error s!"the corpus vocabulary has no value type '{other}'"

/-- The specification behind the corpus interface: `Spec.Value`'s classification and
`Generated.Oasis.Encodings`' declared surface, read and written.

The corpus interface is a refusal's *message* rather than the refusal: the harness reads
the class off the rendered detail for whichever artefact it is driving, so the class
travels in the message it has always led, byte for byte. A caller that wants the class as
a term — a proof, or the frame layer — reads it off `decodeValue`/`encodeValue`'s
`Refusal` instead. The corpus vocabulary's own reader (`valueOfJson` and the two payload
readers under it) keeps a plain `String` error: a corpus that spells no value type has no
wire refusal to class, and rendering one would invent a class for a defect of the corpus
rather than of the octets. -/
def specCodec : Codec where
  name := "specification"
  decode := fun bytes =>
    match decodeValue bytes with
    | .ok (value, consumed) => .ok (toJson value, consumed)
    | .error refusal => .error refusal.message
  encode := fun json => do
    let value ← valueOfJson 64 json
    match encodeValue value with
    | .ok octets => .ok octets
    | .error refusal => .error refusal.message

end SpecAMQP.Spec.Codec
