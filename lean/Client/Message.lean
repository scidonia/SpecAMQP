import Generated.Oasis.Fields
import Generated.Oasis.Types
import Spec.Codec

/-!
# The client's freeform message model

AMQP 1.0 message format 0 defines a message as an ordered sequence of *sections*, and
every section is a described value: a descriptor naming its type, then the type's body
(OASIS Part 3, message-format). `Spec.Message` reads that sequence against the declared
surface: it resolves each descriptor to one of the nine section types, applies the
endpoint's annotation policy, checks each body against the declared fields, and refuses
what neither the surface nor the policy admits.

A client that transports a message cannot restrict itself to what the local endpoint
understands. A forwarding intermediary preserves sections it does not inspect, a peer may
send a described type from a newer or private extension, and the annotation sections are
extensible by design: their keys include symbols any peer may define and ulongs in the
reserved range. This module therefore keeps each section as the complete
`Spec.Codec.Value` the codec read — the descriptor *and* the body, with the descriptor
unresolved — in wire order.

The model is deliberately freeform. It does not resolve descriptors, does not interpret
field lists or annotation maps, and imposes no section order: those are the typed
layer's rules, and a reader here that applied them, or that dropped a descriptor it did
not recognise, would lose exactly the data this layer exists to carry. Every body form
is representable because `Spec.Codec.Value` is: `data` is a binary, `amqp-sequence` a
list, `amqp-value` any value.

## Round trip

`decodeMessage (encodeMessage message)` returns a message whose sections are the same
values, in the same order. The comparison is `Spec.Codec.sameValue` (the `BEq Value`
instance), not byte identity: the codec writes the narrowest form of each value, so an
encoding accepted from a peer need not be reproduced octet for octet by the client's
re-encoding. What is preserved is the value: the descriptor, the body, a map's pair
order, every annotation key, and every described type — including one the declared
surface does not name.

## Raw accessors

A reader that wants a standard header, properties, or annotation fact without resolving the
whole message can use the raw accessors below. They resolve a section by the declared type
name through the generated descriptor table, matching either the generated ulong code or the
declared symbolic descriptor name, and return the first matching section in wire order
without merging duplicates. A declared field of a list-bodied section is located by its
generated field table entry; an application-properties or annotation map entry is located by
its key value.

Every accessor returns the decoded `Spec.Codec.Value` exactly as the codec read it. No
constructor is coerced, no declared default is applied (an absent `header` `delivery-count`
is `none`, not `some (.uint 0)`), and there is no `redelivered` header field or attempt-count
convention: the AMQP 1.0 header has none. Present and absent are distinct: a present
`.uint 0` or `.boolean false` field is `some`, an omitted or explicit `.null` field-list
entry is `none`, and an entry in a map whose key is present with a `.null` value is
`some .null` because the key itself was carried.
-/

namespace SpecAMQP.Client

open SpecAMQP.Harness (Octets)
open SpecAMQP.Spec.Codec (Value Refusal decodeValue encodeValue refusal typeName)
open SpecAMQP.Generated.Oasis (descriptorOf fields)

/-- A message: its sections in wire order, each held as the complete described value the
codec read. The descriptor stays in the value rather than becoming a resolved section
kind, so a section the declared surface does not name survives the round trip. -/
structure Message where
  sections : List Value
deriving Repr

/-- Two messages are the same message when their sections are the same values in the
same order. `Spec.Codec.sameValue` is the value comparison the codec itself uses, so a
map's pair order and a described value's descriptor/body relation are part of it. -/
instance : BEq Message := ⟨fun left right => left.sections == right.sections⟩

/-- Whether a value is a message section: a described value, whatever its descriptor
names. The descriptor is deliberately not resolved, because the declared surface does
not name every described type a peer may send, and such a section is one to preserve
rather than to refuse. -/
def isSection (value : Value) : Bool :=
  match value with
  | .described _ _ => true
  | _ => false

/-- One section's octets: the value codec's encoding of the complete described value, in
the narrowest form the declared surface offers. A value that is not a described value is
refused rather than written, because a message section is a described value and octets
this module wrote would otherwise be octets its own reader refuses. -/
def encodeSection (sec : Value) : Except Refusal Octets :=
  if isSection sec then encodeValue sec
  else
    .error (refusal "malformed"
      s!"a message section is a described value and the value is a {typeName sec}")

/-- A message's octets: its sections' encodings, concatenated in wire order. -/
def encodeMessage (message : Message) : Except Refusal Octets := do
  let parts ← message.sections.mapM encodeSection
  return parts.foldl (· ++ ·) #[]

/-- Read sections until the octets are spent. `fuel` is the octet count plus one: every
section consumes at least one octet, so a well-formed payload is never cut short by the
budget, and the recursion is structurally total on the budget rather than on a claim
about how many octets a value spends. -/
private def decodeSections (fuel : Nat) (bytes : Octets) (offset : Nat)
    (reversed : List Value) : Except Refusal (List Value) :=
  match fuel with
  | 0 =>
    .error (refusal "truncated"
      s!"the message does not end between sections: {bytes.size - offset} octet(s) \
        remain at offset {offset}")
  | fuel + 1 =>
    if offset ≥ bytes.size then .ok reversed.reverse
    else
      match decodeValue (bytes.extract offset bytes.size) with
      | .error reason => .error reason
      | .ok (value, consumed) =>
        if consumed = 0 then
          .error (refusal "malformed"
            s!"the value at offset {offset} consumed no octets")
        else if !isSection value then
          .error (refusal "malformed"
            s!"a message section is a described value and the value at offset {offset} \
              is a {typeName value}")
        else decodeSections fuel bytes (offset + consumed) (value :: reversed)

/-- Decode a message: its sections in wire order, each as the complete described value
the codec read. Every top-level value must be a described value, which is what makes the
result a message rather than a concatenation of arbitrary values; the descriptor itself
is not resolved, so an unknown or private described type is read like any other. -/
def decodeMessage (bytes : Octets) : Except Refusal Message :=
  (decodeSections (bytes.size + 1) bytes 0 []).map (fun sections => ⟨sections⟩)

/-- The two annotation sections a message can carry. -/
inductive AnnotationSection where
  | delivery
  | message
deriving Repr, DecidableEq

/-- A raw annotation key: the two key forms AMQP admits for annotations. -/
inductive AnnotationKey where
  | symbol (text : String)
  | ulong (code : Nat)
deriving Repr, DecidableEq

/-- The complete described section whose descriptor resolves to the declared section type
named `typeName` — its generated ulong code or declared symbolic descriptor name — first in
wire order, or `none` when the type name is not declared or no section carries its
descriptor. The section is returned as the codec read it; duplicates are not merged. -/
def sectionByDescriptor? (message : Message) (typeName : String) : Option Value :=
  match descriptorOf typeName with
  | none => none
  | some descriptor =>
    let code := descriptor.domain * 2 ^ 32 + descriptor.code
    message.sections.find? fun
      | .described (.ulong n) _ => n == code
      | .described (.symbol text) _ => text == descriptor.name
      | _ => false

/-- The raw value of a declared field of a list-bodied section, resolved by the generated
field table's owner and field name. An absent section, an unknown field name, a non-list
body, a list shorter than the field's 1-based index, and an explicit `.null` at that index
all yield `none`; any other value is returned unchanged. -/
def sectionField? (message : Message) (typeName fieldName : String) : Option Value :=
  match fields.find? (fun entry => entry.owner == typeName && entry.name == fieldName) with
  | none => none
  | some field =>
    match sectionByDescriptor? message typeName with
    | some (.described _ (.list items)) =>
      match items.drop (field.index - 1) with
      | [] => none
      | .null :: _ => none
      | value :: _ => some value
    | _ => none

/-- The raw header `delivery-count` value, `some` only when the field is present and non-null
(including `.uint 0`); no declared default is applied. -/
def headerDeliveryCount? (message : Message) : Option Value :=
  sectionField? message "header" "delivery-count"

/-- The raw header `first-acquirer` value, `some` only when the field is present and non-null
(including `.boolean false`); no declared default is applied. -/
def headerFirstAcquirer? (message : Message) : Option Value :=
  sectionField? message "header" "first-acquirer"

/-- The raw value of a declared standard properties field by field name. -/
def propertiesField? (message : Message) (fieldName : String) : Option Value :=
  sectionField? message "properties" fieldName

/-- The raw value of an application-properties string key, or `none` when the section, map
body, or key is absent; a present key whose value is `.null` is `some .null`. Only a string
key matches. -/
def applicationProperty? (message : Message) (key : String) : Option Value :=
  match sectionByDescriptor? message "application-properties" with
  | some (.described _ (.map pairs)) =>
    (pairs.find? fun (k, _) => k == .string key).map Prod.snd
  | _ => none

/-- The raw value of a delivery or message annotation for a symbol or ulong key, matching
the exact key constructor only; `none` when the section, map body, or key is absent. A
present key whose value is `.null` is `some .null`. -/
def annotation? (message : Message) (sectionKind : AnnotationSection)
    (key : AnnotationKey) : Option Value :=
  let typeName := match sectionKind with
    | .delivery => "delivery-annotations"
    | .message => "message-annotations"
  let wireKey := match key with
    | .symbol text => Value.symbol text
    | .ulong code => Value.ulong code
  match sectionByDescriptor? message typeName with
  | some (.described _ (.map pairs)) =>
    (pairs.find? fun (k, _) => k == wireKey).map Prod.snd
  | _ => none

end SpecAMQP.Client
