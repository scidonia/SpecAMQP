import Client.Message
import Generated.Oasis.Types
import Spec.Codec

/-!
# Publish message builder for the LeanIn client

This module builds the freeform `SpecAMQP.Client.Message` for a publish-only
message: a string `message-id` and symbol `content-type` `application/json` in
the `properties` section, optional `application-properties` carrying string and
ulong values in caller order, and one `data` section holding the UTF-8 bytes of
the message body.

* `ApplicationPropertyValue` is the value of one application property: a string
  or a ulong.
* `PublishMessage` carries the message-id, the application properties in caller
  order, and the body text.
* `buildMessage` builds the message sections in wire order, resolving each
  section descriptor through the generated descriptor table rather than writing
  a descriptor literal, and leaves every section in its freeform
  `Spec.Codec.Value` form.

The builder performs no typed resolution, defaulting, reordering, or mutation of
any section; the `application-properties` section is omitted when the property
list is empty.
-/

namespace AmqpLeanIn.Publish

open SpecAMQP.Spec.Codec (Value)
open SpecAMQP.Generated.Oasis (descriptorOf)

/-- The value of one application property: a string or a ulong. -/
inductive ApplicationPropertyValue where
  /-- A string value. -/
  | string (value : String)
  /-- A ulong value. -/
  | ulong (value : Nat)
deriving Repr, BEq, DecidableEq

/-- A publish-only message: a string message-id, application properties in caller
order, and a body text written as UTF-8 in the data section. -/
structure PublishMessage where
  /-- The `message-id` properties field. -/
  messageId : String
  /-- The application properties, in caller order. -/
  applicationProperties : List (String × ApplicationPropertyValue) := []
  /-- The message body, written as one UTF-8 data section. -/
  body : String
deriving Repr

/-- A section as a described value whose descriptor is resolved from the generated
descriptor table for the declared section name. A name the table does not declare
still yields a total described value with a symbolic descriptor, so the builder is
total for every input; the table declares the three section names the builder uses
and carries their ulong codes. -/
private def describedSection (typeName : String) (body : Value) : Value :=
  match descriptorOf typeName with
  | some descriptor =>
    .described (.ulong (descriptor.domain * 2 ^ 32 + descriptor.code)) body
  | none => .described (.symbol typeName) body

/-- One application property as a map pair: a string key and a string or ulong
value. -/
private def propertyPair (property : String × ApplicationPropertyValue) : Value × Value :=
  let key : Value := .string property.1
  let value : Value :=
    match property.2 with
    | .string text => .string text
    | .ulong n => .ulong n
  (key, value)

/-- Build the freeform `SpecAMQP.Client.Message` for a publish-only message. The
sections are in wire order: `properties` always, with eight fields in declared
order (`message-id`, `user-id`, `to`, `subject`, `reply-to`, `correlation-id`,
`content-type`, `content-encoding`); `application-properties` only when the
property list is non-empty, preserving caller order; and `data` always, holding
the UTF-8 bytes of the body. No section is resolved, defaulted, or reordered, and
the freeform value form is preserved. -/
def buildMessage (message : PublishMessage) : SpecAMQP.Client.Message :=
  let properties : Value :=
    describedSection "properties"
      (.list [ .string message.messageId, .null, .null, .null, .null, .null,
               .symbol "application/json", .null ])
  let applicationProperties : List Value :=
    if message.applicationProperties.isEmpty then []
    else
      [ describedSection "application-properties"
          (.map (message.applicationProperties.map propertyPair)) ]
  let data : Value :=
    describedSection "data" (.binary message.body.toUTF8.data)
  { sections := [properties] ++ applicationProperties ++ [data] }

end AmqpLeanIn.Publish
