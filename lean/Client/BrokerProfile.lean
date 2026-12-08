import Spec.Codec

/-!
# The generic broker-profile interface

A broker profile is the pure policy that turns a client's logical addressing and its
AMQP values into one broker's conventions. RabbitMQ and Service Bus are the two profiles
this repository plans; their mappings differ, and neither belongs here. What is fixed
here is the shared interface those mappings implement:

* `Address` — a logical address as path segments. The profile decides what the segments
  mean and how they are rendered; this module spells no broker's syntax and no
  percent-encoding.
* `AddressRole` — whether the address names the link's target or its source.
* `Mechanism` and `Authentication` — the mechanisms a server offered and the profile's
  selection among them, including the claims-based route a profile may choose instead.
* `Annotation` — one AMQP annotation, keyed by the symbol a broker convention uses.
* `Outcome` — the disposition vocabulary a profile maps onto.
* `Capability` and `Capabilities` — the profile-level features a profile declares, read
  only through `Capabilities.supports`.

`Capabilities` has a hidden representation: the list a set carries is private to this
module, with no public field or projection, and `Capabilities.supports` queries a given
set. The feature set is descriptive metadata, not an authority token: `empty`, `ofList`,
and `union` are public, so any set can be constructed, but constructing another set does
not change the set any `BrokerProfile` instance declares and grants no authority.
Authentication is the SASL dialogue's business.

Every operation in the interface is a pure function of values. None opens a socket,
reads a credential, consults a clock, or writes a frame.

What this module deliberately does not do: it does not choose a broker's address syntax,
its annotation names, or its outcome mapping — those are the profiles' own modules. It
does not construct credentials or run an authentication exchange; it selects a route from
what a server offered. And it does not send anything: an effect that puts octets on the
wire belongs to the engine, not to the profile.
-/

namespace SpecAMQP.Client.BrokerProfile

/-- A logical address, as the ordered, unencoded path segments a profile renders.

The segments are not a string and not an encoded path: separators, escaping, and the
meaning of each segment are the profile's. A profile that needs two levels of naming uses
two segments rather than a second address type, so the interface stays one shape for
every broker. -/
structure Address where
  segments : List String
deriving Repr, BEq, DecidableEq

/-- Which end of a link an address names. -/
inductive AddressRole where
  | target
  | source
deriving Repr, BEq, DecidableEq

/-- One SASL mechanism a server offered, by the symbol the `sasl-mechanisms` frame
carries. Mechanism names are compared octet for octet; no clause makes them
case-insensitive. -/
structure Mechanism where
  name : String
deriving Repr, BEq, DecidableEq

/-- The profile's authentication choice for the mechanisms a server offered.

`sasl` names the mechanism the profile selected from that offer. `cbs` selects
claims-based security, which is an AMQP-layer exchange rather than a SASL mechanism, so a
profile that uses it says so rather than presenting it as a SASL name. `none` means the
profile can use none of what was offered, which a caller reports as an authentication
failure rather than retrying silently. -/
inductive Authentication where
  | sasl (mechanism : Mechanism)
  | cbs
  | none
deriving Repr, BEq, DecidableEq

/-- One annotation a profile adds: the key a broker convention names, and the AMQP value
it carries. The value is the specification's own value language, so a profile's
annotation is the wire value rather than a string a later layer has to parse. -/
structure Annotation where
  key : String
  value : SpecAMQP.Spec.Codec.Value
deriving Repr

/-- A delivery outcome, in the disposition vocabulary. `modified` carries the two flags
the AMQP outcome is defined by, so a profile that maps to it states both rather than
losing one. -/
inductive Outcome where
  | accepted
  | rejected
  | released
  | modified (deliveryFailed : Bool) (undeliverableHere : Bool)
deriving Repr, BEq, DecidableEq

/-- A profile's refusal to render or select: a message naming what the profile could not
do. It carries no frame and no protocol condition; a refusal on the wire belongs to the
layer that speaks the protocol. -/
structure ProfileError where
  message : String
deriving Repr, BEq, DecidableEq

/-- A profile-level feature a consumer may ask a profile about.

These are the interface's own capabilities, not a wire encoding. A profile answers `true`
only where it implements the behavior behind the name, and `false` otherwise, so a caller
that needs a feature asks rather than guessing from a broker's name. -/
inductive Capability where
  | sourceAddress
  | targetAddress
  | annotations
  | transactions
  | deferredSettlement
  | scheduledEnqueue
  | messageFilters
deriving Repr, BEq, DecidableEq

/-- The capability set's representation. The public `Capabilities` below names the
type, but this `private structure` is only a convention: an external `cases` can
eliminate it and read the list. -/
private structure CapabilitiesImpl where
  supported : List Capability

/-- The capabilities a profile declares.

The representation is not a public field or projection: `Capabilities.supports` queries
a given set. It is not sealed, though - Lean's `cases` can still eliminate the private
structure from an external module - so the list is externally readable. The feature set
is descriptive metadata, not an authority token — `empty`, `ofList`, and `union` are public
and construct any set, but building another set does not change the set a
`BrokerProfile` instance declares and grants no authority. -/
def Capabilities : Type := CapabilitiesImpl

namespace Capabilities

/-- A profile that supports nothing. -/
def empty : Capabilities := { supported := [] }

/-- The capability set named by a profile definition. -/
def ofList (capabilities : List Capability) : Capabilities :=
  { supported := capabilities }

/-- The union of two capability sets: a profile that composes its features from more than
one declaration. -/
def union (left right : Capabilities) : Capabilities :=
  { supported := left.supported ++ right.supported }

/-- Whether a profile supports a capability. This is the read-only query the interface
exposes; the set itself stays behind it. -/
def supports (capabilities : Capabilities) (capability : Capability) : Bool :=
  capabilities.supported.contains capability

end Capabilities

/-- The shared interface a broker profile implements.

`Profile` is the profile's own marker type — the RabbitMQ profile and the Service Bus
profile each supply one — so the operations are values over that profile rather than a
broker name every consumer branches on.

Every method is pure. `renderAddress` refuses an address it cannot render with a
`ProfileError` rather than producing a string that would be wrong on the wire.
`selectAuthentication` receives the mechanisms a server actually offered and answers
`none` when it can use none of them. `annotate` adds the profile's required annotations
to the ones already present. `mapOutcome` applies the profile's disposition policy.
`capabilities` is the profile's declared feature set, queried through `supports`. -/
class BrokerProfile (Profile : Type) where
  /-- The profile's stable name, for diagnostics. -/
  name : Profile → String
  /-- Render a logical address as the profile's target or source address string. -/
  renderAddress : Profile → Address → AddressRole → Except ProfileError String
  /-- Select an authentication route from the mechanisms a server offered. -/
  selectAuthentication : Profile → List Mechanism → Authentication
  /-- Add the annotations the profile requires to the ones already present. -/
  annotate : Profile → List Annotation → List Annotation
  /-- Apply the profile's disposition policy to an outcome. -/
  mapOutcome : Profile → Outcome → Outcome
  /-- The profile's declared capabilities. -/
  capabilities : Profile → Capabilities

/-- Whether a profile supports a capability. The only capability query a consumer needs;
the profile's set itself is not exposed. -/
def supports {Profile : Type} [BrokerProfile Profile] (profile : Profile)
    (capability : Capability) : Bool :=
  Capabilities.supports (BrokerProfile.capabilities profile) capability

end SpecAMQP.Client.BrokerProfile
