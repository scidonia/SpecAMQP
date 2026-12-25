import Client.State
import Client.BrokerProfile

/-!
# Compiled interface contract: the Client vocabulary

This module is a downstream consumer of `Client.State` and `Client.BrokerProfile`. It
imports only those two public modules and binds the promises a consumer relies on by
elaborating terms at the exact declared types: a declaration whose name, type, or
generic shape changed would stop this module from compiling. There is no runtime
behavior here — the compiler is the observer.

The representations that must stay hidden are probed negatively: the public constructors
and queries of the profile capability set are used, while a raw structure literal and a
direct read of its representation field are asserted to be rejected by the elaborator.
-/

namespace SpecAMQP.Client.Test.Interface

open SpecAMQP.Client

/-! ## Connection state -/

/-- `ClientState` is definitionally the specification's connection endpoint. -/
example : State.ClientState = SpecAMQP.Spec.Connection.Endpoint := rfl

/-- The initial state is a `ClientState`. -/
example : State.ClientState := State.ClientState.initial

/-- The state projection returns the connection table's state. -/
example : State.ClientState → SpecAMQP.Spec.Connection.State := State.ClientState.state

/-- The initial state's projection is the connection table's initial state. -/
example : SpecAMQP.Spec.Connection.State :=
  State.ClientState.state State.ClientState.initial

/-- The initial state is the connection table's initial state, not a parallel copy. -/
example : State.ClientState.initial = SpecAMQP.Spec.Connection.Endpoint.initial := rfl

/-- The state projection is the connection table's own projection, for every state. -/
example (client : State.ClientState) :
    State.ClientState.state client = SpecAMQP.Spec.Connection.Endpoint.state client := rfl

/-- The initial state's projection is the connection table's initial projection. -/
example :
    State.ClientState.state State.ClientState.initial =
      SpecAMQP.Spec.Connection.Endpoint.state SpecAMQP.Spec.Connection.Endpoint.initial :=
  rfl

/-! ## Events and effects -/

/-- A consumer-defined request alphabet: the event's parameter is the consumer's. -/
inductive DemoRequest where
  | send (text : String)

/-- A consumer-defined notification alphabet: the effect's parameter is the consumer's. -/
inductive DemoNotification where
  | delivered (id : Nat)

example : State.Event DemoRequest := State.Event.octets #[0x00, 0x01]
example : State.Event DemoRequest := State.Event.request (DemoRequest.send "hello")
example : State.Event DemoRequest := State.Event.channelClosed
example : State.Event DemoRequest := State.Event.tick 3

example : State.Effect DemoNotification := State.Effect.octets #[0x02]
example : State.Effect DemoNotification := State.Effect.notification (DemoNotification.delivered 1)
example : State.Effect DemoNotification := State.Effect.closeChannel

/-! ## Broker-profile vocabulary -/

/-- A public `Address` record literal: the positive control for ordinary construction. -/
def demoAddress : BrokerProfile.Address := { segments := ["orders", "eu-west"] }

/-- The public `segments` field is readable: the positive control for field access. -/
example : demoAddress.segments = ["orders", "eu-west"] := rfl

example : BrokerProfile.Address := { segments := [] }
example : BrokerProfile.AddressRole := BrokerProfile.AddressRole.target
example : BrokerProfile.AddressRole := BrokerProfile.AddressRole.source
example : BrokerProfile.Mechanism := { name := "PLAIN" }
example : BrokerProfile.Authentication :=
  BrokerProfile.Authentication.sasl { name := "PLAIN" }
example : BrokerProfile.Authentication := BrokerProfile.Authentication.cbs
example : BrokerProfile.Authentication := BrokerProfile.Authentication.none

/-- An annotation carries the AMQP value language, not a rendered string. -/
example : BrokerProfile.Annotation :=
  { key := "x-opt-demo", value := SpecAMQP.Spec.Codec.Value.string "demo" }

example : BrokerProfile.Outcome := BrokerProfile.Outcome.accepted
example : BrokerProfile.Outcome := BrokerProfile.Outcome.rejected
example : BrokerProfile.Outcome := BrokerProfile.Outcome.released
example : BrokerProfile.Outcome := BrokerProfile.Outcome.modified true false

example : BrokerProfile.ProfileError := { message := "address cannot be rendered" }

example : BrokerProfile.Capability := BrokerProfile.Capability.sourceAddress
example : BrokerProfile.Capability := BrokerProfile.Capability.targetAddress
example : BrokerProfile.Capability := BrokerProfile.Capability.annotations
example : BrokerProfile.Capability := BrokerProfile.Capability.transactions
example : BrokerProfile.Capability := BrokerProfile.Capability.deferredSettlement
example : BrokerProfile.Capability := BrokerProfile.Capability.scheduledEnqueue
example : BrokerProfile.Capability := BrokerProfile.Capability.messageFilters

/-! ## Capability sets -/

example : BrokerProfile.Capabilities := BrokerProfile.Capabilities.empty

example : BrokerProfile.Capabilities :=
  BrokerProfile.Capabilities.ofList [BrokerProfile.Capability.annotations]

example : BrokerProfile.Capabilities :=
  BrokerProfile.Capabilities.union
    (BrokerProfile.Capabilities.ofList [BrokerProfile.Capability.annotations])
    (BrokerProfile.Capabilities.ofList [BrokerProfile.Capability.transactions])

example : BrokerProfile.Capabilities.supports
    (BrokerProfile.Capabilities.ofList [BrokerProfile.Capability.annotations])
    BrokerProfile.Capability.annotations = true := rfl

example : BrokerProfile.Capabilities.supports
    (BrokerProfile.Capabilities.ofList [BrokerProfile.Capability.annotations])
    BrokerProfile.Capability.transactions = false := rfl

/-- The empty set supports nothing, whichever capability is asked about. -/
example (capability : BrokerProfile.Capability) :
    BrokerProfile.Capabilities.supports BrokerProfile.Capabilities.empty capability = false := by
  cases capability <;> rfl

/-- A union keeps each side's declared features: one set plus another. -/
def demoUnionCapabilities : BrokerProfile.Capabilities :=
  BrokerProfile.Capabilities.union
    (BrokerProfile.Capabilities.ofList [BrokerProfile.Capability.annotations])
    (BrokerProfile.Capabilities.ofList [BrokerProfile.Capability.transactions])

/-- The left operand's feature survives the union. -/
example : BrokerProfile.Capabilities.supports demoUnionCapabilities
    BrokerProfile.Capability.annotations = true := rfl

/-- The right operand's feature survives the union. -/
example : BrokerProfile.Capabilities.supports demoUnionCapabilities
    BrokerProfile.Capability.transactions = true := rfl

/-! ## A complete profile instance -/

/-- The marker type a profile supplies. -/
structure DemoProfile where
  label : String

/-- A profile value, constructed by the consumer. -/
def demoProfile : DemoProfile := { label := "demo" }

/--
A complete `BrokerProfile` instance: every frozen field is implemented at its declared
type, and the declared capability set is the one below.
-/
instance : BrokerProfile.BrokerProfile DemoProfile where
  name profile := profile.label
  renderAddress _ address _ := Except.ok (String.intercalate "/" address.segments)
  selectAuthentication _ mechanisms :=
    match mechanisms with
    | [] => BrokerProfile.Authentication.none
    | mechanism :: _ => BrokerProfile.Authentication.sasl mechanism
  annotate _ annotations := annotations
  mapOutcome _ outcome := outcome
  capabilities _ :=
    BrokerProfile.Capabilities.ofList [BrokerProfile.Capability.annotations]

/-- The declared set is the one the instance's `capabilities` field returns. -/
example : BrokerProfile.BrokerProfile.capabilities demoProfile =
    BrokerProfile.Capabilities.ofList [BrokerProfile.Capability.annotations] := rfl

/-- The profile-declared set answers `true` for a listed capability. -/
example : BrokerProfile.supports demoProfile BrokerProfile.Capability.annotations = true := rfl

/-- The profile-declared set answers `false` for an unlisted capability. -/
example : BrokerProfile.supports demoProfile BrokerProfile.Capability.transactions = false := rfl

/-! ## Exported operation signatures -/

example : DemoProfile → String := BrokerProfile.BrokerProfile.name

example : DemoProfile → BrokerProfile.Address → BrokerProfile.AddressRole →
    Except BrokerProfile.ProfileError String := BrokerProfile.BrokerProfile.renderAddress

example : DemoProfile → List BrokerProfile.Mechanism →
    BrokerProfile.Authentication := BrokerProfile.BrokerProfile.selectAuthentication

example : DemoProfile → List BrokerProfile.Annotation →
    List BrokerProfile.Annotation := BrokerProfile.BrokerProfile.annotate

example : DemoProfile → BrokerProfile.Outcome →
    BrokerProfile.Outcome := BrokerProfile.BrokerProfile.mapOutcome

example : DemoProfile → BrokerProfile.Capabilities :=
  BrokerProfile.BrokerProfile.capabilities

example : DemoProfile → BrokerProfile.Capability → Bool :=
  BrokerProfile.supports

/-! ## Hidden capability representation -/

/--
error: invalid {...} notation, constructor for `SpecAMQP.Client.BrokerProfile.CapabilitiesImpl✝` is marked as private
-/
#guard_msgs in
def rawCapabilitiesValue : BrokerProfile.Capabilities := { supported := [] }

/--
error: Field `supported` from structure `_private.Client.BrokerProfile.0.SpecAMQP.Client.BrokerProfile.CapabilitiesImpl` is private
-/
#guard_msgs in
def readCapabilitiesRepresentation (capabilities : BrokerProfile.Capabilities) :=
  capabilities.supported

end SpecAMQP.Client.Test.Interface
