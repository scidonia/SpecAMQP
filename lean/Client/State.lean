import Spec.Connection

/-!
# The pure client state, events, and effects

The client vocabulary and its no-`IO` boundary are the modules `Client.State`,
`Client.BrokerProfile` and `Client.Test.Interface`. Their explicit dependency closure
imports `Spec` rather than the proof tree and keeps out `IO`, `LeanIn`, and the runtime.
The `Client` target's `.submodules` glob also selects other modules, which may declare
`IO`; the no-`IO` claim applies only to the named modules. `packages/amqp-leanin/`
is the separate runtime boundary. The TLS channel, mailboxes, and driver are planned
for the later F2/A1 profile layers. A build of this module is evidence about the
vocabulary, not about a connection.

## What is fixed here

* `ClientState` is the client's connection state, and it is the specification's own
  `Spec.Connection.Endpoint`: the connection table's state, the layer whose header
  exchange is in progress, the SASL dialogue's position, the mechanisms a server
  announced, and both sides' limits. A parallel copy would need a translation in every
  later statement about the client, and a field added to one copy would silently leave
  the other behind. The alias fixes the name and the initial state while keeping the
  client's connection state equal to the specification's.

  Later layers extend the engine around this value — a session and link table, an
  application queue — rather than redefining the connection state. Nothing here
  allocates a session or link handle: allocation, and the opaque wrapper a handle needs,
  belong to the layer that owns it. For the same reason there is no identity token in
  this vocabulary: the connection record carries no logical identity, and a placeholder
  token type would be an API later layers would have to replace.

* `Event` is what the engine consumes: octets from the channel, a request from the
  application, the channel ending, and a tick. The request alphabet is the `Request`
  parameter, because the layer that defines an operation is the layer that should name
  its request; one call type here would have to be widened or replaced by every later
  layer.

* `Effect` is what the engine emits, in order: octets for the channel, a notification
  for the application, and the channel closing. It is the mirror of `Event`, with the
  notification alphabet as its parameter.

What this module deliberately does not do: it defines no transition function, no
protocol engine, no emitter, no application API, and no transport. Every declaration
below is total and pure. The request and notification parameters are where a later layer
supplies its own alphabet, so no event or effect here carries a call or a name this
module invented.
-/

namespace SpecAMQP.Client.State

/-- The pure state a client engine carries: the specification's connection endpoint.

`Endpoint` is the connection table's state plus everything the layer's step reads and
writes — the layer and SASL phase in progress, the mechanisms a server announced, and
the local and remote limits. Naming it here gives the client one state type that a
later layer can compare with the specification's without a translation table. -/
abbrev ClientState := SpecAMQP.Spec.Connection.Endpoint

namespace ClientState

/-- The state of a client that has exchanged nothing: the table's START, in the AMQP
layer, with the a-priori limits on both sides. -/
def initial : ClientState := SpecAMQP.Spec.Connection.Endpoint.initial

/-- The connection table's state. -/
def state (client : ClientState) : SpecAMQP.Spec.Connection.State :=
  SpecAMQP.Spec.Connection.Endpoint.state client

end ClientState

/-- An inbound event that a pure client engine consumes.

`octets` is one buffer the channel delivered; splitting it into headers and frames is
the connection layer's reading, not this type's. `request` is the application asking the
engine to do something, in the alphabet the consuming layer defines. `channelClosed` is
the transport ending: no frame carries it, and the connection table has no input for it,
so it is its own constructor rather than a fabricated frame. `tick` is time crossing,
injected as an event so replay is deterministic and no assertion depends on a clock. -/
inductive Event (Request : Type) where
  | octets (data : Array UInt8)
  | request (request : Request)
  | channelClosed
  | tick (id : Nat)
deriving Repr, BEq, DecidableEq

/-- An outbound effect that a pure client engine emits, in order.

`octets` is a buffer for the channel to write. `notification` tells the engine's own
application something, in the alphabet the emitting layer defines. `closeChannel` ends
the transport; like `channelClosed` it is an effect of its own rather than a frame that
would pretend the protocol decided it. -/
inductive Effect (Notification : Type) where
  | octets (data : Array UInt8)
  | notification (notification : Notification)
  | closeChannel
deriving Repr, BEq, DecidableEq

end SpecAMQP.Client.State
