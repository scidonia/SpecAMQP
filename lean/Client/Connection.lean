import Client.State
import Spec.Connection
import Spec.Frame

/-!
# The client's connection engine: the protocol header, `open`, and `close`

`Client.State` fixes the client's vocabulary — `ClientState` is the specification's
`Endpoint`, and `Event`/`Effect` are what an engine consumes and emits — and declares no
transition of its own. This module is the connection layer's engine: it answers an
application's requests with the octets a channel must write, and it decides nothing the
specification does not already state.

Three boundaries keep the engine honest about that:

* **Legality is the connection table's.** Every send goes through
  `Spec.Connection.step` on the engine's own endpoint, in the table's outbound
  direction. The table's send column therefore decides whether the moment permits the
  frame, and the limits, mandatory fields and channel rule are the layer's own. A
  moment the table forbids is a refusal the caller sees, not an emission.
* **Encoding is the frame writer's.** A frame is built as a `Spec.Frame.Frame` and its
  octets are `Spec.Frame.writeFrame`'s answer; the same octets are handed back to
  `Spec.Connection.step`, so the size the table measures is the size that goes on the
  wire rather than a second count that could drift.
* **The declared surface supplies the constants.** The protocol header's version is
  `Layer.version`, and a performative's descriptor is looked up in the generated type
  table by name, so a table that moved either value moves this module.

## What the engine sends

`Request.sendHeader` writes this peer's protocol header, which is the table's `HDR`
send and is legal from `START` and from the states that have only received a header.
`Request.open` writes an `open` frame on channel 0, which is legal only where the
table's send column reads `OPEN` — so a client sends its header first and the `open`
follows it. The `open` carries the container id the application supplies, and an
optional hostname the application configures is emitted at the generated `hostname`
field when present; the remaining optional fields are left unset, which installs their
declared defaults: `max-frame-size` 4294967295 and `channel-max` 65535. Until the
partner's `open` arrives the send is measured against the a priori limits
(MIN-MAX-FRAME-SIZE octets and channel 0), so a container id long enough to push the
frame past MIN-MAX-FRAME-SIZE is refused by the table's limit rule rather than written.

`Request.close` writes a `close` frame on channel 0, which the table admits where its
send column reads `*` or `**` — the rows for a connection-level frame that is not
`open` — so the client may close from `OPEN_SENT`, `OPEN_PIPE`, `OPENED` and
`CLOSE_RCVD`, and a close attempted in a state whose column names the header, the
`open`, or `-` is the table's refusal rather than an emission. The close reports no
error: the artifact's `close` declares only an optional `error` field, so the field
list stops short of it and the trailing-null rule leaves it unset. After the write the
table moves the endpoint along its close arrow — the pipelined open lands in
`CLOSE_PIPE` or `OC_PIPE`, an answered exchange in `CLOSE_SENT`, and a close written
after the partner's close ends the connection.

A frame that arrives is passed to the same layer in the receive direction, so the
engine's state after a header, an `open`, or a `close` from the partner is the
specification's endpoint after that frame. The receive path writes nothing of its own;
a refusal is reported rather than emitted. Where the layer says the peer answers a
failed negotiation with a protocol header, those octets travel in the refusal's `wrote`
field, and writing them is the caller's decision rather than an effect this engine
invents.

The connection layer has no notification of its own: what it tells the application is
the octets it writes and the state it moves to, and a refusal for an operation the
layer does not admit. Its notification alphabet is therefore `Empty`, which is a
statement that the layer emits no notification rather than a placeholder for one it
will add.

What this module deliberately does not do: it does not speak the SASL layer or choose a
mechanism, it does not allocate sessions or links, and it does not open a socket or read
a clock, a credential or a random source. Those are the later layers' behaviour, and
nothing here pre-empts them.
-/

namespace SpecAMQP.Client.Connection

open SpecAMQP.Client.State (ClientState Effect Event)
open SpecAMQP.Harness (Octets)
open SpecAMQP.Spec.Codec (Value)
open SpecAMQP.Spec.Connection (ProtocolHeader Refusal)
open SpecAMQP.Spec.Frame (Frame FrameType)

/-- The connection engine's state: the specification's connection endpoint.

The engine carries the endpoint itself rather than a copy of a few of its fields, so
what it believes about the connection is exactly what the layer wrote and the layer
read. A later engine that grows a session table extends this record; it does not add a
second description of the connection state. -/
structure Engine where
  endpoint : ClientState
deriving Repr

/-- A client that has exchanged nothing: `START` in the AMQP layer. -/
def Engine.initial : Engine := ⟨ClientState.initial⟩

/-- What the application asks the connection engine to do.

The alphabet names protocol operations, not frame constructors: `open` carries the
container id the frame must declare, and `close` carries nothing because the declared
surface's only field, the error, is optional and left unset. The `open` fields the
engine leaves unset are ones whose declared defaults the specification supplies. -/
inductive Request where
  /-- Write this peer's protocol header. The version and protocol id are the declared
  surface's, not the caller's. -/
  | sendHeader
  /-- Write an `open` naming the given container id, with an optional configured hostname
  emitted at the generated `hostname` field. Legal only where the table's send column reads
  `OPEN`. -/
  | open (containerId : String) (hostname : Option String := none)
  /-- Write a `close` reporting no error. Legal only where the table's send column
  admits a connection-level frame that is not `open`, which is its `*` and `**` rows. -/
  | close
deriving Repr, BEq, DecidableEq

/-- The descriptor value the generated type table declares for a type name, or `none`
when the table does not declare the type. A described value names its type with the
artifact's domain/code pair as one `ulong`. -/
private def descriptorOf (typeName : String) : Option Value :=
  match (SpecAMQP.Generated.Oasis.types.find?
      (fun declaration => declaration.name == typeName)).bind
      (fun declaration => declaration.descriptor) with
  | some descriptor => some (.ulong (descriptor.domain * 2 ^ 32 + descriptor.code))
  | none => none

/-- The body of an `open`: the performative's descriptor and a field list holding the
container id and, when configured, the hostname at the generated `hostname` field. The
remaining fields are left to their declared defaults, which is AMQP's trailing-null rule
rather than an omission: a list that stops short of a field leaves it unset. -/
private def openBody (containerId : String) (hostname : Option String) :
    Except Refusal Value :=
  let items :=
    match hostname with
    | none => [.string containerId]
    | some host => [.string containerId, .string host]
  match descriptorOf "open" with
  | some descriptor => .ok (.described descriptor (.list items))
  | none =>
    .error (SpecAMQP.Spec.Connection.refusal "unsupported"
      "the declared surface does not define the open performative")

/-- The body of a `close`: the performative's descriptor and an empty field list. The
declared surface marks no field of `close` mandatory and gives its only one, the error,
no default, so a list that stops short of it is the close that reports no error, by the
same trailing-null rule `open` uses. -/
private def closeBody : Except Refusal Value :=
  match descriptorOf "close" with
  | some descriptor => .ok (.described descriptor (.list []))
  | none =>
    .error (SpecAMQP.Spec.Connection.refusal "unsupported"
      "the declared surface does not define the close performative")

/-- Write one frame and apply it to the endpoint as a send.

The writer produces the octets and the layer judges exactly those octets, so the size
the table checks against the partner's limits is the frame's own size. A writer refusal
is reported in the layer's vocabulary, with the frame layer's reason class and detail
carried through: the class is interface, and a caller comparing this client's refusal
with the specification's reads the same one. -/
private def sendFrame (engine : Engine) (frame : Frame) (body : Value) :
    Except Refusal (Engine × List Octets) := do
  let octets ←
    match SpecAMQP.Spec.Frame.writeFrame frame with
    | .ok octets => .ok octets
    | .error reason =>
      .error
        { condition := SpecAMQP.Spec.Connection.framingError
          reasonClass := reason.reasonClass
          detail := reason.message
          state := none
          wrote := [] }
  let outcome ←
    SpecAMQP.Spec.Connection.step engine.endpoint true (.frame frame.channel octets (some body))
  return (⟨outcome.endpoint⟩, outcome.wrote)

/-- Write this peer's protocol header at the layer the artifact states.

The header's layer and version are read from the declared surface, so a caller cannot
offer a version the exchange is not in. A table that does not state the AMQP version is
refused rather than answered with a transcribed one. -/
private def sendProtocolHeader (engine : Engine) : Except Refusal (Engine × List Octets) :=
  match SpecAMQP.Spec.Connection.Layer.version SpecAMQP.Spec.Connection.Layer.amqp with
  | none =>
    .error (SpecAMQP.Spec.Connection.refusal "unsupported"
      "the declared surface states no AMQP protocol version")
  | some version =>
    let header : ProtocolHeader := ⟨SpecAMQP.Spec.Connection.ProtocolId.amqp, version⟩
    match SpecAMQP.Spec.Connection.step engine.endpoint true (.header header) with
    | .error reason => .error reason
    | .ok outcome => .ok (⟨outcome.endpoint⟩, outcome.wrote)

/-- The frame envelope a connection-level performative uses: an AMQP frame carrying the
body on channel 0, with the minimum header and no extended header or payload. -/
private def performativeFrame (body : Value) : Frame :=
  { doff := SpecAMQP.Spec.Frame.minDoff
    frameType := FrameType.amqp
    channel := 0
    extended := #[]
    body := some body
    payload := #[] }

/-- Write one performative on the connection's channel 0 and report the octets as
effects. -/
private def sendBody (engine : Engine) (body : Value) :
    Except Refusal (Engine × List (Effect Empty)) :=
  match sendFrame engine (performativeFrame body) body with
  | .error reason => .error reason
  | .ok (engine, octets) => .ok (engine, octets.map (fun data => Effect.octets data))

/-- Apply one event to the engine.

A request is encoded and validated as a send, and the effects are the octets the layer
wrote — the protocol header for `sendHeader`, the `open` frame for `open`, the `close`
frame for `close`. Octets that arrive are validated as a receive and leave the endpoint
where the layer put it; `channelClosed` and `tick` carry no frame, and the connection
table has no transition for either, so they leave the endpoint and the effects alone
rather than being turned into a frame the protocol never defined. -/
def step (engine : Engine) (event : Event Request) :
    Except Refusal (Engine × List (Effect Empty)) :=
  match event with
  | .request .sendHeader =>
    match sendProtocolHeader engine with
    | .error reason => .error reason
    | .ok (engine, octets) =>
      .ok (engine, octets.map (fun data => Effect.octets data))
  | .request (.open containerId hostname) =>
    match openBody containerId hostname with
    | .error reason => .error reason
    | .ok body => sendBody engine body
  | .request .close =>
    match closeBody with
    | .error reason => .error reason
    | .ok body => sendBody engine body
  | .octets data =>
    match SpecAMQP.Spec.Connection.step engine.endpoint false (.arriving data) with
    | .error reason => .error reason
    | .ok outcome =>
      .ok (⟨outcome.endpoint⟩, outcome.wrote.map (fun data => Effect.octets data))
  | .channelClosed => .ok (engine, [])
  | .tick _ => .ok (engine, [])

end SpecAMQP.Client.Connection
