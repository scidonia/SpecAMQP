import Client.BrokerProfile

/-!
# The Service Bus broker profile

Service Bus names an entity by its node name on the AMQP link: a queue's node name is
its relative entity name, and, for a queue, a sender's `target` and a receiver's
`source` both name that same node. This module implements the shared `BrokerProfile`
interface for Service Bus.

The logical address is the interface's `Address`: its segments are the entity path, not
an encoded string. A queue is one segment, so a one-segment address renders that segment
verbatim as the link's node name for either role. The renderer adds no leading slash and
performs no escaping: the entity name is the node name.

A topic/subscription entity is addressed by two segments, `<topic>` then
`<subscription>`. Sending functionality maps to the topic, so a `.target` role renders
the first segment: the topic's node name. Receiving functionality maps to the
subscription, so a `.source` role renders the subscription's node name,
`<topic>/subscriptions/<subscription>`.

An address of another shape is refused rather than rendered as a guess, because a wrong
node name on the wire is a link error rather than a diagnostic. A refusal carries what
was seen, so a caller can report it.

The profile is pure. `name` is a diagnostic; `selectAuthentication` selects the exact
`PLAIN` mechanism when the offered mechanism list contains it and answers `none`
otherwise; `annotate` adds nothing; `mapOutcome` keeps the disposition vocabulary
unchanged; and no capability is declared, so the profile does not claim behavior it
does not implement.

Reference: Microsoft Learn, "AMQP 1.0 in Azure Service Bus", sections *Connections and
sessions* and *Links*, which names a queue by its relative entity name, gives a topic
subscription's node name as `<topic>/subscriptions/<subscription>`, and shows the entity
name in a sender's `target` and a receiver's `source`; and "Service Bus queues, topics,
and subscriptions", section *Topics and subscriptions*, which maps sending to a topic and
receiving to a subscription.
-/

namespace SpecAMQP.Client.Profile.ServiceBus

open SpecAMQP.Client.BrokerProfile

/-- The Service Bus profile marker. The profile is a value of this type, and the
`BrokerProfile` instance below is its policy; the operations take the addresses and
mechanisms they act on, so the marker itself carries no configuration. -/
structure ServiceBusProfile where

/-- The profile value. -/
def serviceBus : ServiceBusProfile := {}

/-- The mechanism this profile selects when a server offers it. -/
private def plain : Mechanism := { name := "PLAIN" }

/-- Select exactly `PLAIN` when the offer carries it, wherever it appears in the list;
answer `none` otherwise. -/
def selectAuthentication (_profile : ServiceBusProfile)
    (mechanisms : List Mechanism) : Authentication :=
  if mechanisms.contains plain then .sasl plain else .none

instance : BrokerProfile ServiceBusProfile where
  name _ := "service-bus"
  renderAddress _ address role :=
    match address.segments, role with
    | [queue], _ => .ok queue
    | [topic, _subscription], .target => .ok topic
    | [topic, subscription], .source =>
      .ok s!"{topic}/subscriptions/{subscription}"
    | segments, _ =>
      .error
        { message :=
            s!"a Service Bus address of {segments.length} segment(s) has no node name for \
              this role; a queue is one segment and a topic/subscription link is two" }
  selectAuthentication := selectAuthentication
  annotate _ annotations := annotations
  mapOutcome _ outcome := outcome
  capabilities _ := Capabilities.empty

end SpecAMQP.Client.Profile.ServiceBus
