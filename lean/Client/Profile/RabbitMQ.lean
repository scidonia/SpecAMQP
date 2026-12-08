import Client.BrokerProfile

/-!
# The RabbitMQ broker profile

RabbitMQ publishes its own AMQP 1.0 conventions for logical addressing. This module is
the pure policy that maps the shared `BrokerProfile` vocabulary onto them; it opens no
socket, reads no credential, and constructs no frame.

* **Addresses.** An `Address.segments` list is a raw RabbitMQ v2 path: the first segment
  is the route token and the remaining segments are the names that path carries, given
  unencoded. A target is `["queues", queue]`, `["exchanges", exchange]` or
  `["exchanges", exchange, routingKey]`, rendered as `/queues/{queue}`,
  `/exchanges/{exchange}` or `/exchanges/{exchange}/{routingKey}`. A source is the queue
  form only; an exchange source, any other route token, and any other shape are refused
  with a `ProfileError` rather than rendered into an address RabbitMQ would not accept.
  A route that requires a name but carries an empty one is refused for the same reason.
* **Percent-encoding.** Each name is encoded independently as an RFC 3986 path-segment
  value: the unreserved octets (`A`–`Z`, `a`–`z`, `0`–`9`, `-`, `.`, `_`, `~`) stay
  literal and every other byte of the name's UTF-8 form is written as `%` followed by two
  uppercase hexadecimal digits. The route tokens and `/` separators are structural, not
  encoded. Input segments are the raw names, so a name that already contains `%` is
  encoded again rather than treated as escaped.
* **Authentication.** `PLAIN` is selected when the offered mechanism list carries that
  exact symbol, wherever it appears in the list; the names are compared octet for octet,
  so a differently cased offer selects nothing. When it is absent the answer is
  `Authentication.none`, which a caller reports as authentication failure.
* **Outcomes.** The AMQP disposition vocabulary is already the profile's own, so every
  outcome maps to itself, including both `modified` flags. The profile has no direction
  or queue-type input, so it does not translate between RabbitMQ's publisher-side and
  consumer-side settlement semantics.
* **Annotations.** RabbitMQ attaches `x-exchange` and `x-routing-key` to delivered
  messages. Those are broker-owned, so `annotate` preserves the caller's annotations in
  order and adds nothing.
* **Capabilities.** The profile declares source addresses, target addresses and
  annotation pass-through, and claims none of the interface's other features.
-/

namespace SpecAMQP.Client.Profile.RabbitMQ

open SpecAMQP.Client.BrokerProfile

/-- The marker type of the RabbitMQ profile. -/
structure Profile where
deriving Repr, BEq, DecidableEq

/-! ## Percent-encoding a path segment -/

/-- Whether an octet is an RFC 3986 unreserved character, which a path segment carries
literally. -/
private def unreserved (byte : UInt8) : Bool :=
  (byte >= 0x41 && byte <= 0x5A) ||
  (byte >= 0x61 && byte <= 0x7A) ||
  (byte >= 0x30 && byte <= 0x39) ||
  byte == 0x2D || byte == 0x2E || byte == 0x5F || byte == 0x7E

/-- One uppercase hexadecimal digit, as RFC 3986 §2.1 asks for percent-encoding. -/
private def hexDigit (value : Nat) : Char :=
  if value < 10 then Char.ofNat (value + '0'.toNat)
  else Char.ofNat (value - 10 + 'A'.toNat)

/-- One octet as it appears in a path segment: literal when unreserved, otherwise `%`
followed by its two hexadecimal digits. -/
private def encodeByte (byte : UInt8) : String :=
  if unreserved byte then
    String.ofList [Char.ofNat byte.toNat]
  else
    String.ofList ['%', hexDigit (byte.toNat / 16), hexDigit (byte.toNat % 16)]

/-- A raw name as a path-segment value. Every octet of its UTF-8 form outside the
unreserved set is percent-encoded, so a multi-byte character becomes one `%XX` group per
octet. -/
private def encodeSegment (segment : String) : String :=
  String.ofList (segment.toUTF8.toList.flatMap fun byte => (encodeByte byte).toList)

/-- A required name, encoded. An empty segment names nothing, so it is refused rather
than rendered as an empty path component. -/
private def encodeRequiredName (kind segment : String) : Except ProfileError String :=
  if segment.isEmpty then
    .error { message := s!"a RabbitMQ {kind} name is required" }
  else
    .ok (encodeSegment segment)

/-! ## Address rendering -/

private def queuePath (queue : String) : Except ProfileError String := do
  let encoded ← encodeRequiredName "queue" queue
  return s!"/queues/{encoded}"

private def exchangePath (exchange : String) : Except ProfileError String := do
  let encoded ← encodeRequiredName "exchange" exchange
  return s!"/exchanges/{encoded}"

private def exchangeRoutingPath (exchange routingKey : String) :
    Except ProfileError String := do
  let encodedExchange ← encodeRequiredName "exchange" exchange
  let encodedRoutingKey ← encodeRequiredName "routing key" routingKey
  return s!"/exchanges/{encodedExchange}/{encodedRoutingKey}"

/-- Render a raw v2 path for the named role. Targets accept the queue and exchange
forms; sources accept only queues. Anything else is a `ProfileError`. -/
def renderAddress (_profile : Profile) (address : Address) (role : AddressRole) :
    Except ProfileError String :=
  match role, address.segments with
  | .target, ["queues", queue] => queuePath queue
  | .target, ["exchanges", exchange] => exchangePath exchange
  | .target, ["exchanges", exchange, routingKey] => exchangeRoutingPath exchange routingKey
  | .source, ["queues", queue] => queuePath queue
  | .target, segments =>
    .error { message := s!"RabbitMQ target address {repr segments} is not supported" }
  | .source, segments =>
    .error { message := s!"RabbitMQ source address {repr segments} is not supported" }

/-! ## Authentication, outcomes, annotations, capabilities -/

/-- The mechanism this profile selects when a server offers it. -/
private def plain : Mechanism := { name := "PLAIN" }

/-- Select exactly `PLAIN` when the offer carries it, wherever it appears in the list;
answer `none` otherwise. -/
def selectAuthentication (_profile : Profile) (mechanisms : List Mechanism) : Authentication :=
  if mechanisms.contains plain then .sasl plain else .none

/-- Preserve the caller's annotations in order; the broker-owned exchange and routing-key
annotations are not the profile's to add. -/
def annotate (_profile : Profile) (annotations : List Annotation) : List Annotation :=
  annotations

/-- Preserve the outcome, both `modified` flags included. -/
def mapOutcome (_profile : Profile) (outcome : Outcome) : Outcome :=
  outcome

/-- The features this profile implements: source addresses, target addresses and
annotation pass-through. -/
def capabilities (_profile : Profile) : Capabilities :=
  Capabilities.ofList [.sourceAddress, .targetAddress, .annotations]

instance : BrokerProfile Profile where
  name := fun _ => "RabbitMQ"
  renderAddress := renderAddress
  selectAuthentication := selectAuthentication
  annotate := annotate
  mapOutcome := mapOutcome
  capabilities := capabilities

end SpecAMQP.Client.Profile.RabbitMQ
