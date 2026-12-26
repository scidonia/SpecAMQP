# First-bus spike — AMQP addressing, message fidelity, settlement and live providers

> Record of a scratch spike on 2026-12-26 against main `ef3b7a9`, before the first-bus DAG. No
> repository source was changed by the spike; the probe scripts and raw evidence remain in the
> untracked scratch directory. Live target identifiers and credentials are not reproduced here:
> runtime configuration came from an untracked environment file, scratch entities were deleted,
> and every transcript is sanitised.

## Questions

What does AMQP 1.0 over SASL PLAIN actually require of our client on the two live providers, and
what are the minimal generic mechanisms the next DAG must add?

1. Service Bus: TLS/SNI trust; SASL PLAIN with a SAS policy; required `open`/`begin` fields; the
   exact `attach` source/target terminus per role and the failure on a wrong address; settle-mode
   values; message section/property fidelity and broker-added annotations; raw header
   `delivery-count`/first-acquirer across redelivery; accept/release/reject(condition, description)
   and what the dead-letter queue exposes; unsettled delivery on detach/close; what the wire gives
   for a send outcome.
2. RabbitMQ 4.3.1 from nixpkgs: TLS listener; vhost in the open hostname; `/queues/...` addressing;
   settle modes; section/property fidelity; delivery-count/first-acquirer on requeue; explicit
   dead-letter policy and reject(error) behaviour; requeue on detach/close.
3. Code-side touch points and minimal API shapes for B1–B3 on `ef3b7a9`, and which existing
   contract pins (AC1–AC20, SC1–SC13, SV1–SV13b) are affected.

## Result

Both providers accept the planned generic mechanism with five corrections that shape the items:

- Service Bus SASL PLAIN with policy name/key works; it requires `open.container-id` and a
  non-empty `open.hostname`; sender `target` and receiver `source` carry the entity node name
  (sender `source` and receiver `target` are optional in practice). RabbitMQ's vhost is
  `vhost:<name>` in `open.hostname` (not a path), sender `target` and receiver `source` are
  `/queues/<q>`, and receiver settle mode second is refused.
- The AMQP header has `delivery-count` and `first-acquirer`, **not** `redelivered`; accessors
  expose the raw values and presence and apply no attempt convention. Service Bus release does not
  increment `delivery-count` (lock expiry does, and dead-letters at maxDeliveryCount with
  `DeadLetterReason` in application-properties); RabbitMQ release keeps `delivery-count` at 0 and
  flips `first-acquirer`, while detach/connection loss increments it.
- Neither provider stores the rejected error condition/description in its dead-letter queue
  (RabbitMQ `x-death` reason is `rejected`; Service Bus explicit reject has no reason field). An
  explicit Service Bus reject dead-letters immediately; maxDeliveryCount dead-lettering happens on
  lock expiry.
- Service Bus rejects binary application-properties and string `content-type`/`content-encoding`
  (which must be symbols); RabbitMQ accepts binary properties. Non-string message-id and
  correlation-id round-trip on both.
- For send outcome: an unsettled transfer receives an accepted disposition (sent), a rejected
  disposition or link error is failed, and connection loss before a disposition is unknown; a
  settled transfer gets no disposition.

The item changes: B1 exposes optional hostname and source/target addresses with defaults
preserving the existing bytes; B2 adds raw accessors only (the freeform message round-trip already
holds); B3 adds rejected-with-error, the handler-returned disposition, and a tracked send outcome,
and re-pins the service scenarios that used the old failure policy (SV5, SV6) — the fault path
now releases or leaves unsettled and never auto-rejects.

---

# First-bus AMQP spike report (SpecAMQP, `ef3b7a9`, read-only)

Scope: live wire experiments against Azure Service Bus (scratch queue, now deleted) and a
local RabbitMQ 4.3.1 from nixpkgs, plus a read-only code-side review of the client/host at
`ef3b7a9`. All experiments ran from the scratch directory
`/home/maren/.omp/wt/amqp-spike-firstbus`. The repository was not modified. Confidential
Service Bus identifiers (namespace, resource group, subscription/tenant, policy/key) are
replaced by placeholders below; the untracked config `/tmp/sb-spike/env.sh` and
`/tmp/sb-spike/keys.json` were used at runtime only and are not reproduced.

Scratch artifacts (left for inspection/discard):
- `amqp_probe.py` — raw AMQP 1.0 codec/frame/connection probe used by all scripts.
- `sb_spike.py`, `sb_settle_probe.py`, `sb_lock_expiry_max.py` — Service Bus experiments.
- `rmq_spike.py`, `rmq/` — RabbitMQ experiments, config, data/log dirs.
- Evidence JSON: `sb_conn.json`, `sb_attach.json`, `sb_fidelity.json`, `sb_settle.json`,
  `sb_loss.json`, `sb_loss_clean.json`, `sb_lock_expiry_max.out`, `rmq_conn.json`,
  `rmq_attach.json`, `rmq_fidelity.json`, `rmq_settle.json`, `rmq_loss.json`,
  `rmq_sendoutcome.json`, `rmq_release_extra.json`.

Commands actually run (all via `bash`, secrets sourced only from `/tmp/sb-spike/env.sh`):
```
source /tmp/sb-spike/env.sh
python3 sb_spike.py conn|attach|fidelity|settle|loss|sendoutcome --out sb_*.json
python3 sb_settle_probe.py all
python3 sb_lock_expiry_max.py
python3 rmq_spike.py conn|attach|fidelity|settle|loss|sendoutcome --out rmq_*.json
```
RabbitMQ was started from nixpkgs `#rabbitmq-server` (4.3.1) with
`rmq/rabbitmq.conf` (`listeners.ssl.default = 127.0.0.1:15671`, `listeners.tcp.default =
127.0.0.1:15672`, management `127.0.0.1:15673`, fixture `trusted-leaf.pem` /
`trusted-leaf-key.pem` / `trusted-ca.pem`), plugin `rabbitmq_amqp1_0` enabled, scratch
vhost `spike-vh`, queues/exchange/DLQ declared via the management HTTP API
(`/queues/%2F/spike-q` with `x-dead-letter-exchange=spike-dlx`,
`x-dead-letter-routing-key=spike.dlq`; `spike-dlq` bound to `spike-dlx` with key
`spike.dlq`; `/queues/spike-vh/vhtest` for vhost tests).

## Environment facts

- **Service Bus**: TLS `TLSv1.3`/`TLS_AES_256_GCM_SHA384` to
  `<namespace>.servicebus.windows.net:5671`, verified with Python system roots (169 CAs
  loaded) and SNI set to the host. Certificate subject CN `servicebus.windows.net`,
  issuer CN `Microsoft TLS G2 RSA CA OCSP 02`, SAN includes `*.servicebus.windows.net`
  plus eventhubs/relay wildcards, validity `Dec 22 2026`–`Apr 1 2027`, verified chain
  length 4. Scratch queue metadata observed before deletion: `maxDeliveryCount=2`,
  `lockDuration=PT1M`, `status=Active`, empty at start.
- **RabbitMQ**: 4.3.1 (Erlang 27.3.4.21), native AMQP 1.0 on the TLS listener, fixture
  cert CN `trusted.test`, issuer `F2 Trusted Test CA`, SAN DNS `localhost` + IP
  `127.0.0.1`, TLS 1.3 verified with the fixture CA. Mechanisms offered: `PLAIN`,
  `AMQPLAIN`, `ANONYMOUS`; `PLAIN` with `guest/guest` outcome code 0 (wrong password
  outcome code 1). Broker open fields: container `rabbit@guanyin`, max-frame-size
  131072, channel-max 63, idle-timeout 30000, offered capabilities
  `["LINK_PAIR_V1_0", "ANONYMOUS-RELAY"]`, product/version properties; begin fields:
  remote-channel 0, next-outgoing-id 0, incoming-window 400, outgoing-window
  4294967295, handle-max 255.

## Per-question findings

### 1. Service Bus TLS / SNI / trust
Python `ssl.create_default_context()` verified the Service Bus endpoint with system roots
and SNI (`server_hostname=<namespace>.servicebus.windows.net`), `getpeercert()` matched the
certificate above, `get_verified_chain()` returned 4 certificates. No custom CA was
needed. (RabbitMQ local endpoint required `cafile=trusted-ca.pem` and
`server_hostname=localhost`; chain length 2.)

### 2. Service Bus SASL, open, begin
- Mechanisms offered by `sasl-mechanisms`: `MSSBCBS`, `PLAIN`, `ANONYMOUS`, `EXTERNAL`.
- `sasl-init` `PLAIN` with initial response `\x00<policy>\x00<key>` and hostname
  `<namespace>.servicebus.windows.net`: `sasl-outcome` code `0`, additional-data
  `bin:57656c636f6d6521` (`Welcome!`). Authorization identity was empty. Removing the
  `sasl-init` hostname (null) also succeeded on Service Bus (and on RabbitMQ).
- `open`: `container-id` is required. A null container produced `close` with
  `amqp:invalid-field` “The required field 'container-id' is not set in
  'amqp:open:list'.” An empty container string was accepted. `hostname` is required
  non-empty: omitting it produced `close` (`amqp:connection:forced`, “Host name
  (open.hostname) must be set.”); a minimal open with only `[container-id]` still got an
  `open` response carrying properties `com.microsoft:open-error` with the same
  `amqp:connection:forced` error. With SASL PLAIN, `open.hostname` set to
  `wrong.example.invalid` was accepted through open/begin (no attach attempted); value
  was not validated for PLAIN at open time. `max-frame-size`, `channel-max` and
  `idle-timeout` are optional; `[container, hostname]` alone was accepted.
- Broker `open` fields: random container `<session>_G<n>`, hostname null, max-frame-size
  `65536`, channel-max `4999`, idle-timeout `120000`, trailing fields null.
- Broker `begin`: remote-channel 0, next-outgoing-id 1, incoming-window 5000,
  outgoing-window 5000, handle-max 255. A minimal four-field `begin`
  (`remote-channel=null, next-outgoing-id=0, incoming-window=5000,
  outgoing-window=5000`) was accepted; our 5-field begin (handle-max 5000) was accepted
  and broker echoed handle-max 255.

### 3. Service Bus link addressing, settlement modes, flow/credit
Observed wire (wire strings are the probe's typed rendering):
- **Sender attach** (source `link-id`, target `<queue>`): broker attaches and grants
  flow. Broker attach echo:
  `[name, handle 0, role true(receiver), snd-settle-mode null, rcv-settle-mode u8:0,
   source [<link-id>, null×10], target [<queue>, null×6], null, null, null,
   max-message-size u64:262144, null, null, properties {amqp-identifier, max-message-batch-size 262144, app-id Unknown, auth-type Unknown, client-id, com.microsoft:timeout 65000}]`.
  Broker sender flow:
  `[next-incoming-id 0, incoming-window 5000, next-outgoing-id 1, outgoing-window 5000,
    handle 0, delivery-count 0, link-credit 1000, available 0, drain null, echo false,
    properties null]`.
- **Receiver attach** (source `<queue>`, target `link-id`): broker attach echo has
  `role false(sender)`, snd-settle-mode `u8:0`, rcv-settle-mode null, source/target padded,
  initial-delivery-count `u32:0`, max-message-size `u64:18446744073709551615`,
  offered-capabilities `sym:SHARED-SUBS` (as encoded by the broker), properties including
  client-ip/network/auth fields. No broker flow follows attach; the client sends flow with
  credit and receives transfers. Transfer from broker: `settled` null (unsettled), `more`
  false, `batchable` true, delivery tag 16-byte binary.
- **Address validation**:
  - Sender target is required in practice; target address is the entity name. Wrong
    target (`<queue>-no-such` or swapped target `link-x`) gave attach echo then
    `detach(closed=true, error amqp:not-found)` with description
    “The messaging entity 'sb://<host>/<name>' could not be found…”. Sender source
    absent (`source=null`) or empty string was accepted and the message was accepted.
  - Receiver source is required: `source=null` gave `detach(closed=true,
    error amqp:invalid-field)` “Attach.Source/Target.Address cannot be null. Please verify
    the entity name.” Wrong source/entity name gave `amqp:not-found` with the
    `sb://<host>/<name>` description. Receiver target absent (`target=null`) was accepted
    and delivered messages; emitting target=link-id as docs recommend also works.
  - Sender target absent (`target=null`) returned `end` (and closed) with
    `amqp:resource-locked` “A link with name '<link-name>' is already attached in session
    0.” — an odd broker diagnostic, but no flow/transfer was possible.
  - DLQ address `<queue>/$deadletterqueue` is accepted verbatim as receiver source.
- **Terminus optional fields** on sender target (using generated type definitions:
  `durable` is a `uint` choice `none=0/configuration=1/unsettled-state=2`):
  - address only: accepted.
  - `durable` as uint 0/1/2: accepted and echoed as `u32:<n>`.
  - `durable` wrongly typed as boolean (0x41/0x42/0x56) or symbol: rejected with
    `end`+`close` `amqp:invalid-field` (“format code '0x41'/'0x42'/'0x56'… invalid or
    unexpected”).
  - `expiry-policy` symbol `never`: accepted/echoed; `timeout` uint 60000: accepted/echoed;
    `dynamic` boolean false: accepted/echoed; `capabilities` symbol array
    `['amqp:delete-on-close']`: accepted/echoed. (Target fields echoed in order:
    address, durable, expiry-policy, timeout, dynamic, dynamic-node-properties,
    capabilities.)
- **Settle modes**:
  - Sender `snd-settle-mode` 0/unsettled, 1/settled, 2/mixed all accepted and echoed in
    broker attach field 4. Even with `snd-settle-mode=1` (settled link), an unsettled
    transfer (`settled=false`) still received an accepted disposition. With
    `snd-settle-mode=0`/2 and unsettled transfer, broker sent disposition accepted.
  - Receiver `rcv-settle-mode` 0/first and 1/second were both accepted; broker attach
    echoed the requested value, and delivered transfers were unsettled (`settled=null`) in
    both. Service Bus did not test completion exchange for `second`; both modes exposed
    the same delivery wire in our probe.
- **Credit/flow**: receiver with initial `link-credit=1` received exactly one transfer;
  after accepting it, no second transfer arrived until a new flow with
  `delivery-count=1, next-incoming-id=1, link-credit=1`, which yielded delivery-id 1.
  Sender flow credit was 1000.

### 4. Service Bus message fidelity
Sent a message with header `durable=true, priority=5, ttl=60000`; message-annotations
`x-spike-client-ann=str:keep-fid-1`; properties (`message-id`, `to`, `subject`,
`reply-to`, `correlation-id`, `content-type=sym:application/octet-stream`,
`content-encoding=sym:identity`, `creation-time=ts:1766700000000`, `group-id`,
`reply-to-group-id`); application-properties string, `u32:7`, `u64:9007199254740993`,
`bool:true`, `i32:-42`; one Data body. Received sections (exact types):
- `header`: `[true, u8:5, u32:60000, null, u32:0]` — durable/priority/ttl preserved,
  first-acquirer null, delivery-count 0. There is **no `redelivered` field** in the AMQP
  1.0 header section (generated fields: durable, priority, ttl, first-acquirer,
  delivery-count).
- `delivery-annotations`: `{x-opt-lock-token: uuid:<v>}` added by Service Bus.
- `message-annotations`: client `x-spike-client-ann` preserved; Service Bus added
  `x-opt-enqueued-time: ts`, `x-opt-sequence-number: i64`, `x-opt-locked-until: ts`,
  and (when `group-id` was set) `x-opt-partition-key: str:<group-id>`.
- `properties`: all sent fields preserved including `content-type`/`content-encoding`
  as symbols; `absolute-expiry-time` was **computed** as
  `ts:1766700060000` (= creation-time + ttl), while `creation-time` stayed
  `ts:1766700000000`; `group-id`/`reply-to-group-id` preserved.
- `application-properties`: all types preserved (`str`, `u32`, `u64`, `bool`, `i32`).
- `data`: body bytes preserved.
- **Binary application-property**: sending `bin` = `bin:020406` was rejected on send with
  disposition `rejected(error {condition sym:amqp:link:message-size-exceeded, description
  "Serialization operation failed due to unsupported type System.Byte[] for key 'bin'…"})`,
  settled=true. Service Bus does not accept binary application-property values.
- **Property typing**: `content-type`/`content-encoding` sent as strings were rejected
  with link `detach` `amqp:invalid-field` (“format code '0xA1' … invalid or unexpected”);
  as symbols they were accepted (consistent with the generated surface where both fields
  are symbols).
- **Non-string message-id/correlation-id** round-tripped exactly: message-id `ulong`
  → `u64:1234567890123`; `uuid` → same uuid; `binary` → `bin:01020304`; correlation-id
  `ulong`/`uuid`/`binary` likewise. If message-id was absent, Service Bus generated a
  random UUID **string** message-id (e.g. `str:<guid>`).
- Received transfer tag was 16-byte binary; `settled` null; `more` false.

### 5. Service Bus settlement, redelivery, DLQ, maxDeliveryCount
Queue config: `maxDeliveryCount=2`, `lockDuration=PT1M`.
- **Accept** (`disposition` role=receiver, `settled=true`, state `accepted`): message
  removed; subsequent receive saw nothing; no disposition/flow reply to receiver.
- **Release** (`state released`, settled=true): immediate redelivery on the same link
  (new delivery-id, same lock token? new lock-token, new `x-opt-locked-until`), same
  enqueued-time/sequence; **header `delivery-count` stayed `u32:0` on every redelivery**
  and `first-acquirer` remained null. Releasing 4 times kept the message in the queue and
  never dead-lettered it despite `maxDeliveryCount=2`.
- **Reject** (`state rejected` with error condition symbol + description, settled=true):
  a single rejection dead-lettered the message immediately; no redelivery and no
  disposition/flow/detach frame was returned to the receiver. Both a custom condition
  (`com.spike:first-reject`, description “spike first rejection reason”) and
  `amqp:internal-error` behaved identically. A release followed by a reject also
  dead-lettered immediately.
- **DLQ message after reject** (receiver source `<queue>/$deadletterqueue`): sections were
  `header [null,null,null,null,u32:0]`, `delivery-annotations {x-opt-lock-token: uuid}`,
  `message-annotations {x-opt-enqueued-time, x-opt-sequence-number, x-opt-locked-until,
  x-opt-message-state: i32:0}`, original `properties`, original `application-properties`
  (only user marker), original `data`. **The rejected error condition and description do
  not appear anywhere in the DLQ message**; there are no `DeadLetterReason` /
  `DeadLetterErrorDescription` keys on this path. `x-opt-message-state` was observed as
  `i32:0`.
- **Lock-expiry path vs maxDeliveryCount** (`sb_lock_expiry_max.py`, 60 s lock):
  delivery 1 had header delivery-count 0 and no message-state. Leaving it unsettled and
  closing the connection caused redelivery after lock expiry (~60 s; poll at 60.0 s) with
  new lock-token/locked-until, header delivery-count `u32:1`, and added
  `x-opt-message-state: i32:0`. Leaving the second delivery unsettled caused the message
  to leave the main queue; the DLQ received it with header delivery-count `u32:2`,
  `x-opt-message-state i32:0`, and **application-properties gained**
  `DeadLetterReason: str:MaxDeliveryCountExceeded` and
  `DeadLetterErrorDescription: str:Message could not be consumed after 2 delivery
  attempts.`. So `maxDeliveryCount` is enforced on the lock-expiry/abandon path (two
  attempts), not on explicit AMQP `released` dispositions, and a `rejected` disposition
  dead-letters immediately without consulting it.

### 6. Service Bus detach/close with unsettled delivery; epochs
- `detach(handle, closed=false)` with an unsettled delivery was echoed by the broker;
  reattaching a new link (handle 1) on the same connection did not receive the delivery
  within 4 s. Closing the connection likewise did not release it immediately. A fresh
  connection received the message only after the 60 s lock expired (clean test measured
  redelivery 63.6 s after first delivery with 4 s polling granularity), with header
  delivery-count `u32:1`, a new `x-opt-lock-token`/`x-opt-locked-until`, same
  enqueued-time/sequence-number, and `x-opt-message-state i32:0`.
- No AMQP link-epoch field exists on the wire; attach/begin carry no epoch. Reattachment
  uses a fresh link handle and the old delivery is not redelivered on the new link until
  lock expiry. Local `AmqpLeanIn` epoch numbers are client-side only.

### 7. Service Bus send outcome (wire)
- Unsettled sender transfer (`settled=false`, link settle null/0/2) → broker sends
  `disposition [role=true, first=0, last=null, settled=true, state accepted]`
  (5 fields; no batchable field). This is the only positive wire confirmation of enqueue.
- Transfer with `settled=true` (under `snd-settle-mode` 0/unsettled) → no disposition
  frame after transfer (observed after 2 s reply window). (Whether Service Bus enqueued
  the settled transfer was not separately received before cleanup; mark unverified.)
- Send failure outcomes seen:
  - Application-property binary → disposition `rejected(error …)` settled=true with
    condition `amqp:link:message-size-exceeded` and the serialization description above.
  - Malformed section/property (string content-type) → link `detach(closed=true,
    error amqp:invalid-field "format code '0xA1' …")`; no disposition for the transfer.
  - Target entity missing → attach then `detach(not-found)` (failure before transfer).
  - Missing sender target → `end(amqp:resource-locked …)` (no flow).
- Therefore on Service Bus, `sent` can be defined only after accepting disposition is
  received for an unsettled transfer; `failed` is a rejected disposition or a link
  detach/close/attach error with a condition (or local encode/credit refusal); `unknown`
  is a transfer written without a disposition (connection lost before disposition, or a
  settled transfer where the broker sends no ack).

### 8. RabbitMQ AMQP 1.0 addressing, vhost, SASL, settle modes
- TLS listener 15671 with fixture cert; `PLAIN`/`guest` accepted (code 0) with empty
  authorization identity and initial response `\0guest\0guest`; `sasl-init` hostname null
  also accepted. Wrong password gave `sasl-outcome` code 1.
- **Open hostname / vhost**: RabbitMQ 4.3.1 maps `open.hostname` only when it begins
  literally `vhost:`; the vhost name is the remainder **as raw bytes** (no percent
  decoding; `vhost:%2F` looks for a vhost literally named `%2F`). Any other hostname
  (including `/`, `spike-vh`, empty, or omitted) silently selects the default vhost `/`.
  Verified: `vhost:spike-vh` reached queue `/queues/vhtest` in vhost `spike-vh` (and not
  `/queues/spike-q`); `vhost:/` reached `/queues/spike-q`; bare `spike-vh` fell back to
  vhost `/`. Unknown vhost (`vhost:nope`, `vhost:%2F`) caused the broker to close the
  TCP connection after ~3 s (client saw EOF, no AMQP close frame in our capture); broker
  log recorded handshake error `amqp:unauthorized-access` “virtual host '<name>' does not
  exist”.
- **Addressing**: sender target is `/queues/<percent-encoded queue>`; sender source is
  optional/ignored (absent accepted and transfer accepted). Receiver source is
  `/queues/<...>` and required (`source=null` → attach echo then `detach` `amqp:invalid-field`
  “Attach refused: source_required”); receiver target is optional (absent accepted and
  delivered). Sender exchange target `/exchanges/<exchange>/<routing-key>` accepted;
  receiver exchange source `/exchanges/amq.direct` refused with `amqp:invalid-field`
  “Attach refused: {amqp_address_v1_not_permitted, <<"/exchanges/amq.direct">>}”.
  Wrong/missing queue → attach then `detach(closed=true, error amqp:not-found)` “no queue
  '<name>' in vhost '<vhost>'”. Swapped sender/receiver roles gave
  `amqp:invalid-field` `{amqp_address_v1_not_permitted, <<...>>}`. Sender target absent
  crashed the broker session handler: `end` with `amqp:internal-error` and an Erlang
  `function_clause` stack trace (`rabbit_amqp_session:ensure_target/... undefined`);
  clients must require a target.
- **Terminus fields** on sender target (address, durable uint 0/1/2, expiry-policy
  `never`, timeout 60000, dynamic false, capabilities symbol array) were all accepted and
  echoed. RabbitMQ also accepted a boolean `durable` (echoed as boolean), though the
  generated surface declares it a uint choice; use uint.
- Broker sender attach echo: `[name, handle0, role true, snd-settle-mode echoed/null,
  rcv-settle-mode u8:0, source padded, target padded, null×3, max-message-size
  u64:16777216, null×3]`; broker sender flow (7 fields): `[next-incoming-id 0,
  incoming-window 400, next-outgoing-id 0, outgoing-window 4294967295, handle0,
  delivery-count 0, link-credit 170]`.
- Broker receiver attach echo: source has 11 fields including distribution-mode
  `sym:move`, default-outcome `{released: []}`, outcomes
  `["amqp:accepted:list","amqp:rejected:list","amqp:released:list","amqp:modified:list"]`,
  initial-delivery-count u32:0, max-message-size 16777216; no broker flow until client
  sends flow. Received transfers have `settled=false` explicitly, `more=false`, and
  delivery-tag big-endian delivery-id (e.g. `00000002`).
- **Settle modes**: sender `snd-settle-mode` 0/1/2 attach accepted; `snd-settle-mode=0`
  and `2` with unsettled transfer got accepted disposition; `snd-settle-mode=1` with an
  unsettled transfer produced `detach(closed=true, error amqp:invalid-field)` “sender
  settle mode is 'settled' but transfer settled flag is interpreted as being 'false'”.
  Receiver `rcv-settle-mode=0/first` accepted; `1/second` refused with
  `detach(amqp:not-implemented)` “rcv-settle-mode second not supported”.
- Credit: receiver credit 1 delivered one transfer; accept produced no further transfer
  until a new flow (`delivery_count=1, next_incoming_id=1, link_credit=1`), which delivered
  delivery-id 1.

### 9. RabbitMQ message fidelity, settlement, DLQ, requeue
- **Fidelity** (same full message as Service Bus, plus binary app property): all
  properties fields preserved (`content-type`/`content-encoding` symbols, `creation-time`,
  `group-id`, `reply-to-group-id`; `absolute-expiry-time` stays null, not computed from
  TTL); header `[durable=true, priority=5, ttl=60000, first-acquirer=true,
  delivery-count=0]`; no delivery-annotations; message-annotations added
  `x-exchange: str:""`, `x-routing-key: str:"spike-q"`, and client annotation preserved;
  application-properties string/`uint`/`ulong`/`bool`/**binary** all preserved
  (`bin:020406`); Data body preserved. A bare Data-only message gets no properties
  section and no generated message-id (unlike Service Bus). Non-string message-id and
  correlation-id (`ulong`/`uuid`/`binary`) all round-trip exactly; correlation-only
  properties keeps leading null fields.
- **Accept** removes the message (management count 0).
- **Release**: requeued immediately; redelivery has same delivery tag, header
  `first-acquirer` flips `true`→`false`, but header `delivery-count` stayed `u32:0`
  through three explicit release cycles. Closing the connection with an unsettled
  delivery and reconnecting produced header `first-acquirer=false, delivery-count=u32:1`
  (even after three prior releases it was 1). No redelivered annotation/field exists.
- **Reject with error** (condition + description, either custom `com.spike:rmq-reject`
  or `amqp:internal-error`): immediate dead-letter via the declared DLX; no redelivery.
  DLQ message (`source=/queues/spike-dlq`) sections: header
  `[false, null, null, false, u32:1]`; message-annotations:
  `x-last-death-reason: str:rejected`, `x-last-death-queue: str:spike-q`,
  `x-last-death-exchange: str:""`, `x-first-death-reason: str:rejected`,
  `x-first-death-queue: str:spike-q`, `x-first-death-exchange: str:""`,
  `x-opt-deaths: array[map{queue: str:spike-q, reason: sym:rejected, count: u64:1,
  first-time: ts, last-time: ts, exchange: str:"", routing-keys: array[str:spike-q]}]`,
  `x-routing-key: str:spike.dlq`, `x-exchange: str:spike-dlx`; original properties and
  application-properties preserved; Data preserved. **The rejected error condition and
  description are not stored anywhere in the DLQ message**; the death reason is the
  generic `rejected` (the `x-opt-deaths` reason is symbol `rejected`). Management queue
  counters lagged the wire (DLQ showed 0 messages immediately after reject, then the
  message was delivered on the wire).
- **DLX/DLQ declaration**: queue `spike-q` declared with
  `x-dead-letter-exchange=spike-dlx`, `x-dead-letter-routing-key=spike.dlq`; exchange
  `spike-dlx` type direct; queue `spike-dlq` bound with routing key `spike.dlq`. An
  explicit policy was not used; queue-declaration arguments were used.
- **Detach/close with unsettled delivery**: `detach(closed=false)` with unsettled
  delivery → echoed detach; new connection received redelivered message ~1.35 s later
  (including 0.5 s client sleep + reconnect) with `first-acquirer=false`,
  `delivery-count=u32:1`, same tag. Abrupt TCP close → redelivery ~0.65 s later, same
  header values. RabbitMQ requeues immediately on link/connection loss (no lock window).
- **Send outcome**: unsettled transfer → disposition `[role=true, first=0, last=null,
  settled=true, accepted]`. Transfer with `settled=true` → no reply; management showed
  the message enqueued (`messages=1`). `snd-settle-mode=1` with unsettled transfer →
  detach `amqp:invalid-field` (above). Nonexistent target queue → attach then detach
  `amqp:not-found`; missing target → `end` `amqp:internal-error` function_clause stack
  trace.

### 10. Code-side anchors and minimal B1–B3 API shapes (read-only, `ef3b7a9`)

**B1 — named queue addressing, open hostname/vhost, per-source options**
- `lean/Client/Connection.lean:100` (`Request.open` only `containerId`),
  `:126` (`openBody` builds `.list [.string containerId]`), `:209` (`step`).
  Add an optional hostname to `Request.open` (e.g. `open (containerId : String)
  (hostname : Option String := none)`) and emit the second field only when `some`;
  default `none` keeps existing open bytes.
- `lean/Client/Link.lean:208` (`Request.attach (name role initialDeliveryCount)`),
  `:354` (`attachBody`; sender writes null placeholders at fields 6/7 and
  initial-delivery-count at field 10; receiver stops after role), `:425` (`attach`).
  Extend attach to carry source target addresses (e.g. address fields for source and
  target, plus optional settle modes if needed) and emit `described source(0x28)` and
  `described target(0x29)` with an address string at field 1, trailing fields omitted.
  For both brokers: sender target = entity/queue; receiver source = entity/queue;
  emitting sender source=link id and receiver target=link id is accepted by both and
  matches docs, although Service Bus and RabbitMQ both tolerated missing source on sender
  and missing target on receiver. Default `none` must leave the current null/omitted
  shape to preserve existing wire pins.
- `packages/amqp-leanin/AmqpLeanIn/Driver.lean:91` (`containerId`), `:97`/`:100`
  (fixed link names `"send"`/`"receive"`), `:112` (`Options`), `:1296` (opens with
  `containerId`), `:1307`/`:1310` (attaches fixed links with no addresses).
  Add options for open hostname and send/receive link addresses (defaults none), and
  thread them into `Connection.Request.open` and `Link.Request.attach`.
- `packages/amqp-leanin/AmqpLeanIn/Supervisor.lean:73` (`Options`),
  `:160` (`reattach` fixed link order), `:472` (`clientOptionsFor`): pass through new
  options; keep link order/names and old defaults.
- `packages/amqp-leanin/AmqpLeanIn/Service.lean:52` (`Source`: host/port/clock/handler/
  prepare only), `:69` (`Options`), `Host.lean:429` (`supOptionsFor`): add per-source
  options for open hostname/vhost, sender target, receiver source (and optional link
  ids), defaulted to preserve existing `Source` construction.
- Profiles: `lean/Client/Profile/ServiceBus.lean:53` already renders queue as bare entity
  and topic-subscriber as `<topic>/subscriptions/<sub>`; `RabbitMQ.lean:102` renders
  `/queues/...`, `/exchanges/...` with RFC 3986 segment encoding. RabbitMQ's connection
  vhost is **not** a path segment: it must be `"vhost:" ++ vhost` in open.hostname (raw,
  no percent encoding), or the default `/`; Service Bus requires a non-empty open
  hostname. Consider adding a profile-level connection-name renderer or a per-source
  hostname/vhost option; do not reuse `renderAddress` for vhost syntax.

**B2 — message fidelity and raw header/annotation accessors**
- `lean/Client/Message.lean:47` (`Message.sections : List Value`), `:60` (`isSection`),
  `:69`/`:76` (encode section/message), `:110` (`decodeMessage`). Encode/decode already
  preserve all sections and unknown described values in order; no change needed for
  wire fidelity. `lean/Spec/Message.lean:433` (`assumedHeaderFields`),
  `:692`/`:699` (`propertiesSection?`/`propertiesField?`) are on the typed
  `Spec.Message.Section` model, not `Client.Message`.
- Recommended additive accessors in `Client.Message` (no change to existing encode/decode
  or wire):
  - `sectionByDescriptor? (m : Message) (typeName : String) : Option Value` using
    `Generated.Oasis.descriptorOf` / `typeOfDescriptor`;
  - `sectionField? (m : Message) (typeName fieldName : String) : Option Value`;
  - `headerDeliveryCount (m : Message) : Nat := (header field "delivery-count" as
    uint).getD 0` (the generated default is 0; `Spec.Message.lean:433` records it);
  - `headerFirstAcquirer (m : Message) : Option Bool`;
  - `propertiesField? (m : Message) (name : String) : Option Value`;
  - `applicationProperty? (m : Message) (key : String) : Option Value`;
  - `annotation? (m : Message) (section : AnnotationSection) (key : String) : Option Value`
    (for `delivery-annotations`/`message-annotations`, symbol or ulong keys);
  - raw map/list access for broker markers (`x-opt-lock-token`, `x-opt-locked-until`,
    `x-opt-message-state`, `x-opt-deaths`, `DeadLetterReason`/`DeadLetterErrorDescription`
    in application-properties, `x-exchange`/`x-routing-key`).
- Important: do **not** add a `redelivered` header accessor; the AMQP 1.0 header section
  has no such field (`lean/Generated/Oasis/Fields.lean: header fields are durable,
  priority, ttl, first-acquirer, delivery-count`). Expose raw `delivery-count` and
  `first-acquirer`; the observed brokers differ in when delivery-count moves (see §5/§9),
  so callers must not silently equate it with an attempt count.
- Message typing notes: `content-type`/`content-encoding` are symbols in the generated
  surface; Service Bus rejects strings with a link `invalid-field` detach. Service Bus
  rejects binary application-property values; RabbitMQ accepts them. Service Bus
  auto-generates a string GUID message-id when absent; RabbitMQ preserves absence.

**B3 — reject-with-error, handler-chosen disposition, send outcome**
- `lean/Client/Settlement.lean:170` (`Delivery`), `:191` (`Request` has `reject
  (delivery)` no error), `:270` (`outcomeState` builds empty list), `:292`
  (`rejectedState` empty list), `:372`/`:385`/`:414` (disposition request and step).
  Add a reject-with-error path (e.g. new constructor
  `rejectWithError (delivery) (condition : String) (description : String)` or an
  `Option RejectError` parameter) and construct `rejected` state as
  `.described rejectedDesc (.list [.described errorDesc [.symbol condition, .string
  description]])` (`error` composite fields per generated surface: condition symbol,
  description string, info map optional). Keep the existing `.reject` producing empty
  error list to preserve AC16 wire expectations.
- `lean/Client/Disposition.lean:221` (`body`), `:244` (`checkState`), `:264` (`dispose`):
  `checkState` only verifies the state descriptor provides `delivery-state`; it does not
  validate rejected.error fields. `body` emits `state` verbatim at list item 5. No change
  is required to emit reject-error; optionally validate the error composite fields.
- `packages/amqp-leanin/AmqpLeanIn/Driver.lean:72` (`SettlementDecision` accept/release/
  reject), `:773` (`settleInbound` carries only role/deliveryNumber into
  `Settlement.Delivery`), `:908` (`handleDisposition` records raw state Value in
  ledger), `:1108` (`prepareSend`, transfer hardcodes `settled=false` at `:1144` and
  returns delivery-id immediately at `:1576`), `:1570` (`handleCommand` send/settle),
  `:1942`/`:1963` (`submitSend`/`submitSettlement`). Needed: a disposition decision that
  carries reject condition/description; propagation from `SettlementDecision` to
  `settleInbound`; a typed reader for a received `rejected.error` (condition/description)
  for send outcome; a pending-send map keyed by delivery-id so `send` can await a
  disposition accepted/rejected and resolve `unknown` on connection loss; optionally
  populate `Settlement.Delivery.deliveryCount`/`lockToken` from B2 raw header/annotation
  accessors. Existing `send : ... → Nat` should remain for AC compatibility; add a
  `sendOutcome`/tracked send returning `Sent | Failed(condition, description) | Unknown`.
- `packages/amqp-leanin/AmqpLeanIn/Supervisor.lean:679` (`settleAction`), `:818`
  (`handleCommand`), `:1083` (`send` returns Nat), `:1098`–`:1112`
  (`accept`/`release`/`reject`): add reject-with-error API and send-outcome API,
  propagating through Supervisor; keep existing accept/release/reject no-error and
  `send` returning Nat for SC compatibility. Loss handling (`handleLoss`/`onLoss`,
  `:520`/`:227`) should resolve pending send outcomes as `unknown`/link-detached
  appropriately.
- `packages/amqp-leanin/AmqpLeanIn/Service.lean:39` (`FailureDisposition`), `:48`
  (`Handler : Message → EAsync Client.Error Unit`), `:69` (`Options.failureDisposition`);
  `Host.lean:243` (`HandlerOutcome accepted|failed`), `:254` (`handlerOutcome`),
  `:266` (`runJob`), `:567` (`applyOutcome`: accepted→accept, failed→policy
  release/reject), `:610` (`processDelivery`, suspended path leaves delivery untouched;
  mailbox refusal becomes `.failed`). Replace the success/failure policy with a
  handler-returned disposition type, e.g. `Disposition := accept | release | reject
  (condition description)`, `Handler := Message → EAsync Client.Error Disposition`.
  Apply handler decisions directly (`accept`/`release`/`rejectWithError`). Fault path
  (raw exception, worker mailbox refusal, missing settlement) must leave the delivery
  unsettled or release it, never auto-reject; keep suspended/deadline-expired behavior
  (no settlement on late reply).
- Send outcome summary to encode: `sent` = unsettled transfer + accepted disposition;
  `failed` = disposition rejected(error condition/description), or link detach/close/
  attach with an error condition, or local encode/credit refusal; `unknown` = transfer
  written but connection/link lost before disposition, or a settled transfer with no
  broker disposition. Both brokers confirmed settled transfers return no disposition
  (RabbitMQ verified enqueue; Service Bus enqueue not separately verified before
  cleanup); RabbitMQ also enforces `snd-settle-mode=settled` vs transfer flag with a
  link detach error.

## Suggestions for B1–B5 (revised from the draft)

- **B1 (addresses, hostname/vhost, per-source options)**: implement optional source/target
  terminus addresses in `Client.Link.attachBody` for both roles and optional `open.hostname`
  in `Client.Connection.openBody`, threaded through Driver/Supervisor/Service/Source
  options and profile rendering. Evidence: Service Bus requires open.hostname non-empty
  and receiver source entity; RabbitMQ requires sender target and receiver source, vhost
  is `vhost:<name>`, receiver `rcv-settle-mode second` unsupported. Keep all new fields
  optional/default `none` so existing attached link bytes and open bytes (Connection test
  C8o, AC/SC/SV peer parsers) remain unchanged. Do not treat `durable` as boolean; the
  generated surface says uint choice. Consider rejecting missing sender target client-side
  (RabbitMQ broker crashes with `function_clause`).
- **B2 (fidelity + raw accessors)**: keep `Client.Message` freeform round-trip; add
  descriptor-resolving raw accessors for header/properties/application-properties/
  annotations as above. Evidence: both brokers preserve sections and non-string ids;
  Service Bus rejects binary application-properties and string content-type/encoding;
  header has no `redelivered` field; broker-added annotations differ (SB `x-opt-*` +
  delivery-annotations lock-token; RMQ `x-exchange`/`x-routing-key`). Document that
  `delivery-count` is not an attempt counter on release paths for either broker (SB
  release stayed 0 across 4 deliveries; RabbitMQ release stayed 0 across 3; lock expiry
  incremented to 1).
- **B3 (reject-with-error, handler disposition, send outcome)**: thread reject error
  through `Settlement.Request`/`Settlement.rejectedState`, keep Disposition emission
  generic, add `SettlementDecision` reject-with-error and handler-returned disposition
  in Service/Host (remove `FailureDisposition`; faults release/unsettled, never
  auto-reject), and add tracked send outcome with pending-delivery map + disposition
  parsing. Evidence: both brokers accept rejected(error condition+description), but
  **neither exposes that condition/description in the DLQ**; RabbitMQ DLQ records generic
  reason `rejected` in `x-death`/`x-last-death-*`, Service Bus DLQ after explicit reject
  has no dead-letter reason/description at all (only `x-opt-message-state: i32:0`).
  Service Bus maxDeliveryCount dead-letter (lock expiry twice) does expose
  `DeadLetterReason`/`DeadLetterErrorDescription` in **application-properties**. Service
  Bus release did not increment delivery-count or enforce maxDeliveryCount; RabbitMQ
  release requeued immediately with first-acquirer false and delivery-count 0; detach or
  connection close requeued immediately on RabbitMQ and increments delivery-count to 1,
  while Service Bus waits for 60 s lock expiry and then increments delivery-count.
  Send outcome: define `sent` only on accepted disposition of an unsettled transfer;
  treat rejected disposition/detach-with-error as failed; connection loss or settled
  transfer without disposition as unknown.
- **B4 (RabbitMQ live smoke)**: use RabbitMQ 4.3.1 with `rabbitmq_amqp1_0` enabled, TLS
  listener using existing fixture certs (SAN `localhost`/127.0.0.1, CA `trusted-ca.pem`),
  open hostname `vhost:<vhost>` (or default `/`), sender target `/queues/<q>`, receiver
  source `/queues/<q>` (target optional), `rcv-settle-mode=first` only, unsettled sender
  transfers for acked sends, queue arguments for DLX/DLQ; assert accept removes, release
  requeues (first-acquirer flips; delivery-count stays 0 until link/connection loss),
  reject dead-letters with `x-death` reason `rejected` (not condition/description), and
  detach/close requeues immediately. Avoid relying on management message counters
  immediately after reject (observed stats lag).
- **B5 (Service Bus profile/auth wiring + live smoke)**: set
  `Profile.ServiceBus.selectAuthentication` (`lean/Client/Profile/ServiceBus.lean:64`)
  to select `PLAIN` when offered (it currently returns `.none`), and parameterize
  `AmqpLeanIn.Auth` (`packages/amqp-leanin/AmqpLeanIn/Auth.lean:128` hardcodes RabbitMQ
  profile) so Service Bus uses the Service Bus profile/PLAIN path. Supply required
  non-empty `open.hostname` from per-source config; SASL PLAIN `\0policy\0key` works with
  empty authzid and optional `sasl-init` hostname. Keep Service Bus entity names raw
  (`<queue>`, `<queue>/$deadletterqueue`, `<topic>/subscriptions/<sub>`), no `/queues/`
  prefix; content-type/content-encoding must be symbols; no binary application-properties.
  Live smoke should expect: release requeues immediately without incrementing delivery
  count or enforcing maxDeliveryCount; reject dead-letters immediately with no DLQ reason
  metadata; lock-expiry abandonment increments delivery-count and maxDeliveryCount=2
  dead-letters with `DeadLetterReason=MaxDeliveryCountExceeded` and
  `DeadLetterErrorDescription` in application-properties. Clean up the scratch queue and
  any policies afterwards; never put namespace/RG/sub/key in outputs.

## Contract-impact notes (defaults preserve?)
- **AC1–AC20**: optional hostname/address fields defaulting to `none` preserve current
  open/attach bytes; `Client.send` signature returning `Nat` preserved with additive
  tracked send; existing `.reject` no-error preserved if new reject-with-error is an
  added constructor/path. AC16 deferred decisions expect `accepted`/`released`/`rejected`
  markers with empty rejected state; keep `.reject` producing empty error list. Any
  default that starts emitting a hostname or source/target would change wire bytes and
  risk `lean/Client/Test/Connection.lean` C8o and peer frame-pinned checks; keep defaults
  omitted unless explicitly configured.
- **SC1–SC13**: link names/order (`"send"`, `"receive"`), reattach behavior, accounting,
  `Supervisor.send → Nat`, and no-error accept/release/reject remain; new Options fields
  and new reject-with-error/send-outcome APIs should be additive. SC6 lost-epoch
  `linkDetached` behavior stays.
- **SV1–SV13b**: changing `Service.Handler` return type and removing
  `Options.failureDisposition`/`FailureDisposition` is a breaking API change; all service
  scenarios constructing handlers need to return a disposition (normal accept), and
  **SV5/SV6** (which assert failure policy release/reject and require
  `Options.failureDisposition`) must be replaced/re-pinned: fault path now must never
  auto-reject. SV7/SV8/SV9/SV13/SV13b accept/deferred/drain/credit behaviors can remain if
  the handler returns accept; SV9 deadline expiry no-settlement behavior should be kept
  (fault/suspended leaves unsettled). SV1–SV4 handler returns need compile updates.
  B2 accessors are additive; B1 per-source defaulted fields preserve existing scenarios.

## Remaining unknowns / not verified
- Service Bus wrong `open.hostname` accepted through open/begin under SASL PLAIN; whether
  an attach/send would later be rejected on hostname mismatch was not tested.
- Service Bus transfer with `settled=true`: no disposition observed; whether the message
  was enqueued was not separately verified (scratch queue deleted). Service Bus links with
  `rcv-settle-mode=second` were accepted but the two-disposition completion exchange was
  not exercised.
- Service Bus DLQ reason/description for explicit reject was absent in all parsed
  sections; raw DLQ bytes were parsed by our decoder (all sections dumped) and no extra
  keys/sections were present. Semantics of `x-opt-message-state: i32:0` were not decoded
  (same value appeared after lock expiry and in DLQ).
- Service Bus release with `settled=false` disposition, `modified` disposition, topic/
  subscription addressing, SASL MSSBCBS/ANONYMOUS/EXTERNAL, wrong-key lockout behavior,
  and queue-scoped policies were not tested.
- RabbitMQ exact delivery-count semantics on release vs link/connection requeue are
  observed empirically (0 on release, 1 after close/detach; 3 prior releases + close gave
  1, not 4); the implementation reason/queued-message property model was not inspected.
  RabbitMQ unknown-vhost wire response: client saw TCP EOF after ~3 s; broker log showed
  handshake error `amqp:unauthorized-access` (“virtual host '<name>' does not exist”) but
  no AMQP close frame was captured; content-type string acceptance (vs symbol),
  quorum/stream queues, multiple consumers, and policies vs queue arguments were not
  tested. RabbitMQ accepted boolean `durable` though generated surface says uint.
- Code-side analysis was read-only at `ef3b7a9`; no Lean build/tests were run. Line
  anchors are from this revision and will shift after implementation.

## Cleanup
- Service Bus scratch queue deleted via `az servicebus queue delete` (success, queue
  show rc=3, namespace queue count 0). No queue-scoped policies or other entities were
  created/touched. Runtime config/keys remained only in `/tmp/sb-spike` and were never
  printed in this report.
- RabbitMQ scratch queues (`spike-q`, `spike-dlq`, vhost queue `vhtest`), exchange
  `spike-dlx`, and vhost `spike-vh` deleted via management API; broker stopped with
  `rabbitmqctl stop`; port 15671 confirmed closed. Scratch files/data dirs remain in
  `/home/maren/.omp/wt/amqp-spike-firstbus` for inspection/discard.
