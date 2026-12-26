# Message behavior contract

`amqp-leanin-message-contract` is a compiled Lean caller over the public
`AmqpLeanIn.Client` and `AmqpLeanIn.Supervisor` message surfaces and the
`SpecAMQP.Client.Message` raw accessors. It drives one scenario per invocation
(`MS1`–`MS4`) against the independent loopback TLS peer `peer.py` and binds
peer-parsed sections, received messages, and accessor results to the fixed
fixtures.

Exit status 0 means the scenario's own assertion holds (`<ID>: pass`), 1 means
its own assertion failed (`ASSERT:`), and 2 means a setup failure that never
reached the assertion (`SETUP:`).

## Boundary and fixtures

The peer binds `127.0.0.1` port `0`, prints `READY <port>`, and completes the
AMQP handshake. It parses and reports the caller's frames and sent fixtures and
makes no assertions. It has no outcome timer; the driver bounds only setup and
liveness with host time. The fixed PEM files under `../channel/fixtures/` are
read read-only; no certificate or randomness is generated. The peer loads the
client peer's connection and frame helpers read-only from `../client/peer.py`.
Message section octets use the AMQP 1.0 value grammar, preserving integer widths
and map item counts.

The fixed message sections are defined identically in `MessageDriver.lean` and
`peer.py`:

* `MSG1` — header plus delivery-annotations, message-annotations, properties
  (including symbol `content-type` `application/json` and `content-encoding`
  `identity`), application-properties with string, uint, ulong, long, boolean
  and binary values, an unknown described section, and one Data body with
  payload `(17*i + 5) mod 256` for 29 octets;
* `EPOCH1`/`EPOCH2` — the same non-header sections with header
  `delivery-count` `.uint 0`/`.uint 1` and `first-acquirer`
  `.boolean true`/`.boolean false`;
* `MS3A` — only a Data section with payload `(11*i + 3)` for 17 octets;
* `MS3B` — header with present `.boolean false`/`.uint 0` and `ttl` `.uint 500`,
  present properties, application-properties with a present zero value, a
  present `.null` map value and a symbol key that does not match its string
  query, delivery and message annotation maps with symbol, ulong, uint, long
  and string keys, a present `.null` map value, and one Data body;
* `MS3C` — a header variant with explicit null `ttl` and omitted trailing
  fields, a properties list of explicit nulls, and one Data body.

## Peer reports and controls

Report lines are space-separated tokens:

```
READY <port>
CONNECT <n>
SECTIONS <id> <tag-hex> <format> <count> <section-hex> ...
INBOUND <id> <tag-hex> <payload-hex>
DISPOSITION role=<role> first=<n> last=<n> settled=<bool> state=<marker> octets=<n>
RESET_DONE
STATS attempts=<n> conns=<n>
FRAME close
```

Peer stdin commands are `RESET` (drop the active `ms4` connection and report
`RESET_DONE`) and `PROBE` (report `STATS attempts=<n> conns=<n>`).

## Scenarios

### MS1

**Message fidelity and raw accessors through send and receive.**

**Actor:** a compiled `AmqpLeanIn.Client` caller on an owner-lane episode.

**Boundary:** public `AmqpLeanIn.Client` `connect`, `send`, `receive`, `close`
and the `SpecAMQP.Client.Message` accessors; independent loopback TLS peer.

**Given:** the peer mode `ms1` parses the caller's outbound Transfer sections;
the caller sends `MSG1`; the peer echoes the same section octets unchanged on
its Transfer with delivery id 0 and tag `00000000`.

**When:** the caller connects, sends `MSG1`, reads the peer-parsed outbound
section report and echo report, receives the echoed message, queries every
accessor, and closes.

**Then:** the peer-parsed section count and decoded sections equal `MSG1`; the
received message equals `MSG1` by value; `sectionByDescriptor?` finds the
declared sections and returns `none` for absent/unknown types; header
`delivery-count` is `some (.uint 3)`, `first-acquirer` is
`some (.boolean false)`, and the remaining header fields are the sent raw
values; properties `content-type` and `content-encoding` are the sent symbols;
each application-property key returns its exact raw constructor (string, uint,
ulong, long, boolean, binary) and an absent key returns `none`; delivery and
message annotation symbols and ulong keys return their exact raw values; the
unknown described section remains at its wire index; no `redelivered` field
matches.

### MS2

**Header delivery-count and first-acquirer raw values across release and
redelivery.**

**Actor:** a compiled `AmqpLeanIn.Client` caller in deferred mode.

**Boundary:** public `connect`, `receiveDeferred`, `release`, `close`, and the
raw header accessors; peer mode `ms2`.

**Given:** the peer delivers `EPOCH1` (header `delivery-count` `.uint 0`,
`first-acquirer` `.boolean true`); after the caller releases it, the peer reports
the released disposition and redelivers on the same link as `EPOCH2` with a
distinct delivery id and tag and header `.uint 1`/`.boolean false`, preserving
the other sections.

**When:** the caller receives delivery one, reads the header accessors, releases
it, reads the peer's released disposition report, receives delivery two, reads
the header accessors, and closes.

**Then:** delivery one yields `some (.uint 0)` and `some (.boolean true)`,
delivery two yields `some (.uint 1)` and `some (.boolean false)`; the raw
constructors are not normalized or defaulted; both received messages equal the
fixed epoch messages section for section; the peer disposition line has
receiver role, matching first/last delivery id, settled true, and the released
outcome marker; no `redelivered` field matches.

### MS3

**Present and absent values are distinct at the client boundary.**

**Actor:** a compiled `AmqpLeanIn.Client` caller.

**Boundary:** public `receive` and the raw accessors; peer mode `ms3`.

**Given:** the peer delivers `MS3A` (only Data), then `MS3B` (present zero/false
header values, present properties, application-properties with zero, null map
value and symbol/string key distinction, annotations with present, absent and
null-valued keys and distinct key constructors), then `MS3C` (explicit null and
omitted header/properties fields).

**When:** the caller receives all three and queries every accessor on each.

**Then:** every accessor on `MS3A` returns `none` (and its data section is
found); on `MS3B` present `.uint 0` and `.boolean false` return `some`, present
properties return their exact symbols/values, absent application-property keys
return `none`, a present key with `.null` value returns `some .null`, absent
annotation keys return `none`, and wrong key constructors return `none`; on
`MS3C` explicit null and omitted list fields return `none` while present header
fields return their values.

### MS4

**Sections and raw header values survive supervisor reattach.**

**Actor:** a compiled `AmqpLeanIn.Supervisor` caller with injected
`HarnessClock`.

**Boundary:** public `AmqpLeanIn.Supervisor` `connect`, `receive`, `accounting`,
`close`, the injected clock, and the raw accessors; peer mode `ms4`.

**Given:** epoch 1 delivers `EPOCH1`; the peer drops the connection on stdin
`RESET` after the caller's first receive; after the caller advances the
injected clock to the armed 100 ms retry deadline, epoch 2 attaches and
delivers `EPOCH2` with the same sections and changed header values.

**When:** the caller connects, receives epoch 1 and reads accessors, probes the
peer, resets the peer, advances the injected clock through a 99 ms marker to
the 100 ms deadline, receives epoch 2 and reads accessors, reads accounting
epochs, and closes.

**Then:** epoch 1 exposes `some (.uint 0)` and `some (.boolean true)` and
epoch 2 exposes `some (.uint 1)` and `some (.boolean false)` with all other
accessor bindings preserved; `received.epoch` and supervisor accounting epoch
are 1 then 2; at the 99 ms marker the peer still reports `attempts=1 conns=1`;
no assertion reads elapsed host time and no `redelivered` field matches.

## Building and running

From the repository root, in the `leanin` shell:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#leanin --command bash -euc '
cd packages/amqp-leanin
LAKE_NO_CACHE=1 lake build
LAKE_NO_CACHE=1 lake build amqp-leanin-message-contract
'
```

Run a scenario from this directory with the relative fixture paths:

```sh
env -u LD_LIBRARY_PATH ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-message-contract MS1
```

Replace `MS1` with `MS2`, `MS3`, or `MS4`.
