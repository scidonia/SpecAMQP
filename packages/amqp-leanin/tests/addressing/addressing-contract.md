# Addressing behavior contract

`amqp-leanin-addressing-contract` is a compiled Lean caller over the public
addressing surfaces of `AmqpLeanIn.Client`, `AmqpLeanIn.Supervisor`, and
`AmqpLeanIn.Host`. It drives one scenario per invocation (`AD1`–`AD5`) against
the independent loopback TLS peer `peer.py` and binds the parsed wire fields to
the strings configured through the public API.

Exit status 0 means the scenario's own assertion holds, 1 means its assertion
failed (`ASSERT:`), and 2 means a setup failure (`SETUP:`). Each successful run
prints `<ID>: pass`.

## Boundary and fixtures

The peer binds `127.0.0.1` port `0`, prints `READY <port>`, and completes the
AMQP handshake (protocol header, open, begin, two client attach frames). It
parses and reports the wire fields and makes no assertions. It has no outcome
timer; the driver bounds only setup and liveness with host time.

Fixtures are the fixed PEM files under `../channel/fixtures/` read read-only:
`trusted-ca.pem` for the client/supervisor/host CA option and
`trusted-leaf.pem`/`trusted-leaf-key.pem` for the peer certificate. No
certificate or randomness is generated. The peer loads the AMQP value and frame
codec read-only from `../client/peer.py`.

The network host is the fixed `localhost`; configured AMQP hostnames and
terminus addresses are wire strings only. No DNS or non-loopback address is
used.

## Scenarios

### AD1

A configured `AmqpLeanIn.Client` connection with `openHostname` and
all four link terminus addresses (`senderSource`, `senderTarget`,
`receiverSource`, `receiverTarget`) distinct. The peer-parsed open field 2
equals the configured hostname and field 1 equals `"amqp-leanin-client"`;
the `"send"` attach carries sender role, the source/target composites with
the generated descriptors and configured addresses at terminus field 1,
null settlement placeholders at fields 4, 5, 8, 9, and field 10
`initial-delivery-count` 0; the `"receive"` attach carries receiver role,
the configured source/target composites, null fields 4 and 5, and no fields
8, 9, or 10.

### AD2

Service Bus profile rendering: `BrokerProfile.renderAddress` for
the Service Bus profile renders a two-segment topic/subscription address
(`["b1-topic", "b1-sub"]`) to sender target `b1-topic` and receiver source
`b1-topic/subscriptions/b1-sub`. The peer parses the open hostname equal to
the configured wire string, the sender target and receiver source equal to
the renderer outputs, and unconfigured sides unset; no driver-level
rewriting occurs.

### AD3

RabbitMQ profile rendering: `BrokerProfile.renderAddress` for the
RabbitMQ profile renders `["queues", "b1 queue"]` and
`["queues", "b1 queue/in"]` to `/queues/b1%20queue` and
`/queues/b1%20queue%2Fin`. The open hostname is the raw configured
`vhost:b1-vhost` string; the sender target and receiver source equal the
renderer outputs, with unconfigured sides unset and no percent-decoding or
rewriting by the driver or peer.

### AD4

A `AmqpLeanIn.Supervisor` with configured addressing and an
injected `HarnessClock`. Epoch 1's peer-parsed open hostname and sender and
receiver source/target equal the configured values, with attach arrival order
`"send"` then `"receive"`. The peer drops the connection on stdin `RESET` and
reports `RESET_DONE`; the driver waits for the armed retry timer, advances
the injected clock to its deadline, and observes epoch 2 carrying the same
configured values on a distinct peer connection. No assertion reads elapsed
host time or asserts the retry instant.

### AD5

`AmqpLeanIn.Host.start` with two `Service.Source` values `"A"` and
`"B"` on the same loopback listener, each with a distinct clock and distinct
configured addressing. The host accounting rows name `"A"` then `"B"` with
empty ledgers; the peer reports two connections whose parsed open hostname
and sender/receiver source and target composites equal the two configured
source tuples, each with sender-before-receiver attach order. Pairing is by
exact configured values, not connection arrival order. `Host.close` rows also
name `"A"` then `"B"`.

The default sender and receiver attach lists are unchanged when addresses are
unconfigured: the sender list reaches field 10 with null fields 4–9, and the
receiver list stops after the role.

## Peer report lines

Report lines are space-separated `key=value` tokens:

```
READY <port>
OPEN conn=<n> container-id=<value> hostname=<value>
ATTACH conn=<n> name=<value> handle=<value> role=<role> f4=<value> f5=<value> f6=<value> f7=<value> f8=<value> f9=<value> f10=<value>
CONNECT <n>
RESET_DONE
STATS conns=<n>
```

A `<value>` token is `absent` when the attach/open field list stops before that
index, `null` for AMQP null, `str.<hex>` for a string (hex of its UTF-8 bytes),
`sym.<hex>`, `bin.<hex>`, `int.<n>`, `bool.true`/`bool.false`,
`list.<n>[...]` for a list, or `described.int.<descriptor>(<body>)` for a
described value. The descriptor is an integer token; a terminus with one configured
address therefore appears as
`described.int.<descriptor>(list.1[str.<hex>])`, binding the descriptor, the
single-element inner list, and the address at terminus field 1.

Stdin commands accepted by the peer are `RESET` (drop the active connections
and report `RESET_DONE`) and `PROBE` (report `STATS conns=<n>`).

## Building and running

From the repository root, in the `leanin` shell:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline --no-update-lock-file .#leanin --command bash -euc 'cd packages/amqp-leanin && LAKE_NO_CACHE=1 lake build && LAKE_NO_CACHE=1 lake build amqp-leanin-addressing-contract'
```

Run a scenario from this directory with the relative fixture paths:

```sh
env -u LD_LIBRARY_PATH ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-addressing-contract AD1
```

Replace `AD1` with `AD2`, `AD3`, `AD4`, or `AD5`.
