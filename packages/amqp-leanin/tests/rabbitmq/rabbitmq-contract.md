# RabbitMQ live smoke contract

The RabbitMQ live smoke drives the generic AMQP 1.0 client mechanism against a
local pinned RabbitMQ 4.3.1 broker over a loopback TLS listener. The operator
boundary is the off-gate script invocation
`bash packages/amqp-leanin/scripts/rabbitmq-smoke.sh` run from the repository
root in the `rabbitmq-smoke` development shell; its captured observation lines
and installed sanitised transcript are the observable outcome. The compiled
Lean driver `amqp-leanin-rabbitmq-smoke` takes one scenario identifier argument
(`RMQ1`–`RMQ5`) and drives only the public `AmqpLeanIn.Client` and
`AmqpLeanIn.Auth` surfaces plus the public raw `SpecAMQP.Client.Message`
accessors and `SpecAMQP.Client.Profile.RabbitMQ` address renderer, with a
`HarnessClock` and no timeout or elapsed-host-time assertion. The independent
observer `observer.py` uses only the Python standard library to query the
management HTTP API and to speak raw AMQP 1.0 over TLS, independent of the
Lean client and driver.

## Paths

- Contract: `packages/amqp-leanin/tests/rabbitmq/rabbitmq-contract.md`
- Lean driver: `packages/amqp-leanin/tests/rabbitmq/RabbitMQSmoke.lean`
  (root module `RabbitMQSmoke`, Lake target `amqp-leanin-rabbitmq-smoke` in
  `packages/amqp-leanin/lakefile.lean`)
- Independent observer and raw probe:
  `packages/amqp-leanin/tests/rabbitmq/observer.py`
- Orchestrator: `packages/amqp-leanin/scripts/rabbitmq-smoke.sh`
- Generated sanitised transcript:
  `packages/amqp-leanin/tests/rabbitmq/rabbitmq-live-transcript.txt`
- Reused read-only TLS fixtures:
  `packages/amqp-leanin/tests/channel/fixtures/trusted-ca.pem`,
  `trusted-leaf.pem`, `trusted-leaf-key.pem`
- Broker exposure: additive `nixpkgs-rabbitmq` input in `flake.nix` and
  `flake.lock`, `packages.${system}.rabbitmq-server`, and the
  `rabbitmq-smoke` development shell

## Running the smoke

The live run is a manual, off-gate invocation and is never part of
`scripts/gate.sh` or any broker-free contract suite. From the repository root:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#rabbitmq-smoke --command bash \
  packages/amqp-leanin/scripts/rabbitmq-smoke.sh
```

When the compiled driver binary is absent or stale, build it first in the same
shell:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#rabbitmq-smoke --command bash -euc '
cd packages/amqp-leanin && LAKE_NO_CACHE=1 lake build && \
  LAKE_NO_CACHE=1 lake build amqp-leanin-rabbitmq-smoke
'
```

Exit status 0 means every driver scenario and independent observation held,
1 means an assertion failed, and 2 means a setup failure. The script starts a
scratch broker node `rabbit_smoke_<pid>@localhost` on dynamically allocated
loopback ports with a temporary untracked home/mnesia/log/config directory,
runs `RMQ1`–`RMQ7` in order, scans the transcript for the generated password
and its Basic authorization header against a same-detector positive control,
atomically installs the sanitised transcript, stops the broker node, removes
the scratch directory, and appends
`cleanup: broker-stopped=true scratch-removed=true`.

## Mock and fixture shape

No external service, network target, or model call is reached outside the
local broker. The only randomness is the runtime scratch material the script
generates for the broker and client setup: the scratch credential, the Erlang
cookie, and OS-selected loopback ports; no fixed input, expected value, or
assertion depends on randomness. The broker is the real local RabbitMQ 4.3.1
started from the pinned `nixpkgs-rabbitmq` input on loopback `127.0.0.1` with
a TLS listener using the existing channel fixtures; a scratch vhost/user/
queue/DLX/DLQ topology and a generated runtime-only credential live only in
the removed scratch directory. The driver uses a fixed synthetic message:

- 29-byte Data payload: byte `i` is `(17*i + 5) mod 256`
- header: `durable=true`, `priority=5`, `ttl=60000`
- properties: `message-id` ulong `4242`, `to` string `smoke-q`, `subject`
  string `rabbitmq smoke`, `correlation-id` binary `cafebabe`, `content-type`
  symbol `application/smoke`, `content-encoding` symbol `identity`,
  `creation-time` timestamp `1700000000000`, `group-id` string `smoke-group`,
  `reply-to-group-id` string `smoke-reply-group`
- application-properties: `text` string `value`, `uint` uint `7`, `ulong`
  ulong `9`, `flag` boolean `true`, `bytes` binary `020406`
- message annotation: `x-smoke-marker` string `synthetic-marker`

## Base observation

At base revision `49effef02ddc48c336f527738d2422b46af2e1a5`, all seven
scenarios are classified `Reachability: new surface`: the intended external
boundary (an operator running the RabbitMQ live smoke script against a local
pinned broker) does not exist at the base under any name, so no pre-change
assertion observation exists.

**Absence evidence.**

- `git show 49effef02ddc48c336f527738d2422b46af2e1a5:packages/amqp-leanin/scripts/rabbitmq-smoke.sh`
  exits 128 with
  `fatal: path 'packages/amqp-leanin/scripts/rabbitmq-smoke.sh' exists on disk, but not in '49effef02ddc48c336f527738d2422b46af2e1a5'`.
- `git ls-tree -r --name-only 49effef02ddc48c336f527738d2422b46af2e1a5 -- packages/amqp-leanin/tests/rabbitmq packages/amqp-leanin/scripts`
  prints nothing and exits 0 (neither directory exists at base).
- `git show 49effef02ddc48c336f527738d2422b46af2e1a5:flake.nix | grep -n -i rabbitmq`
  prints nothing and exits 1.
- `git show 49effef02ddc48c336f527738d2422b46af2e1a5:flake.lock | grep -n 'nixpkgs-rabbitmq'`
  prints nothing and exits 1.
- `git show 49effef02ddc48c336f527738d2422b46af2e1a5:packages/amqp-leanin/lakefile.lean | grep -n -i rabbitmq`
  prints nothing and exits 1 (no `amqp-leanin-rabbitmq-smoke` target or
  `RabbitMQSmoke` root module).
- Therefore the `RMQ` driver, observer, and script entry points are absent and
  the scenario `Then` assertions have no base boundary to reach.

**Equivalent-exposure check.** Searching the base tree for the boundary under
other names:

- `git grep -n -i -e rabbitmq-smoke -e RabbitMQSmoke -e rabbitmq-server -e 'tests/rabbitmq' 49effef02ddc48c336f527738d2422b46af2e1a5 -- ':!RECORD' ':!ROADMAP.md'`
  prints nothing and exits 1: no smoke script, driver, observer, target, or
  contract route exists under another name.
- `git grep -n 'RabbitMQ' 49effef02ddc48c336f527738d2422b46af2e1a5 -- packages/amqp-leanin flake.nix`
  exits 0 and lists only the pure RabbitMQ profile/renderer
  (`AmqpLeanIn/Auth.lean`, `Profile.RabbitMQ`, `tests/addressing`,
  `tests/client`, `tests/auth`, `tests/message`, README notes), never a
  live-broker script, executable target, or smoke transcript route. Those pure
  profile and built-in loopback consumers are inputs the new smoke consumes,
  not an equivalent live-smoke boundary.

**Detector-validity control (separate role on the same detector).** The same
base-tree `ls-tree`/`grep` search detector applied to a byte-pinned existing
operation finds it:

- `git ls-tree -r --name-only 49effef02ddc48c336f527738d2422b46af2e1a5 -- packages/amqp-leanin/tests/disposition`
  exits 0 and lists
  `packages/amqp-leanin/tests/disposition/DispositionDriver.lean`,
  `packages/amqp-leanin/tests/disposition/disposition-contract.md`, and
  `packages/amqp-leanin/tests/disposition/peer.py`.
- `git show 49effef02ddc48c336f527738d2422b46af2e1a5:packages/amqp-leanin/lakefile.lean | grep -c 'amqp-leanin-disposition-contract'`
  prints `1` and exits 0.

The detector that reports the RabbitMQ smoke boundary absent demonstrably finds
an existing contract directory and Lake target in the same base tree; absence
evidence and detector-validity control are separate roles on the same
detector.

## Scenarios

### RMQ1

**vhost open hostname, `/queues` addressing, full message fidelity, send outcome and accept.**

**Actor:** the operator running `bash packages/amqp-leanin/scripts/rabbitmq-smoke.sh` in the `rabbitmq-smoke` shell, which runs the Lean driver `amqp-leanin-rabbitmq-smoke RMQ1` and the independent observer `observer.py RMQ1 state`.

**Boundary:** public `AmqpLeanIn.Client.connect`, `sendOutcome`, `receiveDeferred`, `accept`, `close` and `AmqpLeanIn.Auth.handler` against the local RabbitMQ TLS listener; the independent observer's management HTTP API query; the script's captured observation lines and transcript.

**Given:** RabbitMQ 4.3.1 on loopback with the fixture CA and leaf certificate, scratch vhost `smoke-vh`, queue `smoke-q` in `smoke-vh` with dead-letter arguments, and decoy queue `smoke-q` in `/`.

**When:** the driver connects with `openHostname := some "vhost:smoke-vh"`, sender target and receiver source rendered by the RabbitMQ profile as `/queues/smoke-q`, sends the fixed message through `sendOutcome`, receives it deferred, checks the parsed sections, accepts, and closes; the observer queries queue state for both vhosts.

**Then:** `sendOutcome` returns `.sent`. The received message binds the parsed header to `durable=true`, `priority=5`, `ttl=60000`, raw `delivery-count=0`, raw `first-acquirer=true`; properties to `to` string `smoke-q`, `subject` string `rabbitmq smoke`, `content-type` symbol `application/smoke`, `content-encoding` symbol `identity`, `message-id` ulong `4242`, `correlation-id` binary `cafebabe`, `creation-time` `1700000000000`, `group-id` `smoke-group`, `reply-to-group-id` `smoke-reply-group`; application-properties to the exact typed values `text="value"`, `uint=7`, `ulong=9`, `flag=true`, `bytes=020406`; message annotation `x-smoke-marker` to string `synthetic-marker`; and the Data section to the 29-byte fixed payload. `accept` and `close` return ok. Observer output binds `OBSERVER RMQ1 state role=scratch vhost=smoke-vh queue=smoke-q messages=0 ready=0 unacknowledged=0` and `role=decoy vhost=/ queue=smoke-q messages=0 ready=0 unacknowledged=0` with `queues-empty=true`.

**Why:** establishes generic open-hostname vhost selection, `/queues/<queue>` addressing, section and property fidelity including symbol and binary types and non-string message/correlation ids, classified send outcome, and accept removal against a live broker, with vhost isolation.

**Reachability:** `new surface` at `49effef02ddc48c336f527738d2422b46af2e1a5` (see Base observation).

### RMQ2

**Release requeues with raw counters and redelivers the same message.**

**Actor:** the operator running the script, which runs Lean driver `RMQ2` and observer `RMQ2 state`.

**Boundary:** script invocation and captured observation lines; public `AmqpLeanIn.Client` deferred delivery settlement (`release`, `receiveDeferred`, `accept`, `close`) and the management HTTP API state.

**Given:** a clean `smoke-q` in `smoke-vh` and the RMQ1 TLS/vhost topology.

**When:** the driver sends the fixed message via `sendOutcome`, receives it deferred, calls `release`, receives the redelivery on the same link, accepts it, and closes; the observer queries queue state.

**Then:** the first delivery binds raw `delivery-count=0` and `first-acquirer=true`; the redelivery binds raw `delivery-count=0` and `first-acquirer=false`, and its parsed body and every property/application-property/header/section value equal the first delivery's parsed values. `release`, `accept`, and `close` return ok. Observer output binds scratch and decoy counters to `messages=0 ready=0 unacknowledged=0` and `queues-empty=true`.

**Why:** records RabbitMQ's release requeue behavior without conflating `delivery-count` with an attempt counter: release flips `first-acquirer` while `delivery-count` stays 0.

**Reachability:** `new surface` at `49effef02ddc48c336f527738d2422b46af2e1a5` (see Base observation).

### RMQ3

**reject(condition, description) dead-letters with x-death reason `rejected` and without the error text.**

**Actor:** the operator running the script, which runs Lean driver `RMQ3` and later independent observer `RMQ6 dlq`/`state`.

**Boundary:** script invocation and captured observation lines; public `AmqpLeanIn.Client.rejectWithError` and `receiveDeferred` on the scratch queue and DLQ; independent raw AMQP 1.0 TLS receive of the DLQ message in `observer.py`.

**Given:** clean `smoke-q` and `smoke-dlq` with direct exchange `smoke-dlx` bound to `smoke-dlq` with routing key `smoke.dlq`; `smoke-q` declares `x-dead-letter-exchange=smoke-dlx` and `x-dead-letter-routing-key=smoke.dlq`.

**When:** the driver sends the fixed message, receives it deferred, calls `rejectWithError` with condition `synthetic:rabbitmq-reject` and description `synthetic rabbitmq rejection description`, and closes; a second client connects with receiver source `/queues/smoke-dlq`, receives the DLQ delivery, checks it, releases it so it remains for the independent observer, and closes. The observer then receives the DLQ message over its own raw TLS AMQP 1.0 connection, parses it, and accepts it.

**Then:** the DLQ message's Data bytes equal the fixed 29-byte payload; its properties and application-properties equal the original fixed values and types; message annotation `x-last-death-reason` is bound to the broker's `rejected` reason, `x-last-death-queue` to string `smoke-q`, and an `x-opt-deaths` entry for queue `smoke-q` carries reason `rejected`; neither the exact condition string `synthetic:rabbitmq-reject` nor the exact description string `synthetic rabbitmq rejection description` occurs in any DLQ section, checked by both the driver and the independent observer. Driver `release`/`close` and observer acceptance/close succeed. Observer state binds `smoke-q`, `smoke-dlq`, and decoy `smoke-q` counters to `messages=0 ready=0 unacknowledged=0` with `queues-empty=true`.

**Why:** records RabbitMQ's dead-letter policy and x-death observation: the death reason is the generic `rejected`, and the caller's condition and description are not stored in the DLQ message.

**Reachability:** `new surface` at `49effef02ddc48c336f527738d2422b46af2e1a5` (see Base observation).

### RMQ4

**Redelivery after connection close with an unsettled delivery increments delivery-count.**

**Actor:** the operator running the script, which runs Lean driver `RMQ4` and observer `RMQ4 state`.

**Boundary:** script invocation and captured observation lines; public `AmqpLeanIn.Client` close with an unsettled deferred delivery and a new connection; management HTTP API state.

**Given:** clean `smoke-q` and the RMQ1 TLS/vhost topology.

**When:** the first client sends the fixed message via `sendOutcome`, receives it deferred, and closes without settling; the second client connects to the same vhost and `/queues/smoke-q`, receives the redelivery, accepts it, and closes; the observer queries queue state.

**Then:** the redelivery binds raw `delivery-count=1` and `first-acquirer=false`; its parsed body and properties equal the fixed original message values; `accept` and `close` succeed; observer output binds scratch and decoy counters to `messages=0 ready=0 unacknowledged=0` with `queues-empty=true`.

**Why:** records immediate requeue and delivery-count increment on link/connection teardown through the public client boundary, complementing RMQ2's release path. No explicit link-only detach API exists in the client, so RMQ4 uses connection close.

**Reachability:** `new surface` at `49effef02ddc48c336f527738d2422b46af2e1a5` (see Base observation).

### RMQ5

**Send outcome, receiver drain, drain ledger and sends after drain.**

**Actor:** the operator running the script, which runs Lean driver `RMQ5` and observer `RMQ5 state`.

**Boundary:** script invocation and captured observation lines; public `AmqpLeanIn.Client.sendOutcome`, `drainReceiver`, `receiveDeferred`, `accept`, `drain`, `close`; management HTTP API state.

**Given:** clean `smoke-q` and the RMQ1 TLS/vhost topology.

**When:** the driver sends the fixed message via `sendOutcome`, calls `drainReceiver`, receives the delivery deferred, checks fidelity, accepts it, calls `drain`, attempts another `sendOutcome`, and closes; the observer queries queue state.

**Then:** `sendOutcome` returns `.sent`; the received message's body and properties equal the fixed values; `drainReceiver` returns ok; `drain` returns an accounting value whose `outstanding` list is empty and whose `receivedUnsettled` list is empty (the accepted delivery appears in `settled`); `sendOutcome` after `drain` returns the typed `Error.closed`; observer output binds scratch and decoy counters to `messages=0 ready=0 unacknowledged=0` with `queues-empty=true`.

**Why:** exercises the receiver drain flow, the stop-sends drain ledger, and the classified send outcome against a live broker.

**Reachability:** `new surface` at `49effef02ddc48c336f527738d2422b46af2e1a5` (see Base observation).

### RMQ6

**Independent queue/DLQ/body/properties observation and transcript sanitisation.**

**Actor:** the operator running the script, which invokes `observer.py` modes `dlq` and `state` and the sanitisation scanner with its same-detector positive control, independently of the Lean driver.

**Boundary:** script invocation and sanitised transcript; the observer's independent raw TLS AMQP 1.0 receive of the DLQ message, management HTTP API queue state, and the transcript scan detector.

**Given:** the RMQ3 DLQ message released by the driver and the broker state after RMQ1–RMQ5, plus the generated positive-control file holding the runtime password and its Basic authorization header, and the staging transcript.

**When:** the observer connects raw over TLS to `vhost:smoke-vh`, receives from `/queues/smoke-dlq`, parses all sections independently of the Lean codec, checks the fixed body/properties/application-properties/x-death and absence of the exact reject condition and description strings, accepts, and closes; queries management state for `smoke-vh/smoke-q`, `smoke-vh/smoke-dlq`, and `/smoke-q`; the scanner checks its generated password and Basic authorization header against the positive-control file, then against the staging transcript; a final scan repeats on the installed transcript.

**Then:** observer output binds DLQ body bytes to the fixed 29-byte payload, properties to the exact fixed `content-type=symbol:application/smoke` and `content-encoding=symbol:identity` symbols and standard fields, application-properties to the exact fixed typed values, x-death annotations to `x-last-death-reason=rejected` and `x-opt-deaths-reason=rejected`, `reject-condition-present=false reject-description-present=false`, and `accepted=true`; state output binds every listed queue's `messages`, `messages_ready`, and `messages_unacknowledged` to `0` with `queues-empty=true`. The sanitisation detector's positive control matches all three tokens (password, Basic authorization header, `Authorization: Basic`), and the transcript has zero matches for each, yielding `RMQ6: sanitisation positive-control=matched credential-matches=0 authorization-matches=0`. The committed transcript contains only local synthetic loopback names and observations and no credentials, authorization headers, or external target identifiers.

**Why:** an independent observation confirms queue and DLQ state, DLQ body and properties, and transcript sanitisation, with an affirmative same-detector control for the credential scan.

**Reachability:** `new surface` at `49effef02ddc48c336f527738d2422b46af2e1a5` (see Base observation).

### RMQ7

**Independent raw probe observes receiver settle mode `second` refused.**

**Actor:** the operator running the script, which invokes `observer.py` mode `settle-second`.

**Boundary:** script invocation and captured observation line; independent raw AMQP 1.0 TLS connection from the Python observer.

**Given:** the local RabbitMQ 4.3.1 TLS listener, `vhost:smoke-vh`, and queue `smoke-q`.

**When:** the observer performs SASL PLAIN, opens `vhost:smoke-vh`, begins, and sends a receiver Attach for `/queues/smoke-q` with `rcv-settle-mode=1` (`second`) and handle 0; it reads frames until a Detach arrives.

**Then:** the broker returns a Detach whose error composite's condition equals `amqp:not-implemented` and whose description string contains `second`; the observer prints `OBSERVER RMQ7 settle-second refusal=true condition=amqp:not-implemented description="rcv-settle-mode second not supported"` with the actual parsed condition and description, and exits 0 only when that refusal is observed. No public Lean client API is extended for settle-mode selection.

**Why:** records RabbitMQ's refusal of receiver settle mode second through an independent wire probe while keeping the production client boundary unchanged.

**Reachability:** `new surface` at `49effef02ddc48c336f527738d2422b46af2e1a5` (see Base observation).

## Limits and provenance

- The `nixpkgs-rabbitmq` input in `flake.nix`/`flake.lock` was added at
  amendment revision 9 (rev
  `151fa4e8ddfdd8dd25d945ad94ed54a13de9f6e4`, hash
  `sha256-Miqqk/ammqnTUxaoCyvtwoPeLbI1ksFyLxi/CazZpWY=`) for RabbitMQ 4.3.1
  provenance. A fresh machine must fetch that added input before the
  `rabbitmq-smoke` shell resolves. It supplies only the new
  `rabbitmq-server` package and the `rabbitmq-smoke` development shell;
  the existing `nixpkgs` input, all other lock entries, and the Lean closures
  are unchanged.
- The smoke script loudly asserts the broker's actual `rabbitmq-server`
  version equals `4.3.1`; no version-selection logic exists in the code.
- RabbitMQ's dead-letter `x-death`/`x-last-death-reason` reason is the
  broker's generic `rejected` and does not carry the caller's error condition
  or description; RMQ3 and RMQ6 observe that absence.
- RabbitMQ refuses receiver settle mode `second` with `amqp:not-implemented`;
  RMQ7 observes this refusal over a raw wire probe, and no receiver
  settle-mode option is added to the Lean client.
- Management HTTP API queue counters may lag briefly after settlement; the
  script purges and queries through the same management API and the observer
  checks the queue state at each scenario's boundary.
- No explicit link-only detach API exists in the client, so RMQ4 exercises
  connection close with an unsettled delivery and reconnects for redelivery.
- The live run is manual and off-gate. It is never invoked by the aggregate
  gate or by any broker-free contract suite; the recorded transcript is the
  artefact of one manual run.
