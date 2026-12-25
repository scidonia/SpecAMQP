# Supervisor behavior contracts

The compiled driver `SupervisorDriver.lean` (Lake target
`amqp-leanin-supervisor-contract`, root module `SupervisorDriver`) drives the
public `AmqpLeanIn.Supervisor` boundary against the independent loopback peer
`peer.py`. Every scenario runs one process with the scenario identifier as its
single argument. Exit status `0` means the scenario's own assertions hold
(driver prints `<ID>: pass`), `1` means the scenario's own assertion failed
(driver prints `ASSERT: <relation>`), and `2` means a setup failure before the
assertion (driver prints `SETUP: <reason>`).

The peer binds `127.0.0.1` port `0`, prints `READY <port>`, serves one listener
for the whole run, parses real protocol headers, AMQP frames, and SASL frames
using the client and auth peer codecs loaded read-only by path, and reads the
fixed PEM fixtures `../channel/fixtures/*.pem` read-only. It contains no
assertion and no outcome timer. It reports parsed and sent events with the
following stable line shapes:

- `READY <port>`
- `ATTEMPT <n> TLS`, `ATTEMPT <n> DROP`, `ATTEMPT <n> NO-AMQP`
- `PROTOCOL ok`, `OPEN ok`, `BEGIN ok`
- `ATTACH <name> <handle> <role>` (client Attach in arrival order; `false` =
  sender, `true` = receiver)
- `CREDIT_SENT <window> <credit>`, `CONNECT <n>`
- `INBOUND <delivery-id> <tag-hex> <payload-hex>`
- `OUTBOUND <delivery-id> <tag-hex> <message-format> <data-hex> <other-sections>`
- `DISPOSITION <role> <first> <last> <settled> <state>` (client Disposition)
- `DISPOSITION_SENT <role> <first> <last> <settled> <state>` (peer Disposition)
- `SASL_INIT <mechanism> len=<n>` (never credential bytes), `AUTH_ACCEPTED`,
  `AUTH_REFUSED`
- `RESET_DONE`, `CLEAN_CLOSE_SENT`, `FAULT_SENT`
- `STATS attempts=<n> conns=<n> dispositions=<n>`
- `TRANSFER_COUNT <data-hex> <n>`
- `WAIT observed=<event|timeout> attempts=<n> conns=<n>`

The peer reads `RESET`, `FAULT`, `PROBE`, `COUNT <data-hex>`, and
`WAIT <attempts> <conns> <ms>` from standard input.

Every scenario acts at the external `AmqpLeanIn.Supervisor` boundary through
one opaque `Supervisor` handle and reads only public accessors and fields. The
caller supplies an injected `LeanIn.Runtime.HarnessClock` through
`Options.clock`, advances it only with `HarnessClock.advance`, and schedules
explicit pre-deadline markers with `HarnessClock.schedule`. No assertion reads
elapsed host time; host-time polling and socket watchdogs bound setup and
liveness only. `Options` uses
`caFile := some "../channel/fixtures/trusted-ca.pem"`, `writeBatchBytes := 16384`,
`receiveMode := .autoSettle` unless a scenario states `.deferred`, and
`sasl := none` unless a scenario states `some AmqpLeanIn.Auth.handler`. Other
scenarios run with `AMQP_LEANIN_POLICY_NAME` and `AMQP_LEANIN_POLICY_KEY`
unset.

The focused build command, from the repository root, is:

```sh
flock /tmp/maren-heavy-build.lock nix --extra-experimental-features "nix-command flakes" \
  develop --offline --no-update-lock-file .#leanin --command bash -euc '
  cd packages/amqp-leanin
  LAKE_NO_CACHE=1 lake build
  LAKE_NO_CACHE=1 lake build amqp-leanin-supervisor-contract
'
```

Run each scenario from `packages/amqp-leanin/tests/supervisor` with:

```sh
env -u LD_LIBRARY_PATH -u AMQP_LEANIN_POLICY_NAME -u AMQP_LEANIN_POLICY_KEY \
  ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-supervisor-contract <ID>
```

`SC12` sets both synthetic policy variables
(`AMQP_LEANIN_POLICY_NAME=S2-SYNTHETIC AMQP_LEANIN_POLICY_KEY=S2-SYNTHETIC`),
and `SC13` sets only `AMQP_LEANIN_POLICY_NAME=S2-SYNTHETIC` with the key
variable unset. These are process-local synthetic values, not a real identity.

## Base observation at f71e235238b2565229eb8468049c71c76c9eced2

The intended external boundary `AmqpLeanIn.Supervisor` is absent at base
`f71e235238b2565229eb8468049c71c76c9eced2` under any name, so every scenario is
a new surface with no pre-change assertion observation:

- **Absence:** base `packages/amqp-leanin/AmqpLeanIn/` contains only
  `Auth.lean`, `Channel.lean`, `Client.lean`, `Driver.lean`, and `Error.lean`;
  `import AmqpLeanIn.Supervisor` fails to resolve on the extracted base tree;
  no source file, lakefile target, or test file names the supervisor module,
  its handle, backoff, link-detached marking, foreign-delivery refusal, or
  cross-epoch ledger; the base `tests/supervisor/` directory holds no compiled
  driver and no build target.
- **Equivalent exposure:** no existing module, namespace, target, or executable
  exposes a supervisor handle, connect-episode ownership, reconnect/backoff
  loop, link-detached marking, or cumulative cross-epoch ledger. The previous
  prose page named the module while the module, driver, and target did not
  exist, so it was dangling prose rather than an exposure. Underlying client
  behavior does exist at base (`AmqpLeanIn.Client` surfaces a peer Close as
  `.closed`, authentication refusal as `.authentication "PLAIN" ...`, and a
  configuration refusal as `.config`), but it supplies no supervisor handle,
  no episode recovery classification, no retained-failure close, and no
  boundary the scenario drives.
- **Detector-validity control:** on the same extracted base tree and toolchain,
  the byte-pinned existing `amqp-leanin-client-contract AC1` runs green with
  peer-parsed exchange lines, and the auth-aware controls
  `amqp-leanin-auth-contract AUTH4` (both synthetic policy variables) and
  `amqp-leanin-auth-contract AUTH5` (`A2_AUTH_ROW=R7`, name variable set, key
  variable unset) run green. The control shows that the compile, run, harness
  clock, loopback TLS peer, and SASL/env detector find and execute an existing
  base public boundary on the same tree where the supervisor absence search
  finds nothing.

## SC1

**Requirement:** A dropped connection recovers on the same supervisor handle
at exactly 100 ms on the injected harness clock.

- **Actor:** compiled caller holding one opaque `Supervisor` value.
- **Boundary:** `Supervisor.connect`, `Supervisor.receive` (pending across the
  drop), `Supervisor.send`, `Supervisor.accounting`, the injected
  `HarnessClock`, and peer mode `sc1`.
- **Given:** a healthy initial auto-settle session (`CONNECT 1`) at virtual
  instant `0`, with one pending `receive` submitted before the drop.
- **When:** the peer executes `RESET` on the initial session; the caller waits
  for one armed supervisor retry timer, advances a 99 ms marker, then advances
  to the retry deadline.
- **Then:** at `HarnessClock.now == 99_000_000` the peer still reports
  `attempts=1 conns=1`; at `HarnessClock.now == 100_000_000` the peer parses
  `ATTEMPT 2 TLS` and `CONNECT 2`, the same pending `receive` resolves with the
  replacement message on the same handle, and a subsequent `send` returns the
  delivery-number the peer parses for its Transfer.
- **Relational bindings:** clock instants compare numerically to
  `99_000_000` and `100_000_000` ns; the received message Data bytes equal the
  replacement payload; the received delivery id, tag, and epoch bind to the
  peer's parsed `INBOUND` fields and epoch `2`; the send return binds to the
  peer's parsed `OUTBOUND` delivery id, tag `be32(id)`, format `0`, payload,
  and zero non-Data sections.
- **Peer mode:** `sc1`; first session waits for `RESET`, attempt 2 sends
  `S2C1:replacement` (delivery id `0`, tag `00000000`), transfers are reported.
- **Base observation:** new surface; see the base observation above.

## SC2

**Requirement:** Consecutive transient failures follow the bounded exponential
backoff schedule `100, 200, 400, 800, 1000, 1000` ms and the failure count
resets after a successful attach.

- **Actor:** compiled caller holding one opaque `Supervisor` value.
- **Boundary:** `Supervisor.connect`, `Supervisor.receive` (pending across
  repeated failures), `Supervisor.accounting`, the injected `HarnessClock`, and
  peer mode `sc2`.
- **Given:** a healthy initial session (`CONNECT 1`); the peer drops
  replacement attempts 2 through 6 after reading the 8-octet protocol header
  and completes attempt 7; a second loss on epoch 2 leads to attempt 8.
- **When:** the peer resets the initial session; the caller advances the clock
  deadline-by-deadline with a marker 1 ms before each deadline, observing each
  failed attempt and the next armed timer; after recovery and a second reset
  the caller advances one further 100 ms deadline.
- **Then:** replacement attempts occur only at the exact virtual instants
  `100`, `300`, `700`, `1500`, `2500`, `3500` ms (successive waits of
  `100, 200, 400, 800, 1000, 1000` ms after each failure, none earlier); the
  pending `receive` resolves on attempt 7 with epoch `2` payload
  `S2C2:recovered`; after a second loss the next attempt occurs at `3600` ms
  with epoch `3` payload `S2C2:recovered-again`.
- **Relational bindings:** each attempt's observed virtual instant equals the
  stated nanosecond value; at each pre-deadline marker `PROBE` reports the
  previous attempt count and `conns=1`; attempt counters bind to peer reports;
  recovered payloads and delivery fields bind to peer `INBOUND` lines and
  epochs.
- **Peer mode:** `sc2`; attempts 2..6 report `ATTEMPT <k> DROP` after the
  header and reset; attempt 7 completes and sends `S2C2:recovered`; `RESET` on
  attempt 7 leads to attempt 8 sending `S2C2:recovered-again`.
- **Base observation:** new surface; see the base observation above.

## SC3

**Requirement:** An idle transport drop with no caller operation pending is
detected by the supervisor root pump and recovered on the same handle.

- **Actor:** compiled caller holding one opaque `Supervisor` value.
- **Boundary:** `Supervisor.connect`, `Supervisor.receive`, `Supervisor.send`,
  the injected `HarnessClock`, and peer mode `sc3`; no caller operation is
  pending when the drop occurs.
- **Given:** a healthy initial auto-settle session (`CONNECT 1`) with positive
  sender credit; the caller performs no `receive`, `send`, or `accounting`
  before the drop.
- **When:** the peer resets the idle session; the caller waits for the
  supervisor's retry timer to be armed without issuing a caller operation,
  advances a 99 ms marker and then the 100 ms deadline; after the replacement
  session is parsed the caller calls `receive` and `send` on the same handle.
- **Then:** the root detects the idle drop by itself (a retry timer is armed
  with no caller operation), no replacement attempt exists at 99 ms, the
  replacement is parsed at exactly 100 ms, and both `receive` and `send`
  succeed on epoch 2.
- **Relational bindings:** timer-armed observation before any caller operation;
  exact clock instants; received payload and delivery fields bind to peer
  `INBOUND`; send id and tag bind to peer `OUTBOUND`.
- **Peer mode:** `sc3`; first session waits for `RESET`, attempt 2 sends
  `S2C3:replacement`.
- **Base observation:** new surface; see the base observation above.

## SC4

**Requirement:** Both logical links re-attach in retained order (sender `"send"`
then receiver `"receive"`) on every replacement connection.

- **Actor:** compiled caller holding one opaque `Supervisor` value.
- **Boundary:** `Supervisor.connect`, `Supervisor.receive`, `Supervisor.send`,
  the injected `HarnessClock`, and peer mode `sc4`, which reports every client
  `ATTACH` in arrival order.
- **Given:** a healthy initial auto-settle session with one pending `receive`
  before the drop.
- **When:** the peer resets the initial session; the caller advances a 99 ms
  marker and then the 100 ms deadline; replacement Attach records are parsed;
  the pending `receive` resolves and the caller sends a request.
- **Then:** both sessions carry exactly two client Attach records in retained
  order: sender link name `"send"` with role `false`, then receiver link name
  `"receive"` with role `true`, with distinct handles within each session; no
  replacement Attach exists at 99 ms; the replacement session exists at 100 ms;
  pending `receive` and subsequent `send` succeed.
- **Relational bindings:** ordered parsed `(name, handle, role)` triples
  compared as structured tuples; the replacement `(name, role)` sequence equals
  the initial `[("send", false), ("receive", true)]`; handles are compared
  distinct within a session; receive and send results bind to peer lines.
- **Peer mode:** `sc4`; every session reports its two Attach lines before
  `CONNECT <n>`; attempt 2 sends `S2C4:replacement`.
- **Base observation:** new surface; see the base observation above.

## SC5

**Requirement:** A peer-settled delivery survives reconnect in the cumulative
ledger and is not replayed.

- **Actor:** compiled caller holding one opaque `Supervisor` value.
- **Boundary:** `Supervisor.connect`, `Supervisor.send`, `Supervisor.receive`
  (auto-settle), `Supervisor.accounting`, the injected `HarnessClock`, and peer
  mode `sc5` with `OUTBOUND`, `DISPOSITION_SENT`, `DISPOSITION`, and
  `TRANSFER_COUNT` reporting.
- **Given:** a healthy initial auto-settle session; unique payload
  `S2C5:request`; the peer parses its Transfer, sends a settled accepted
  receiver-role Disposition for that delivery, then an inbound barrier
  `S2C5:barrier`.
- **When:** the caller sends `S2C5:request`, receives the barrier, reads
  `accounting`; the peer resets; the caller advances through the retry
  deadline; the replacement session is parsed; the caller reads `accounting`,
  receives the replacement message, sends a marker, and queries the peer's
  transfer count for `S2C5:request`.
- **Then:** the pre-drop accounting holds the peer-settled entry in `settled`
  with epoch `1`, the returned delivery-number, the peer-parsed tag, and the
  accepted outcome, and not in `outstanding`; after reconnect the same entry is
  still present field-for-field and not outstanding; the replacement message
  arrives; the peer's `TRANSFER_COUNT` for `S2C5:request` is exactly `1`,
  demonstrating no replay.
- **Relational bindings:** settled entry fields bind to the returned delivery
  id and peer-parsed tag; the outcome binds to the accepted descriptor value
  derived from the descriptor table; pre-drop and post-drop entries compare
  structurally; count `1` is bound to the exact payload hex with the initial
  parsed Transfer as the affirmative control.
- **Peer mode:** `sc5`; attempt 1 settles the first Transfer and sends
  `S2C5:barrier`; attempt 2 sends `S2C5:replacement`; transfers are counted per
  payload across every session and `COUNT` answers `TRANSFER_COUNT`.
- **Base observation:** new surface; see the base observation above.

## SC6

**Requirement:** On loss, deferred inbound deliveries are marked link-detached
and an old delivery tag is never settled on a new link, even when the numeric
tag is reused.

- **Actor:** compiled caller holding one opaque `Supervisor` value configured
  with `Options.receiveMode := .deferred`.
- **Boundary:** `Supervisor.connect`, `Supervisor.receiveDeferred`,
  `Supervisor.linkDetached`, `Supervisor.accept`, `Supervisor.release`,
  `Supervisor.reject`, `Supervisor.accounting`, `Supervisor.send`, the public
  `Delivery` accessors, the injected `HarnessClock`, and peer mode `sc6`.
- **Given:** a deferred-mode supervisor on epoch 1; the peer sends unsettled
  inbound delivery id `0`, tag `00000000`, payload `S2C6:old`; the caller
  obtains `d_old`; the peer resets; replacement epoch 2 sends a fresh inbound
  delivery reusing id `0`, tag `00000000`, payload `S2C6:new`.
- **When:** the caller observes `d_old`, advances through the 100 ms recovery,
  obtains `d_new`, calls `linkDetached` and `accounting`, calls
  `accept`/`release`/`reject` on `d_old`, sends a marker on epoch 2, then
  accepts `d_new` and reads accounting again.
- **Then:** `d_old` retains epoch `1`, id `0`, tag `00000000`;
  `linkDetached` is true for `d_old` and false for `d_new`;
  `Accounting.linkDetached` holds the epoch-1 entry with its exact tag; all
  three settlement operations on `d_old` return `.linkDetached 1` and put no
  Disposition on the wire; accepting `d_new` succeeds and produces exactly one
  peer-parsed Disposition bound to the new delivery.
- **Relational bindings:** delivery identity is `(epoch, deliveryId,
  deliveryTag)` across accessors and ledger entries; old and new deliveries
  share numeric id and tag but differ in epoch; refusal results bind to origin
  epoch `1`; wire disposition fields bind to the new delivery; absence of an
  old disposition is bound to peer frame order at the marker Transfer, with
  the single new disposition as affirmative control.
- **Peer mode:** `sc6`; attempt 1 sends `S2C6:old`, attempt 2 sends
  `S2C6:new`; every parsed `DISPOSITION` and `OUTBOUND` is reported in arrival
  order and `STATS` includes `dispositions=<n>`.
- **Base observation:** new surface; see the base observation above.

## SC7

**Requirement:** On loss, unsettled outbound deliveries are marked
link-detached with their origin fields and are not resent automatically.

- **Actor:** compiled caller holding one opaque `Supervisor` value configured
  with default `.autoSettle`.
- **Boundary:** `Supervisor.connect`, `Supervisor.send`, `Supervisor.receive`,
  `Supervisor.accounting`, the injected `HarnessClock`, and peer mode `sc7`.
- **Given:** a healthy initial session; the caller sends payload
  `S2C7:unsettled`; the peer parses its Transfer and sends no Disposition; the
  peer resets; the replacement session sends inbound `S2C7:replacement`.
- **When:** the caller reads pre-drop accounting, advances through the 100 ms
  recovery, receives the replacement message, reads accounting again, sends a
  marker on epoch 2, and asks the peer for the transfer count of
  `S2C7:unsettled`.
- **Then:** pre-drop `outstanding` holds the epoch-1 entry with exact id, tag,
  and `outcome=none`; after loss it is gone from `outstanding`, appears in
  `linkDetached` with the same origin epoch, id, tag, and `outcome=none`,
  `settled` stays empty, and the peer's `TRANSFER_COUNT` for `S2C7:unsettled`
  is exactly `1`.
- **Relational bindings:** outstanding and link-detached entries share origin
  epoch, id, tag, and outcome structurally; transfer count binds to exact
  payload hex with the initial parsed Transfer as affirmative control; send id
  and tag bind to peer `OUTBOUND`.
- **Peer mode:** `sc7`; attempt 1 reports Transfers without dispositions;
  attempt 2 sends `S2C7:replacement`; `COUNT` answers `TRANSFER_COUNT`.
- **Base observation:** new surface; see the base observation above.

## SC8

**Requirement:** The cumulative settled ledger survives connection epochs,
retains exact origin epoch/id/tag/outcome sorted by `(epoch, deliveryId)`, and
is returned by close without duplication.

- **Actor:** compiled caller holding one opaque `Supervisor` value configured
  with default `.autoSettle`.
- **Boundary:** `Supervisor.connect`, `Supervisor.send`, `Supervisor.receive`,
  `Supervisor.accounting`, `Supervisor.close`, the injected `HarnessClock`, and
  peer mode `sc8`.
- **Given:** epoch 1 settles two outgoing deliveries (`S2C8:one` id `0` tag
  `00000000`, `S2C8:two` id `1` tag `00000001`) with accepted receiver
  dispositions followed by barrier `S2C8:barrier1`; epoch 2 settles one
  outgoing delivery `S2C8:three` (id `0`, tag `00000000`) with an accepted
  disposition followed by barrier `S2C8:barrier2`.
- **When:** the caller sends the epoch-1 pair, receives barrier1, reads
  accounting twice; starts a pending receive across the reset; advances to
  100 ms; sends `S2C8:three` and receives barrier2 on epoch 2; reads
  accounting twice; calls `close`; then calls `accounting` after close.
- **Then:** `Accounting.settled` holds all three entries sorted by
  `(epoch, deliveryId)` — `(1,0)`, `(1,1)`, `(2,0)` — each with its exact
  epoch, returned delivery-number, peer-parsed tag, and accepted outcome;
  repeated reads and close do not duplicate or lose entries; `outstanding` and
  `receivedUnsettled` describe only the current epoch and are empty after
  settlement; `close` returns the cumulative accounting and post-close
  `accounting` returns `.closed`.
- **Relational bindings:** each settled entry binds epoch and delivery id to
  the send epoch and returned id, tag to the peer's parsed `OUTBOUND` tag, and
  outcome to the accepted descriptor value; list equality is structural and
  ordered; epoch-1 entries are compared field-by-field across reconnect and
  close.
- **Peer mode:** `sc8`; attempt 1 settles two Transfers then sends
  `S2C8:barrier1`; attempt 2 settles one Transfer then sends `S2C8:barrier2`.
- **Base observation:** new surface; see the base observation above.

## SC9

**Requirement:** Close during a pending retry cancels the retry timer, resolves
pending operations with `.closed`, returns the cumulative accounting without
advancing time, and makes later operations return `.closed`.

- **Actor:** compiled caller holding one opaque `Supervisor` value.
- **Boundary:** `Supervisor.connect`, `Supervisor.receive` (pending),
  `Supervisor.close`, `Supervisor.accounting`, `Supervisor.send` on a closed
  handle, the injected `HarnessClock`, and peer mode `sc9`.
- **Given:** a healthy initial auto-settle session; a pending `receive` is
  submitted; the peer resets; the caller waits until exactly one retry timer is
  pending on the harness clock at virtual instant `0`.
- **When:** the caller calls `close` without advancing the clock; schedules a
  marker at `now + 150 ms` and advances; calls `close` again; attempts public
  operations on the closed handle.
- **Then:** `close` resolves before any virtual-time movement with the instant
  unchanged, `HarnessClock.pending` drops from `1` to `0`, the pending `receive`
  resolves `.error .closed`, the returned accounting is the cumulative snapshot
  (`epoch=1`, all lists empty), advancing past the cancelled deadline causes no
  peer attempt, a second `close` returns the same accounting, and later
  `accounting`, `send`, and `receive` return `.closed`.
- **Relational bindings:** clock instant before and after close is unchanged;
  pending count delta is exactly one; close accounting is field-equal across
  idempotent calls; absence of a later attempt binds to peer counters after
  the marker, with `CONNECT 1` as affirmative control.
- **Peer mode:** `sc9`; first session waits for `RESET`; later attempts, if
  any, complete and are counted; `PROBE` answers `STATS`.
- **Base observation:** new surface; see the base observation above.

## SC10

**Requirement:** A pump protocol failure is retained and terminal, close
settles with the same typed failure, and no reconnect is attempted.

- **Actor:** compiled caller holding one opaque `Supervisor` value.
- **Boundary:** `Supervisor.connect`, `Supervisor.receive` (pending),
  `Supervisor.accounting` after close, `Supervisor.close`, the injected
  `HarnessClock`, and peer mode `sc10` with `FAULT`.
- **Given:** a healthy initial auto-settle session; one pending `receive`; the
  peer is commanded to write the malformed 4-octet frame header
  `00 00 00 04`, which the client reader classifies as
  `.protocol framingError "malformed" ...`.
- **When:** the peer sends the malformed frame; the caller awaits the pending
  `receive`, advances past the first retry deadline, calls `close` twice, and
  afterwards calls `accounting`.
- **Then:** the pending `receive` returns `.client (.protocol <framingError>
  "malformed" _)`; the failure is retained and terminal with no reconnect on
  clock advance (`HarnessClock.pending == 0`, peer `attempts=1 conns=1`);
  `close` settles with the same retained `.client (.protocol ...)` outcome; a
  second `close` returns the same outcome; post-close `accounting` returns
  `.closed`.
- **Relational bindings:** protocol condition, reason class, and message are
  bound across the pending operation and both close results by structural
  equality; the malformed frame bytes are fixed setup; absence of retry binds
  to clock pending zero and peer counters after the advance, with `CONNECT 1`
  as affirmative control.
- **Peer mode:** `sc10`; attempt 1 waits for `FAULT`, writes the 4 malformed
  octets and reports `FAULT_SENT`; later attempts, if any, complete and are
  counted.
- **Base observation:** new surface; see the base observation above.

## SC11

**Requirement:** A clean peer episode end (`.done`, surfaced as client
`.closed`) reconnects at 100 ms instead of being terminal.

- **Actor:** compiled caller holding one opaque `Supervisor` value.
- **Boundary:** `Supervisor.connect`, `Supervisor.receive` (pending),
  `Supervisor.send`, the injected `HarnessClock`, and peer mode `sc11`.
- **Given:** a healthy initial auto-settle session; one pending `receive`; the
  peer sends a clean AMQP Close frame (no TLS `close_notify`) and reports
  `CLEAN_CLOSE_SENT`; the replacement session sends `S2C11:replacement`.
- **When:** the peer closes cleanly; the caller waits for the retry timer,
  advances a 99 ms marker and then the 100 ms deadline; pending receive
  resolves; the caller sends a marker.
- **Then:** clean episode end is treated as recovery rather than terminal; no
  replacement attempt exists at 99 ms; the replacement parses at 100 ms; the
  pending `receive` returns the replacement message on epoch 2 rather than
  `.closed`; the subsequent send succeeds with peer-bound id and tag.
- **Relational bindings:** clock instants, peer counters, received payload and
  delivery fields, and send id/tag bind to peer lines; clean close is observed
  by `CLEAN_CLOSE_SENT` while the outcome is recovery.
- **Peer mode:** `sc11`; attempt 1 sends AMQP Close and reports
  `CLEAN_CLOSE_SENT`, keeping the TLS stream open and reading; attempt 2 sends
  `S2C11:replacement`.
- **Base observation:** new surface; see the base observation above. Base
  `AmqpLeanIn.Client` surfaces a peer Close as `.closed` and remains terminal;
  that is not a supervisor handle and cannot satisfy this scenario's reconnect
  and pending-receive outcome.

## SC12

**Requirement:** Authentication refusal on a replacement is terminal with a
typed failure and never retries; no credential bytes are reported.

- **Actor:** compiled caller holding one opaque `Supervisor` value, with both
  synthetic policy variables present and `Options.sasl := some
  AmqpLeanIn.Auth.handler`.
- **Boundary:** `Supervisor.connect`, `Supervisor.receive` (pending),
  `Supervisor.close`, the injected `HarnessClock`, the A2 handler value
  supplied into `Options.sasl`, and peer mode `sc12`.
- **Given:** attempt 1 accepts the PLAIN exchange and completes the AMQP
  handshake (`CONNECT 1`); the peer resets; attempt 2 parses the SASL PLAIN
  initial response and sends a non-ok `sasl-outcome` with `sasl-code` `1`
  (outcome name `auth`).
- **When:** the caller resets after the initial session, advances the 100 ms
  retry deadline, the replacement connect is refused, the caller advances a
  further 1000 ms marker, then closes.
- **Then:** the pending operation returns exactly `.client (.authentication
  "PLAIN" "auth")`; no third attempt occurs after further advance
  (`HarnessClock.now == 1_100_000_000`, `HarnessClock.pending == 0`, peer
  `attempts=2 conns=1`); `close` returns the same retained authentication
  failure and a second close repeats it; no credential bytes appear in peer
  reports or failure labels.
- **Relational bindings:** error constructor and both strings bound exactly;
  attempt and connection counters bind to peer reports; absence of a third
  attempt is bound to attempt-2 parsed SASL frames as affirmative control;
  failure equality is structural across close.
- **Peer mode:** `sc12`; attempt 1 accepts SASL PLAIN then does the AMQP
  handshake; attempt 2 reads `sasl-init`, reports `SASL_INIT PLAIN len=<n>`,
  sends a non-ok outcome with code `1`, and reports `AUTH_REFUSED`; later
  attempts, if any, refuse likewise. Only mechanism and response length are
  reported, never credential bytes.
- **Focused command:**

  ```sh
  env -u LD_LIBRARY_PATH AMQP_LEANIN_POLICY_NAME=S2-SYNTHETIC \
    AMQP_LEANIN_POLICY_KEY=S2-SYNTHETIC \
    ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-supervisor-contract SC12
  ```

- **Base observation:** new surface; see the base observation above, including
  the auth-aware base control (`AUTH4` green on the extracted base tree). Base
  `AmqpLeanIn.Auth`/`Client` already surfaces `.authentication "PLAIN" "auth"`,
  but the supervisor replacement-recovery boundary, its pending receive, and
  its retained-failure close are absent and the scenario drives that supervisor
  boundary.

## SC13

**Requirement:** An initial configuration refusal returns typed
`.client .config` and starts no supervisor and no retry.

- **Actor:** compiled caller invoking `Supervisor.connect` with exactly one
  synthetic policy variable present (`AMQP_LEANIN_POLICY_NAME=S2-SYNTHETIC`,
  `AMQP_LEANIN_POLICY_KEY` unset) and `Options.sasl := some
  AmqpLeanIn.Auth.handler`.
- **Boundary:** `Supervisor.connect` (first episode), the injected
  `HarnessClock`, and peer mode `sc13`.
- **Given:** the peer listener is ready on loopback with the fixed TLS
  fixtures; the process environment has exactly one of the two policy
  variables; the options supply the A2 handler.
- **When:** the caller invokes `Supervisor.connect e addr "localhost" opts`;
  receives the typed refusal; advances a marker past 100 ms; queries the peer
  counters.
- **Then:** `connect` returns `.error (.client .config)` and no supervisor
  value; the peer observed one TLS connection with zero AMQP/SASL application
  bytes (`ATTEMPT 1 TLS`, `ATTEMPT 1 NO-AMQP`, `attempts=1 conns=0`, no
  `PROTOCOL ok`/`OPEN ok`/`BEGIN ok`/`CONNECT 1`/`SASL_INIT`); the harness
  clock has no pending timer (`pending == 0`) immediately after the refusal;
  after advancing to `100_000_000` ns the peer still reports exactly one TLS
  attempt and zero parsed AMQP sessions.
- **Relational bindings:** error constructor `.client .config` exact; peer
  attempt and connection counters plus byte-reader absence bind to the TLS
  attempt affirmative control; clock pending zero and absence of a second
  attempt after advance.
- **Peer mode:** `sc13`; every attempt accepts TLS, reads up to 8 octets
  expecting none, reports `ATTEMPT <n> TLS` then `ATTEMPT <n> NO-AMQP` for
  zero bytes, and closes quietly; the listener stays open and counts later
  attempts.
- **Focused command:**

  ```sh
  env -u LD_LIBRARY_PATH -u AMQP_LEANIN_POLICY_KEY \
    AMQP_LEANIN_POLICY_NAME=S2-SYNTHETIC \
    ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-supervisor-contract SC13
  ```

- **Base observation:** new surface; see the base observation above, including
  the auth-aware base control (`AUTH5` row `R7` green on the extracted base
  tree). Base `AmqpLeanIn.Client.connect` with the A2 handler already returns
  `.config` before any application octet, but no `Supervisor.connect`, no
  supervisor result or handle, and no supervisor retry absence boundary exist
  at base.
