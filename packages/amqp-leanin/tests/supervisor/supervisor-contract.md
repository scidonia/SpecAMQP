# Supervisor contract

`AmqpLeanIn.Supervisor` is one long-lived owner root above `AmqpLeanIn.Client`.
`connect` completes the initial AMQP handshake and starts the root; `send`,
`receive`, `accounting`, and `close` are requests to that root. When a read-side
transport failure ends the current connection, the root reads the failed
client's accounting, closes it, waits on the injected supervisor clock, and
connects afresh under the same handle. The root is not replaced and the handle
is not reissued. A clean peer close, an authentication refusal, a configuration
refusal, and a failed write are not recovery triggers.

These scenarios drive that public boundary only. The actor is the Lean caller in
`driver.lean`, interpreted over the built package modules with `lean --run` and
importing only `AmqpLeanIn.Supervisor`; it is not a separately compiled
executable. Every operation runs through `Runtime.runOn` on the carrier loop
and executor the root itself uses, created by `Runtime.withCarrierLoop`. The
peer is the independent Python standard-library listener `peer.py`;
certificate and key material is the fixed PEM set under `../channel/fixtures/`,
read-only. Nothing here reaches a non-loopback address, generates a
certificate, or asserts on elapsed time.

The peer's accept and socket timeouts bound accept, read, and teardown liveness,
and the driver's host-time bounds are setup watchdogs around the carrier's own
IO completion. A scenario's outcome is decided by the injected clock's instants
and the peer's parsed events; no assertion reads elapsed time.

## Wire shape

The peer parses and writes actual AMQP 1.0 frames rather than byte patterns: the
protocol header, then framed Open, Begin, Attach, Flow, Transfer, Disposition,
and Close performatives on channel 0, and the SASL header with its mechanisms,
init, and outcome frames where the environment selects PLAIN. It attaches a
sender endpoint named `receive` on handle 30 for the caller's receiver link, and
a receiver endpoint named `send` on handle 20 for the caller's sender link, and
it announces `next-outgoing-id=0`, `incoming-window=64`, and
`outgoing-window=64` unless a scenario names another window.

The peer reports parsed values, not verdicts: `OUTBOUND` carries the
delivery-number, delivery-tag, message-format, the octets of every Data section,
and the count of non-Data sections it parsed from the caller's Transfer;
`INBOUND` carries the payload it sent; `DISPOSITION_SENT` carries the role,
inclusive range, and settled flag; `SASL_INIT` carries the mechanism and the
initial-response octet count, never the credential bytes; `CONNECT <n>` is the nth session whose
Open/Begin/Attach it parsed; `ATTEMPT <n>` is the nth accepted TLS connection.
An unreadable message is reported as `OUTBOUND parse-fail` rather than guessed
at, and the caller compares parsed numbers and decoded byte sequences, so a
token-preserving near miss cannot satisfy a relation.

The peer serves the whole run from one listener. `PROBE` replies with the
current attempt and parsed-connection counters. `WAIT <attempts> <conns> <ms>`
replies once an attempt or a parsed session appears beyond the supplied
baseline, or once the caller's liveness window elapses; its reply names which
of the two happened. `RESET` sends a real TCP reset on the first session,
`FILL <n>` sends `n` distinct inbound deliveries on the first session and waits
until it has parsed their settled Dispositions, and `REOPEN` reopens the peer's
exhausted session window and sends one inbound barrier. The peer contains no
assertion.

## The clock boundary

The supervisor derives its retry clock from the `HarnessClock` supplied in its
`Options`, and that clock's list holds the retry deadlines and the caller's
markers; nothing is installed on the carrier loop's live wheel, and
`Client.Options.clock` is unset on every attempt so the client and its TLS
teardown keep the live wheel. The driver advances the harness clock on a stock
thread through `IO.asTask`, and the resumed computation returns through the
runtime's shared route. The caller reads `HarnessClock.now` after each advance,
so a marker one millisecond before a retry deadline proves that no deadline
could have fired earlier: the advance stops at the marker's instant, not at the
deadline's.

The driver's polling helpers park on the live clock for a couple of
milliseconds between observations. That park leaves the carrier's loop free to
service the connection's socket completions, and the host-time deadline that
bounds the poll is a setup watchdog, not an outcome.

## Running one scenario

The caller is interpreted against the built `AmqpLeanIn` modules. The package's
default build compiles those modules; the interpreter then needs the native
dependency libraries loaded for LeanIn's socket shim and for the TLS stack, so
the command builds each dependency's shared library before the caller runs. The
command below runs S2C1; set `S2_CASE` to another scenario identifier to select
it.

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#leanin --command bash -euc '
cd packages/amqp-leanin
LAKE_NO_CACHE=1 lake build
D=../../lean/.lake/amqp-leanin/packages
(cd "$D/LeanIn" && LAKE_NO_CACHE=1 lake build LeanIn:shared)
(cd "$D/sc_tls" && LAKE_NO_CACHE=1 lake build Tls:shared && \
  LAKE_NO_CACHE=1 lake build openssl:shared)
cd tests/supervisor
L=$PWD/../../../../lean/.lake/amqp-leanin/packages/LeanIn/.lake/build/lib
S=$PWD/../../../../lean/.lake/amqp-leanin/packages/sc_tls/.lake/build/lib
env -u AMQP_LEANIN_POLICY_NAME -u AMQP_LEANIN_POLICY_KEY \
  S2_CASE=S2C1 LAKE_NO_CACHE=1 lake --dir ../.. env lean \
  --load-dynlib="$S/libopenssl.so" --load-dynlib="$S/libtls_Tls.so" \
  --load-dynlib="$L/libnetuv.so" --load-dynlib="$L/libleanin_LeanIn.so" \
  --run driver.lean
'
```

S2C2b selects PLAIN through the static synthetic pair the security layer reads,
so its invocation prefixes both variables with process-local values that are
not a live account identity:

```sh
env AMQP_LEANIN_POLICY_NAME=s2-synthetic \
    AMQP_LEANIN_POLICY_KEY=s2-synthetic \
    S2_CASE=S2C2b LAKE_NO_CACHE=1 lake --dir ../.. env lean …
```

S2C2c supplies exactly one of them, the incomplete pair the security layer
refuses:

```sh
env -u AMQP_LEANIN_POLICY_KEY \
    AMQP_LEANIN_POLICY_NAME=s2-synthetic \
    S2_CASE=S2C2c LAKE_NO_CACHE=1 lake --dir ../.. env lean …
```

Exit status 0 means the scenario's `Then` holds, 1 means its own assertion
failed, and 2 means a setup failure that never reached the assertion.

## The delivery mailbox capacity

The client creates its deliveries mailbox with a fixed capacity in
`AmqpLeanIn/Driver.lean`. S2C1a's fill is exactly that capacity, and the driver
reads the number out of the driver source the run is built from rather than
repeating it as a fixture constant, so a change to the production capacity
changes the scenario's fill and drain together.

## Setup barriers

Two barriers make a scenario's pre-state observable without consuming the
subject:

- **The encoding-refusal probe.** A `Supervisor.send` whose only section is not
  a described value is refused by the message encoder before any write, credit,
  or ledger change. While the connection is still open the client reports that
  protocol refusal; once the client has recorded a transport failure it reports
  the stored cause instead. S2C1a asks for that stored cause until it appears,
  which proves the failure was recorded while the mailbox was still full and
  before the caller drained anything. The probe never reads the deliveries
  mailbox.
- **The peer's counters.** An absence check advances to a test-owned marker and
  then asks the peer for its current attempt and parsed-connection counters with
  `PROBE`; no waiting window decides absence. `WAIT` is used only for an
  expected positive event, and its expiry is a setup failure, never a scenario
  outcome.

## S2C1

**A surfaced read-side transport loss recovers under the same handle at 100 ms.**

**Actor:** a Lean caller holding one opaque `AmqpLeanIn.Supervisor` value.

**Given:** `peer.py s2-c1` is ready on `127.0.0.1` with the fixed TLS fixtures and
the caller trusts `../channel/fixtures/trusted-ca.pem`. The caller supplies the
injected `HarnessClock` and the peer grants positive sender credit.

**When:** the caller connects, starts one `receive` on that handle, waits until
the peer has parsed the initial session, and the peer performs a real loopback
transport reset.

**Then:** after the caller advances the harness clock to 99 ms the peer still
reports one parsed connection; at exactly 100 ms the peer parses the
replacement, the original `receive` returns the peer's distinct `S2:C1:response`
message on the same handle, and a subsequent `send` on that handle returns a
delivery-number the peer's parsed Transfer carries for `S2:C1:request`. The
outcome is determined by the injected clock's instants and the peer's parsed
events. A missing replacement, a receive error, or a send whose delivery-number
is not the parsed Transfer's is the assertion failing. A connect failure, a
missing reset report, or a peer that does not report its parsed frames is a
setup failure.

**Why:** this proves same-handle usability after a real, surfaced read-side
transport error and the first off-wheel retry.

Run it with `S2_CASE=S2C1`.

## S2C1a

**A full deliveries mailbox preserves the original transport cause.**

**Actor:** a Lean caller holding one opaque supervisor handle.

**Given:** `peer.py s2-c1a` is ready with the same TLS fixtures and positive
sender credit. The delivery mailbox's capacity is the number
`AmqpLeanIn/Driver.lean` creates it with; the caller derives it from that source.

**When:** the caller connects, the peer sends exactly that many distinct inbound
messages while the caller does not receive, the peer parses all of their settled
Dispositions, and then resets the transport. The caller waits until the client
has recorded the failure, drains the queued messages, and starts one more
`receive`.

**Then:** the eight (or however many the source creates) queued messages drain
in order, each equal to its own peer payload, and the next `receive` surfaces
the stored read-side transport cause rather than the terminal close: after the
caller advances the harness clock to 99 ms the peer still reports one parsed
connection, and at exactly 100 ms the pending `receive` returns the peer's
distinct `S2:C1a:replacement` message from the replacement connection. A
terminal `.closed` after the drain is the assertion failing, because the
original transport cause was masked by the full mailbox. A fill that does not
settle, a reset that is not reported, or a peer that does not parse the
replacement is a setup failure.

**Why:** the original transport cause must remain observable after the bounded
receive mailbox fills, or a real read-side loss can be mistaken for a clean
close.

Run it with `S2_CASE=S2C1a`.

## S2C1b

**A clean remote close remains terminal.**

**Actor:** a Lean caller holding one opaque supervisor handle.

**Given:** `peer.py s2-c1b` is ready with the same TLS fixtures and positive
sender credit.

**When:** the caller connects, the peer sends a parsed clean AMQP Close on the
established connection, and the caller calls `receive`. After the caller's result
is known, a test-owned marker advances the injected clock past the first retry
interval.

**Then:** `receive` returns exactly the terminal `.closed`, and after the
marker the peer still reports only the initial parsed connection. The initial
parsed session is the affirmative control for the absence detector. An
injected clock that advances to a different instant, a replacement connection,
or a receive that stays pending is the assertion failing. A connect failure or a
peer that does not complete its Close is a setup failure.

**Why:** only a surfaced transport cause starts recovery; a clean close remains
`.closed` and terminal.

Run it with `S2_CASE=S2C1b`.

## S2C2a

**Consecutive transient failures use the capped schedule.**

**Actor:** a Lean caller holding a fresh supervisor handle for this scenario.

**Given:** `peer.py s2-c2a` is ready with the same TLS fixtures and positive
sender credit on the initial session.

**When:** after the initial parsed connection the peer resets it, and the caller
advances the injected clock one deadline at a time. The peer drops the next five
replacement attempts after parsing their protocol header, producing successive
transient transport failures, and completes the sixth replacement with a parsed
session and the distinct `S2:C2a:recovered` message.

**Then:** the attempts appear after 100, 200, 400, 800, 1000, and 1000 ms of
virtual time and not before; each pre-deadline advance stops at the marker's
instant, so no deadline could have fired earlier; the advance that reaches each
deadline reaches exactly that instant; and after the capped failures the same
pending `receive` returns the recovered message. The scenario exercises
continued recovery through and beyond the one-second cap without claiming a
finite run proves an unbounded lifetime. An attempt before its deadline, a
deadline the clock does not reach, or a missing attempt at the deadline is the
assertion failing. A connect failure, a missing reset report, or a peer that
drops the wrong attempt is a setup failure.

**Why:** the retry promise includes the exponential delays, the one-second cap,
and continuation, not only one successful first retry.

Run it with `S2_CASE=S2C2a`.

## S2C2b

**A refused authentication on a replacement is terminal.**

**Actor:** a Lean caller holding one opaque supervisor handle.

**Given:** the process environment carries both `AMQP_LEANIN_POLICY_NAME` and
`AMQP_LEANIN_POLICY_KEY`, with the synthetic process-local values the run
command supplies, so every connection attempt selects PLAIN. `peer.py s2-c2b`
is ready with the same TLS fixtures; it accepts the first session's PLAIN
exchange and refuses the first replacement's with the declared `auth` outcome.

**When:** the caller connects, starts one `receive`, the peer resets the first
session, the caller advances the clock through the first retry deadline, and the
peer parses the replacement's `sasl-init` and refuses it.

**Then:** `receive` returns the typed authentication failure for PLAIN with the
`auth` outcome, and a later clock advance produces no third parsed connection.
The initial parsed session and the replacement's parsed SASL frame affirm that
the same detector works. A delivered message, a `.closed` result, or a third
parsed connection is the assertion failing. A connect failure or a peer that
does not refuse is a setup failure.

**Why:** an authentication refusal ends the recovery chain; it must not be
mistaken for a transient transport event.

Run it with `S2_CASE=S2C2b` and both synthetic policy variables as shown above.

**Coverage limit.** The refusal's terminal classification is reached by the
recovery classifier (`retryChain`'s non-transport branch). The public result this
scenario asserts is that boundary; the branch itself is checked in the same
change by focused source review and typecheck, because the classification branch inside `retryChain` is not separately
observable through the public handle.

## S2C2c

**An incomplete policy pair is refused before AMQP and does not start a retry.**

**Actor:** a Lean caller of `AmqpLeanIn.Supervisor.connect`.

**Given:** the process environment carries exactly one of
`AMQP_LEANIN_POLICY_NAME` and `AMQP_LEANIN_POLICY_KEY`, with the synthetic
process-local value the run command supplies. `peer.py s2-c2c` is ready with the
same TLS fixtures.

**When:** the caller invokes `connect` with the injected harness clock, then
advances it past the first retry interval.

**Then:** `connect` returns exactly `.config` and no supervisor. The peer's
report shows one TLS session and no parsed AMQP protocol header or session, and
after the clock advance it still shows exactly that one TLS attempt and no
parsed connection. A returned supervisor, a different typed failure, a parsed
AMQP connection, or a second TLS attempt is the assertion failing. A connect
that fails before TLS, or a peer that does not report its TLS session, is a
setup failure.

**Why:** an incomplete A2 credential pair is a configuration refusal, and it
must not begin a connection chain.

Run it with `S2_CASE=S2C2c` and one synthetic policy variable as shown above.

**Coverage limit.** The incomplete pair is refused before a supervisor root
exists, so this boundary can report the refusal and the absence of a retry, but
it cannot exercise the recovery classifier's configuration branch. That branch
(`retryChain` treats every non-transport failure as terminal) is checked by
focused source review and typecheck in the same change.

## S2C2d

**A failed public send does not start recovery.**

**Actor:** a Lean caller holding one connected supervisor handle.

**Given:** `peer.py s2-c2d` completes Begin and a handle-20 Flow with the peer's
`incoming-window=0` and `link-credit=8`, so link credit is positive while the
session window is exhausted. It reports parsed Transfers and parses a `REOPEN`
control.

**When:** the caller sends one message; the first `send` must be refused. The
caller advances the injected clock through the first retry deadline, asks the
peer for any new parsed connection, then releases the peer to reopen the window
and send one inbound barrier. After receiving that barrier, the caller sends a
second message.

**Then:** the first `send` returns exactly `protocol(illegal-state, limit)` and
writes no Transfer; after the clock reaches 100 ms the peer still reports only
the original parsed connection; the reopened window and barrier are processed;
and the second `send` returns a delivery-number the peer's parsed Transfer
carries for `S2C2d:second`, with message-format 0 and no non-Data section. The
initial parsed session is the affirmative control for the absence detector. A
first `send` that returns an id, a replacement connection, or a second message
the peer does not parse is the assertion failing. A connect failure, a failed
barrier, or a peer that does not report its frames is a setup failure.

**Why:** a failed public send must be returned without creating a recovery
chain.

Run it with `S2_CASE=S2C2d`.

**Coverage limit.** The public client boundary cannot deterministically produce
and attribute a `Channel.write` transport error separately from a reader-
observed loss, so this scenario tests the deterministic public send refusal and
the no-recovery outcome. The direct propagation of a failed write
(`Supervisor.send` returns the client's failure without submitting a recovery)
is checked by focused source review and typecheck, not claimed as scenario
coverage.

## S2C2e

**Closing during a pending retry retires its timer.**

**Actor:** a Lean caller holding one supervisor handle.

**Given:** `peer.py s2-c2e` is ready with positive sender credit; after the
initial parsed session it resets the transport on `RESET` and remains available
to report any later parsed connection.

**When:** the caller connects, starts one `receive`, the peer resets the
transport, and the caller waits until exactly one retry timer is pending. The
caller invokes `close` while the virtual instant is unchanged, then a test-owned
marker advances virtual time one millisecond.

**Then:** `close` completes before the 100 ms deadline with `HarnessClock.now`
unchanged, `HarnessClock.pending` drops by exactly one (from one to zero), and
after a marker advances past the canceled deadline the peer still reports only
the initial parsed connection. This is exactly-once retirement at the observable
effect, not a count of internal cancellation calls. A `close` that is still
pending at the marker, a timer that remains, or a later connection is the
assertion failing. A connect failure, a missing reset report, or no pending
retry timer is a setup failure.

**Why:** `close` must retire the pending retry and prevent a later connection
attempt.

Run it with `S2_CASE=S2C2e`.
