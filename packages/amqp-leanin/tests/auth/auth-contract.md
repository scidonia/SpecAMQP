# Authentication contract

The client's security layer runs on the channel `AmqpLeanIn.Channel.connect`
returned and before the AMQP header exchange. It reads exactly two process
environment variables: `AMQP_LEANIN_POLICY_NAME`, the shared access policy's
name, and `AMQP_LEANIN_POLICY_KEY`, its key exactly as Service Bus issues it —
base64 text, carried as the password rather than decoded. Neither variable being
set keeps the client's existing no-auth path. Both being present and non-empty
selects SASL PLAIN. Every other combination — one present and the other absent,
either empty, or both empty — fails closed before any AMQP octet with the
nullary `AmqpLeanIn.Client.Error.config`, whose fixed rendering is
`sasl plain credentials incomplete`.

These scenarios drive that public boundary only. The actor is the Lean caller in
`driver.lean` or `driver-post.lean`, interpreted over the built package modules
with `lean --run` and importing `AmqpLeanIn.Client`; it is not a separately
compiled executable. The peer is the independent Python standard-library
listener `peer.py`; certificate and key material is the fixed PEM set under
`../channel/fixtures/`, read-only. Nothing here reaches a non-loopback address,
generates a certificate, raises a real credential, or asserts on elapsed time. A
peer socket timeout bounds accept, read, and teardown liveness; no timeout is an
outcome assertion.

The peer parses and writes actual protocol bytes rather than matching patterns.
It reports what it parsed, on one flushed line per observation; it asserts
nothing. Exit status 0 means the caller's `Then` holds, 1 means its own
assertion failed, and 2 means a setup failure that never reached the assertion.

## Wire shape

SASL frames are frame type `1`, channel 0, with an eight-octet header. The
client sends the SASL protocol header `AMQP\x03\x01\x00\x00`; the peer answers
with the same header and a `sasl-mechanisms` frame announcing `PLAIN`; the
client initiates with `sasl-init`, whose `mechanism` is `PLAIN` and whose
`initial-response` is

    authzid NUL authcid NUL passwd

per RFC 4616 §2, where the authorization identity is empty, the authentication
identity is the policy name as UTF-8, and the password is the key text as UTF-8.
The peer answers with a `sasl-outcome`; a successful one is followed by a second
protocol-header exchange for the AMQP layer, then Open, Begin, and both Attaches.
The peer reports the mechanism and the hex of the `initial-response` it parsed,
and the ordered events it observed. The caller compares byte sequences it
decoded and numbers it parsed, so a token-preserving near miss cannot satisfy a
relation.

## Running one scenario

The caller is interpreted against the built `AmqpLeanIn` modules. The package's
default build compiles those modules; the `lean` interpreter then needs the
native dependency libraries loaded for LeanIn's socket shim and for the TLS
stack. The dependency copies the shell provisions carry sources but no build
output, so the command builds each dependency's shared library before the caller
runs.

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#leanin --command bash -euc '
cd packages/amqp-leanin
LAKE_NO_CACHE=1 lake build
D=../../lean/.lake/amqp-leanin/packages
(cd "$D/LeanIn" && LAKE_NO_CACHE=1 lake build LeanIn:shared)
(cd "$D/sc_tls" && LAKE_NO_CACHE=1 lake build Tls:shared && \
  LAKE_NO_CACHE=1 lake build openssl:shared)
cd tests/auth
L=$PWD/../../../../lean/.lake/amqp-leanin/packages/LeanIn/.lake/build/lib
S=$PWD/../../../../lean/.lake/amqp-leanin/packages/sc_tls/.lake/build/lib
env -u AMQP_LEANIN_POLICY_NAME -u AMQP_LEANIN_POLICY_KEY \
  A2_CASE=AUTH1 AMQP_LEANIN_POLICY_NAME=A2-TEST-POLICY \
  AMQP_LEANIN_POLICY_KEY=A2-SYNTHETIC-KEY LAKE_NO_CACHE=1 \
  lake --dir ../.. env lean \
  --load-dynlib="$S/libopenssl.so" --load-dynlib="$S/libtls_Tls.so" \
  --load-dynlib="$L/libnetuv.so" --load-dynlib="$L/libleanin_LeanIn.so" \
  --run driver.lean
'
```

That invocation runs AUTH1. Use `--run driver.lean` for AUTH1, AUTH3, and
AUTH7, which name only the surface present before this slice, and
`--run driver-post.lean` for AUTH2, AUTH4, AUTH5, AUTH11, and AUTH12. The
credential variables are set or left unset per scenario as its Given states;
AUTH5 and AUTH11 run with both unset, and each AUTH12 row is its own process
with exactly that row's assignments.

Neither `AmqpLeanIn:shared` nor the root `Client:shared` target is used: the
root `Client` library's `Client/Test/*` consumers each define `main`, so those
shared links fail with duplicate symbols.

### AUTH1

**The PLAIN initial response binds the environment's policy name and key text.**

**Actor:** a Lean caller of `AmqpLeanIn.Client`.

**Given:** the process environment is exactly
`AMQP_LEANIN_POLICY_NAME=A2-TEST-POLICY` and
`AMQP_LEANIN_POLICY_KEY=A2-SYNTHETIC-KEY`, and `peer.py auth-plain` is ready on
`127.0.0.1` presenting `../channel/fixtures/trusted-leaf.pem` and its key signed
by `../channel/fixtures/trusted-ca.pem`, which the caller trusts.

**When:** the caller invokes `Client.connect("127.0.0.1", port, { caFile := … })`.

**Then:** the peer-parsed `sasl-init` names mechanism `PLAIN`, and its parsed
binary `initial-response` field equals the byte sequence empty authorization
identity, NUL, the policy name as UTF-8, NUL, the key text as UTF-8 — derived
from the same environment the caller supplied, not retyped. A peer report of no
`sasl-init`, a different mechanism, or any other byte sequence fails the
assertion. A connect failure or a peer that reports no trace is a setup failure,
because the relation was never reached.

**Why:** the credential on the wire is the contract; the policy name and the
undecoded key text must be the ones the environment supplied.

### AUTH3

**An unverified TLS peer receives no PLAIN application bytes.**

**Actor:** A Lean caller of `AmqpLeanIn.Client`.

**Given:** the process environment is exactly `AMQP_LEANIN_POLICY_NAME=A2-TEST-POLICY` and `AMQP_LEANIN_POLICY_KEY=A2-SYNTHETIC-KEY`; one loopback peer presents `../channel/fixtures/trusted-leaf.pem` and its key signed by `../channel/fixtures/trusted-ca.pem`, and a second loopback peer presents `../channel/fixtures/untrusted-leaf.pem` and its key signed by `../channel/fixtures/untrusted-ca.pem`. The caller trusts only `../channel/fixtures/trusted-ca.pem`. The peer parses the trusted connection's SASL fields and reports application-byte counts for both connections without asserting.

**When:** the caller invokes public `Client.connect("127.0.0.1", trustedPort, { caFile := some "../channel/fixtures/trusted-ca.pem" })`, closes the returned client, then invokes public `Client.connect("127.0.0.1", unverifiedPort, { caFile := some "../channel/fixtures/trusted-ca.pem" })`.

**Then:** the trusted peer's parsed `sasl-init.initial-response` field equals the bytes derived from that same process environment as empty authzid, NUL, UTF-8 policy name, NUL, UTF-8 key text; the public result for the unverified connection is exactly `.error (.transport (.tls (.connect _)))`; and the unverified peer reports zero TLS application bytes (no SASL or AMQP bytes). The trusted connection's parsed protocol bytes affirmatively show that the same application-byte detector observes bytes when present. Assert parsed fields and the typed constructor, not report-text token presence or diagnostics. A complete trusted-peer trace with no `sasl-init` fails the initial-response assertion (the expected base case); only a missing trace, a TLS setup failure on the trusted peer, or an unparseable report is setup failure, not the expected assertion result.

**Why:** the credentials must be bound to the caller's environment and must not be sent when the public client's TLS chain verification fails.

### AUTH7

**The SASL exchange completes before the AMQP protocol header and Open.**

**Actor:** a Lean caller of `AmqpLeanIn.Client`.

**Given:** the same explicit synthetic pair and the same `peer.py auth-plain`
peer.

**When:** the caller invokes `Client.connect` and then reads the peer's ordered
event report.

**Then:** the peer's parsed trace contains `sasl-header`, `sasl-mechanisms`,
`sasl-init`, and `sasl-outcome` in that order, and every one of them precedes
both `amqp-header` and `amqp-open`; `connect` returns. A trace that begins with
the AMQP header, or that interleaves the AMQP events with a missing SASL step,
fails the assertion. A connect failure or a missing trace is a setup failure.

**Why:** establishing the security layer before the connection is the ordering
the security section requires, and it is separate from the bytes AUTH1 binds.

### AUTH2

**A challenge after the PLAIN initial response is refused without a second
tuple.**

**Actor:** a Lean caller of `AmqpLeanIn.Client`.

**Given:** `peer.py auth-challenge` parses the caller's initial PLAIN tuple, sends
a valid `sasl-challenge`, then a successful `sasl-outcome`, and counts every
later SASL frame. The caller runs with the explicit synthetic pair.

**When:** the caller invokes `Client.connect`.

**Then:** `connect` returns `Client.Error.authentication` with mechanism
`PLAIN`; the peer reports exactly one `sasl-init` and no `sasl-response`.
A returned client, any other error constructor, a second `sasl-init`, or a
`sasl-response` fails the assertion. A missing peer report is a setup failure.

**Why:** PLAIN's whole message is its initial response; answering a challenge
would put the credential tuple on the wire twice.

### AUTH4

**A rejected PLAIN credential is the typed authentication failure, the channel
closes, and nothing retries.**

**Actor:** a Lean caller of `AmqpLeanIn.Client`.

**Given:** `peer.py auth-reject` parses the initial PLAIN request, sends a
`sasl-outcome` carrying the declared `auth` code, drains to EOF, and reports the
number of accepted connections. The caller runs with the explicit synthetic
pair.

**When:** the caller invokes `Client.connect`, then releases the peer's
`CONNECT_RETURNED` barrier and reads its second-accept check.

**Then:** `connect` returns `Client.Error.authentication` whose mechanism is
`PLAIN` and whose outcome equals the peer-parsed outcome name `auth`; the peer
reports clean EOF on that connection; exactly one connection was accepted; and
the post-barrier nonblocking accept finds none. A returned client, a different
constructor or outcome, an open channel, or a second connection fails the
assertion. The first accepted connection is the affirmative control for the
second-accept detector, so a missing barrier or report is a setup failure.

**Why:** a refused credential is a typed outcome the caller can branch on, and
the client must not reconnect behind its back.

### AUTH5

**The public request rendering carries no credential octets.**

**Actor:** a Lean caller of the public `AmqpLeanIn`/`Client.Sasl` request type.

**Given:** both credential variables are unset. The caller holds a synthetic
sentinel key and its UTF-8 octets, and renders `Request.initiateWithResponse`
and `Request.respond` carrying them through the public `Repr` instance.

**When:** the caller renders both requests and applies its detector to each.

**Then:** the same-run controls pass — the detector finds the sentinel text in a
raw-string control and finds the octet rendering in a control rendered by an
independently derived `Repr` over the same octets — and neither request
rendering contains the sentinel text nor the octet rendering. A rendering that
exposes either fails the assertion. A failed control is a setup failure: the
detector is not shown to work.

**Why:** a value that can carry a password must not reach a log through a
derived rendering; the affirmative controls keep an empty rendering from
passing by accident.

### AUTH11

**The generic `sasl-response` emitter writes exactly the caller's octets.**

**Actor:** a Lean caller of the public `Client.Sasl.step` surface.

**Given:** both credential variables are unset. A deterministic in-memory peer
is built from public values: the SASL protocol header from the declared
version, and a `sasl-mechanisms` frame announcing `PLAIN` written by the frame
writer. The caller advances the engine with `sendHeader`, the peer's header, the
mechanisms, and one initiation, reaching the phase that admits a response.

**When:** the caller submits `Request.respond` with one fixed response byte
array and hands the emitted octets to the peer.

**Then:** the peer parses exactly one emitted SASL frame, requires the
`sasl-response` performative, and its mandatory `response` field equals the
requested octets byte for byte. A refused request, a different number of
emitted frames, or a parsed response that differs fails the assertion. A
missing declared SASL version or mechanisms type, or a refusal while building
the legal phase, is a setup failure.

**Why:** the generic response emitter is public, so the octets it puts on the
wire are its contract, independently of any one mechanism's dialogue.

### AUTH12

**Environment selection: absent keeps no-auth, both non-empty select PLAIN, and
every other pair fails closed before any application byte.**

**Actor:** a Lean caller of `AmqpLeanIn.Client`, with one public
`AmqpLeanIn.Channel` control connection first.

**Given:** one process per row, with exactly the row's environment mapping.
`peer.py auth-matrix` first accepts the control connection and parses the fixed
AMQP protocol header the caller writes with public `Channel.write`, proving its
application-byte reader works; it then accepts the subject connection.

**When:** the caller connects the control channel, writes the header, closes it,
then invokes `Client.connect` for the subject.

**Then:** the row's outcome holds, asserted against the peer's parsed fields:

1. absent/absent — `connect` returns a client, the subject route is `amqp`, and
   no SASL frame was seen;
2. absent/empty — `Client.Error.config`;
3. absent/nonempty — `Client.Error.config`;
4. empty/absent — `Client.Error.config`;
5. empty/empty — `Client.Error.config`;
6. empty/nonempty — `Client.Error.config`;
7. nonempty/absent — `Client.Error.config`;
8. nonempty/empty — `Client.Error.config`;
9. nonempty/nonempty — `connect` returns a client, the subject route is
   `sasl`, and the parsed `sasl-init.initial-response` equals the tuple derived
   from that row's two values.

For every `.config` row the rendering is exactly
`sasl plain credentials incomplete`, and the peer reports zero application bytes
on the subject connection: no SASL frame, no AMQP header, and no Open. A
different constructor or rendering, a returned client, an application byte, or
a SASL route on a failing row fails the assertion. For the accepting rows the
route must be the one the rule names. A control connection that does not parse
the fixed header is a setup failure, because the application-byte detector was
not affirmatively exercised.

**Why:** the environment is the only credential ingress, and its incomplete
states must fail closed rather than silently downgrade to no authentication.

## Verified TLS

The security layer runs only on the channel `Channel.connect` returned, after
that constructor has verified the peer's certificate chain and the requested
identity; it is invoked before the AMQP header exchange. AUTH3 exercises the
public `Client.connect` boundary: a trusted peer's PLAIN initial-response is
bound to the supplied environment, while an untrusted chain returns the typed
TLS failure before any TLS application bytes. F22 and F23 separately verify
`Channel.connect` refusal for an untrusted chain and a trusted chain with the
wrong requested host identity. The call-site ordering is inspected at
`Channel.lean:492-495,513-514` and `Driver.lean:1527-1541`.
