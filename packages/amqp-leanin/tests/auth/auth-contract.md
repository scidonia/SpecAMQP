# Authentication contract

The LeanIn-backed client's authentication layer is `AmqpLeanIn.Auth`, a separate
module over the public `AmqpLeanIn.Client` boundary. The caller supplies an
`AmqpLeanIn.Client.SaslHandler` through `Options.sasl`; the client driver invokes
that handler on the connection owner lane after `AmqpLeanIn.Channel` has
verified TLS and before any AMQP protocol header or Open octet is written.

## Public boundary

`AmqpLeanIn.Auth` exposes:

- `nameVariable : String` and `keyVariable : String`, the environment variable
  names `AMQP_LEANIN_POLICY_NAME` and `AMQP_LEANIN_POLICY_KEY`.
- `Credentials`, an opaque credential value with a private constructor and
  private fields. Its `Repr` is exactly
  `AmqpLeanIn.Auth.Credentials <redacted>`; neither the policy name nor the key
  reaches a rendering.
- `load : (String -> Option String) -> Except AmqpLeanIn.Client.Error (Option Credentials)`,
  the pure environment rule:
  - both variables absent -> `.ok none` (no authentication, no SASL frame);
  - both present and non-empty -> `.ok (some creds)`;
  - every other combination, including a present-but-empty variable -> `.error .config`.
- `plainResponse : Credentials -> ByteArray`, the RFC 4616 PLAIN message:
  empty authorization identity, NUL, the policy name as UTF-8, NUL, and the key
  text as UTF-8, undecoded.
- `plainHandler : Credentials -> AmqpLeanIn.Client.SaslHandler`, the inline
  owner-lane exchange with those credentials.
- `handler : AmqpLeanIn.Client.SaslHandler`, the supported plug-in route. On
  each owner-lane invocation it reads the two process environment variables,
  applies the `load` rule, passes through with no application byte for
  absent/absent, reports `.error .config` with no application byte for an
  invalid pair, and invokes `plainHandler` for credentials.

The caller route is:

```lean
Options.sasl := some AmqpLeanIn.Auth.handler
AmqpLeanIn.Client.connect e addr "localhost" opts
```

`AmqpLeanIn.Client.connect e addr host opts` returns the opaque `Client` or a
typed `AmqpLeanIn.Client.Error`. The authentication outcomes are:

- `.config` for an invalid environment pair, before any application byte;
- `.authentication "PLAIN" outcome` for a refused exchange, where `outcome` is
  `"challenge"` when a `sasl-challenge` follows the PLAIN initial response, or
  the declared non-ok `sasl-code` name (`auth`, `sys`, `sys-perm`, `sys-temp`);
- `.transport e` for carrier errors and for a clean end of stream before the
  SASL exchange completes;
- `.protocol condition reasonClass message` for a malformed frame, a
  protocol-layer SASL refusal with a condition, or trailing octets after a
  successful outcome.

No error, rendering, or diagnostic carries the policy name, the key, or the
initial-response bytes.

## Wire shape

The client sends the SASL protocol header `AMQP\x03\x01\x00\x00`; the peer
answers with the same header and a `sasl-mechanisms` frame announcing `PLAIN`.
The client sends one `sasl-init` whose `mechanism` is `PLAIN` and whose
`initial-response` is `authzid NUL authcid NUL passwd` per RFC 4616, with an
empty authorization identity, the policy name as UTF-8, and the key text as
UTF-8. A successful `sasl-outcome` is followed by the AMQP protocol header
`AMQP\x00\x01\x00\x00`, then Open, Begin, and both Attaches. Every SASL frame
precedes both the AMQP protocol header and Open.

## Harness, fixtures, and exit statuses

The compiled caller is `tests/auth/AuthDriver.lean`, built as the non-default
`amqp-leanin-auth-contract` target (`root := `AuthDriver`, `srcDir :=
"tests/auth"`, link arguments `-luv -lssl -lcrypto`). The peer is the
independent Python standard-library loopback peer `tests/auth/peer.py`. It
parses the caller's actual TLS bytes, SASL header, frames, and AMQP values with
its own codec, writes real frames, reports one flushed line per observation,
and asserts nothing.

Fixed fixtures are read only from `../channel/fixtures/`: `trusted-ca.pem`,
`trusted-leaf.pem`, `trusted-leaf-key.pem`, `untrusted-ca.pem`,
`untrusted-leaf.pem`, `untrusted-leaf-key.pem`. Fixed synthetic operands are
policy name `A2-TEST-POLICY`, ordinary key `A2-SYNTHETIC-KEY`, the
base64-looking key `QUJD` (its base64-decoded bytes are `41 42 43`), and the
redaction sentinel key `A2-SENTINEL-KEY-9F3C`. No real or confidential
identifier appears. Loopback `127.0.0.1` only; host `"localhost"`; the caller
trusts `../channel/fixtures/trusted-ca.pem` unless stated otherwise. No
randomness, generated certificate, real clock assertion, non-loopback network,
or live broker is used. Peer socket timeouts bound accept, setup, and teardown
liveness only; no timeout is an outcome assertion.

Exit status of `amqp-leanin-auth-contract <ID>` is 0 when the scenario's own
assertions hold (`<ID>: pass` on stdout), 1 when its own assertion fails
(`ASSERT:` on stderr), and 2 when setup fails before the assertion (`SETUP:` on
stderr). Peer `ERROR`/`PEER` lines and malformed peer report lines are setup
failures. Driver failure output carries fixed relation labels and structural
counts only; it never interleaves credential bytes, renderings, or peer hex
report lines.

## Build and invocation commands

Build both the library and the contract executable from the repository root:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline \
  --no-update-lock-file .#leanin --command bash -euc '
cd packages/amqp-leanin
LAKE_NO_CACHE=1 lake build
LAKE_NO_CACHE=1 lake build amqp-leanin-auth-contract
'
```

Each scenario command below is executed from `packages/amqp-leanin/tests/auth`
after that build. The executable path is
`../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-auth-contract`.
`A2_AUTH_ROW` is read only by the AUTH5 driver, never by `AmqpLeanIn.Auth`.

## Reachability: new surface at base 21d48b3b15d42c69e5b58268bf9c50a02aa6df57

Every scenario below is `new surface`: the intended external boundary
`AmqpLeanIn.Auth` is absent at base revision
`21d48b3b15d42c69e5b58268bf9c50a02aa6df57` under any name. The base
observation was made on a tree extracted with `git archive
21d48b3b15d42c69e5b58268bf9c50a02aa6df57` into a fresh directory outside the
repository.

Absence evidence, on that extracted tree:

- `test ! -e packages/amqp-leanin/AmqpLeanIn/Auth.lean` exits 0.
- `grep -R -n -E 'AmqpLeanIn\.Auth|plainResponse|plainHandler|AMQP_LEANIN_POLICY' packages/amqp-leanin/AmqpLeanIn packages/amqp-leanin/lakefile.lean`
  exits 1 with no output.
- `grep -n -E 'amqp-leanin-auth-contract|AuthDriver' packages/amqp-leanin/lakefile.lean`
  exits 1 with no output.
- `test ! -e packages/amqp-leanin/tests/auth/AuthDriver.lean` exits 0; the base
  `packages/amqp-leanin/tests/auth` directory holds only the superseded
  `auth-contract.md` and `peer.py`, with no current `AmqpLeanIn.Auth` Lean
  boundary.

Equivalent-exposure check under any other name:

- `grep -R -n -E 'getEnv|AMQP_LEANIN_POLICY|plainResponse|plainHandler|Credentials' packages/amqp-leanin/AmqpLeanIn`
  exits 1 with no output.
- `SaslHandler` occurs only as the `abbrev SaslHandler` seam and its `Options.sasl`
  default in `packages/amqp-leanin/AmqpLeanIn/Driver.lean` (lines 106 and 123)
  and as the file-private test-local `saslHandler` in
  `packages/amqp-leanin/tests/client/ClientDriver.lean` (line 653), which uses
  fixed `tester`/`fixed-secret` bytes and loads no environment. No public
  credential-loading, PLAIN-construction, or environment-reading boundary
  exists at base.

Detector-validity control, a separate role on the same search detector against
byte-pinned existing base surfaces:

- `git rev-parse 21d48b3b15d42c69e5b58268bf9c50a02aa6df57:packages/amqp-leanin/AmqpLeanIn/Client.lean`
  is `d3667eaa930f510753571ac27ff3dc63779ffa86`; `git show` of that path has
  SHA-256 `d61b4d48acb7a0e214aa7e4462c1cb62e2d126e1d3d496ce036d945d2d42bba2`.
  The detector `grep -n -E 'namespace AmqpLeanIn\.Client|def connect'` finds
  lines 28 and 44.
- `git rev-parse 21d48b3b15d42c69e5b58268bf9c50a02aa6df57:packages/amqp-leanin/AmqpLeanIn/Driver.lean`
  is `136ea4a8484899a0598b9a2d7c5c0fbaaee160b6`; `git show` has SHA-256
  `6e9f1e467066f8d62b7592cf7f9a7d9d6c2aa47490485b7cf1ec83d116e1aa36`.
  The detector `grep -n -E 'abbrev SaslHandler|getEnv'` finds line 106
  (`abbrev SaslHandler`) and no `getEnv`.
- `git rev-parse 21d48b3b15d42c69e5b58268bf9c50a02aa6df57:packages/amqp-leanin/lakefile.lean`
  is `0d90d0c7f8cc3d2d51e5972ceba06b910dd730a6`; `git show` has SHA-256
  `cf740fdaad5e39fe3c2c950b7863dcf5ce50a737a6e0e6c7ecc9df6bd319282a`.
  The detector `grep -n 'lean_exe'` finds the existing targets at lines 90,
  100, and 111.

The detector therefore finds known existing modules and targets on the same
byte-pinned tree while its absence search finds no `AmqpLeanIn.Auth` token.

## AUTH1

**The PLAIN initial response binds the caller's policy name and key text at the peer.**

- **Actor:** compiled `AmqpLeanIn.Auth`/`AmqpLeanIn.Client` caller
  `AuthDriver.lean` (`amqp-leanin-auth-contract AUTH1`), one owner-lane
  connect episode.
- **Boundary/public operations:** `AmqpLeanIn.Auth.nameVariable`,
  `keyVariable`, `load`, opaque `Credentials`, `plainHandler`;
  `AmqpLeanIn.Client.connect e addr "localhost" opts` with
  `Options.sasl := some (Auth.plainHandler creds)`; `Client.close`; peer wire
  boundary.
- **Given:** policy variables and `LD_LIBRARY_PATH` unset; explicit lookup
  `fun v => if v == Auth.nameVariable then some "A2-TEST-POLICY" else if v ==
  Auth.keyVariable then some "QUJD" else none`; peer `python3 peer.py auth-plain`
  on the trusted fixtures; caller trusts `../channel/fixtures/trusted-ca.pem`,
  host `"localhost"`, `HarnessClock`.
- **When:** caller calls `Auth.load lookup`; on `.ok (some creds)` calls
  `Client.connect` with `Options.sasl := some (Auth.plainHandler creds)`; reads
  the peer `SASL_INIT` and `TRACE` lines; closes the returned client.
- **Then:** (1) `Auth.load lookup` structurally returns `.ok (some creds)`;
  (2) peer-reported `SASL_INIT` mechanism is `"PLAIN"`; (3) its decoded
  initial-response bytes equal, byte for byte, `[0] ++ name.toUTF8 ++ [0] ++
  key.toUTF8` derived from the same `name`/`key` operands passed to `lookup`;
  (4) the bytes differ from the non-empty-authzid, base64-decoded-key,
  swapped-field, and name-only near-miss sequences derived from the same
  operands; (5) peer-reported `TRACE` equals
  `sasl-header,sasl-mechanisms,sasl-init,sasl-outcome,amqp-header,amqp-open`;
  (6) `connect` returns a client and `close` returns without error; (7) failure
  output names the failed relation and byte lengths only.
- **Why:** the credential on the wire is the contract; the name and undecoded
  key text must be the caller's operands, not a re-encoding.
- **Reachability:** `new surface`; base observation as above. The public
  `load`, `plainHandler`, `Credentials`, and `plainResponse` names and the
  module/namespace are absent under any name.
- **Mock shape:** `peer.py auth-plain`: independent stdlib TLS server and
  SASL/AMQP value parser; reports `READY <port>`, `CONNECTION accepted`,
  `HANDSHAKE ok`, `SASL_INIT <mechanism> <initial-response-hex>`, `TRACE
  <events>`, `TEARDOWN eof|closed`; no assertions.
- **Command (from `packages/amqp-leanin/tests/auth`):**
  ```sh
  env -u LD_LIBRARY_PATH -u AMQP_LEANIN_POLICY_NAME -u AMQP_LEANIN_POLICY_KEY \
    ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-auth-contract AUTH1
  ```
- **Exit status:** 0 holds; 1 own assertion failed; 2 setup failure before
  assertion.

## AUTH2

**The environment handler authenticates inline over verified TLS before AMQP open.**

- **Actor:** compiled caller `AuthDriver.lean` (`AUTH2`), one owner-lane
  connect episode with the process-environment handler.
- **Boundary/public operations:** `AmqpLeanIn.Auth.handler`;
  `AmqpLeanIn.Client.connect e addr "localhost" opts` with `Options.sasl :=
  some Auth.handler`; `Client.close`; peer wire ordering.
- **Given:** `AMQP_LEANIN_POLICY_NAME=A2-TEST-POLICY`,
  `AMQP_LEANIN_POLICY_KEY=A2-SYNTHETIC-KEY`; peer `peer.py auth-plain` on the
  trusted fixtures; caller trusts trusted-ca, host `"localhost"`,
  `HarnessClock`.
- **When:** caller invokes `Client.connect` once with `Options.sasl := some
  Auth.handler`; reads the ordered peer report from `READY` through `TRACE`,
  closes the returned client, and reads through `TEARDOWN`.
- **Then:** (1) the report line order has exactly one `CONNECTION accepted`,
  after `READY`, and `HANDSHAKE ok` precedes the first `SASL_INIT` and `TRACE`;
  (2) `TRACE` is exactly
  `sasl-header,sasl-mechanisms,sasl-init,sasl-outcome,amqp-header,amqp-open`, so
  every SASL event precedes `amqp-header` and `amqp-open`; (3) `SASL_INIT`
  mechanism is `"PLAIN"` and its decoded response equals `[0] ++ name.toUTF8 ++
  [0] ++ key.toUTF8` derived from the driver's own `IO.getEnv Auth.nameVariable`
  and `IO.getEnv Auth.keyVariable` values; (4) `connect` returns a client and
  `close` returns without error; (5) no failure output contains credential
  bytes.
- **Why:** verified TLS and SASL ordering on the connection owner lane separate
  the security layer from the AMQP connection.
- **Reachability:** `new surface`; base observation as above. The handler and
  the env-reading credential boundary are absent; the existing `Options.sasl`
  seam and private test-local handler are not an environment-credential
  boundary.
- **Mock shape:** `peer.py auth-plain` as AUTH1; reports line order including
  `CONNECTION accepted`, `HANDSHAKE ok`, `SASL_INIT`, `TRACE`, `TEARDOWN`.
- **Command (from `packages/amqp-leanin/tests/auth`):**
  ```sh
  env -u LD_LIBRARY_PATH AMQP_LEANIN_POLICY_NAME=A2-TEST-POLICY \
    AMQP_LEANIN_POLICY_KEY=A2-SYNTHETIC-KEY \
    ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-auth-contract AUTH2
  ```
- **Exit status:** 0 holds; 1 own assertion failed; 2 setup failure before
  assertion.

## AUTH3

**A challenge after the PLAIN initial response is refused with no second tuple.**

- **Actor:** compiled caller `AuthDriver.lean` (`AUTH3`), one owner-lane
  connect episode with the process-environment handler.
- **Boundary/public operations:** `AmqpLeanIn.Auth.handler`;
  `AmqpLeanIn.Client.connect e addr "localhost" opts` with `Options.sasl :=
  some Auth.handler`; typed `Client.Error`; peer wire observation.
- **Given:** the two policy variables set as in AUTH2; peer `peer.py
  auth-challenge` on the trusted fixtures; caller trusts trusted-ca, host
  `"localhost"`, `HarnessClock`. After the caller's single `sasl-init`, the peer
  sends one `sasl-challenge` carrying `A2-CHALLENGE`, then a successful
  `sasl-outcome`, and counts every later SASL frame and AMQP byte.
- **When:** caller invokes `Client.connect` once with `Options.sasl := some
  Auth.handler`; reads the peer report through `TEARDOWN`; receives no client.
- **Then:** (1) `connect` returns structurally `.error (.authentication "PLAIN"
  "challenge")`, with both strings exact, and no client; (2) the peer reports
  `CHALLENGE_SENT ` followed by the hex of `A2-CHALLENGE`, and
  `SASL_FRAMES init=1 response=0 amqp=no` (the `init=1` observation is the
  affirmative control for the same frame counter); (3) the peer reports
  `AMQP_AFTER octets=0 amqp_header=0 amqp_open=0` and `TEARDOWN eof` or
  `TEARDOWN closed`; (4) `SASL_INIT PLAIN bytes=<n>` reports only a positive
  length, never credential bytes, and no failure output embeds credential
  bytes.
- **Why:** PLAIN's whole message is its initial response; answering a challenge
  would place the credential tuple on the wire twice.
- **Reachability:** `new surface`; base observation as above. No public
  credential handler or challenge-refusal boundary exists; the only base
  handler is private and test-local, and the base engine treats a challenge as
  an ordinary frame.
- **Mock shape:** `peer.py auth-challenge`: independent stdlib TLS server and
  SASL/AMQP parser; reports `READY <port>`, `CONNECTION accepted`,
  `HANDSHAKE ok`, `SASL_INIT PLAIN bytes=<n>`, `CHALLENGE_SENT <hex>`,
  `SASL_FRAMES init=<n> response=<n> amqp=<yes|no>`,
  `AMQP_AFTER octets=<n> amqp_header=<0|1> amqp_open=<0|1>`,
  `TEARDOWN eof|closed|timeout`.
- **Command (from `packages/amqp-leanin/tests/auth`):**
  ```sh
  env -u LD_LIBRARY_PATH AMQP_LEANIN_POLICY_NAME=A2-TEST-POLICY \
    AMQP_LEANIN_POLICY_KEY=A2-SYNTHETIC-KEY \
    ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-auth-contract AUTH3
  ```
- **Exit status:** 0 holds; 1 own assertion failed; 2 setup failure before
  assertion.

## AUTH4

**All four non-ok sasl-code outcomes are typed authentication failures and never reconnect.**

- **Actor:** compiled caller `AuthDriver.lean` (`AUTH4`), four sequential
  owner-lane connect attempts in one process against one peer listener.
- **Boundary/public operations:** `AmqpLeanIn.Auth.handler`;
  `AmqpLeanIn.Client.connect e addr "localhost" opts` with `Options.sasl :=
  some Auth.handler`; typed `Client.Error`; peer accept/barrier observation.
- **Given:** the two policy variables set as in AUTH2; peer `peer.py
  auth-reject-matrix` on the trusted fixtures; caller trusts trusted-ca, host
  `"localhost"`, `HarnessClock`. The peer serves four sequential connections;
  connection row `i` (1..4) receives one `sasl-outcome` carrying code `i`: 1
  `auth`, 2 `sys`, 3 `sys-perm`, 4 `sys-temp`. The peer drains to EOF, waits on
  standard input for `CONNECT_RETURNED <row>`, then performs one nonblocking
  accept.
- **When:** for row 1..4, caller invokes `Client.connect` once with `Options.sasl
  := some Auth.handler`; captures the returned `Except Client.Error Unit`;
  writes `CONNECT_RETURNED <row>` on the peer's standard input only after the
  call returns; reads the row's reports; proceeds to the next row regardless of
  a previous row's assertion, asserting each row separately.
- **Then:** for each row with peer-reported outcome name `N` from
  `OUTCOME_SENT <name> <code>`, matching the four declared names in order:
  (1) `connect` returns structurally `.error (.authentication "PLAIN" N)`,
  both mechanism and outcome bound to the returned error and peer-reported name,
  and no client; (2) the peer reports `AMQP_AFTER octets=0 amqp_header=0
  amqp_open=0` and `TEARDOWN eof` or `TEARDOWN closed`, not timeout; (3) the
  peer reports `BARRIER ok` and `SECOND_ACCEPT none`, with `ACCEPTED <row>` as
  the affirmative first-accept control for the same accept detector; (4)
  `SASL_INIT PLAIN bytes=<n>` reports only a length and no failure output
  embeds credential bytes; all four rows are asserted and reported separately.
- **Why:** a rejected credential is a typed outcome the caller branches on, and
  the client must not reconnect behind the caller's back.
- **Reachability:** `new surface`; base observation as above. No shipped
  credential handler exposes the four typed `.authentication "PLAIN" <name>`
  outcomes; the private test-local handler maps `auth` to a fixed
  `"invalid-credentials"` string and other outcomes to transport errors.
- **Mock shape:** `peer.py auth-reject-matrix`: independent stdlib TLS server
  and SASL/AMQP parser; per row reports `ACCEPTED <i>`, `CONNECTION accepted`,
  `HANDSHAKE ok`, `SASL_INIT PLAIN bytes=<n>`, `OUTCOME_SENT <name> <code>`,
  `AMQP_AFTER octets=<n> amqp_header=<0|1> amqp_open=<0|1>`,
  `TEARDOWN eof|closed|timeout`, `BARRIER ok|invalid`,
  `SECOND_ACCEPT none|accepted`, and `REPORT index=<i> accepted=<n>
  second=<none|accepted> init=<n> response=<n> outcome=<name>` (accepted is the
  row's accepted count); no assertions.
- **Command (from `packages/amqp-leanin/tests/auth`):**
  ```sh
  env -u LD_LIBRARY_PATH AMQP_LEANIN_POLICY_NAME=A2-TEST-POLICY \
    AMQP_LEANIN_POLICY_KEY=A2-SYNTHETIC-KEY \
    ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-auth-contract AUTH4
  ```
- **Exit status:** 0 holds; 1 own assertion failed; 2 setup failure before
  assertion.

## AUTH5

**The nine-row environment matrix selects pass-through, PLAIN, or `.config` with a route and byte control.**

- **Actor:** compiled caller `AuthDriver.lean` (`AUTH5`), one process per
  environment row, each with one owner-lane connect using the
  process-environment handler plus one public `AmqpLeanIn.Channel.client`
  control connection.
- **Boundary/public operations:** `AmqpLeanIn.Auth.handler`;
  `AmqpLeanIn.Client.connect e addr "localhost" opts` with `Options.sasl :=
  some Auth.handler`; typed `Client.Error`; `AmqpLeanIn.Channel.client`,
  `Channel.write`, `Channel.close` for the control connection; peer wire
  route/byte observation.
- **Given:** one process per row with `A2_AUTH_ROW=R1`..`R9` and exactly the
  row's policy-variable state:

  | Row | `AMQP_LEANIN_POLICY_NAME` | `AMQP_LEANIN_POLICY_KEY` | Expected class |
  |---|---|---|---|
  | R1 | absent | absent | `.ok none` |
  | R2 | absent | present empty (`=`) | `.error .config` |
  | R3 | absent | `A2-SYNTHETIC-KEY` | `.error .config` |
  | R4 | present empty (`=`) | absent | `.error .config` |
  | R5 | present empty (`=`) | present empty (`=`) | `.error .config` |
  | R6 | present empty (`=`) | `A2-SYNTHETIC-KEY` | `.error .config` |
  | R7 | `A2-TEST-POLICY` | absent | `.error .config` |
  | R8 | `A2-TEST-POLICY` | present empty (`=`) | `.error .config` |
  | R9 | `A2-TEST-POLICY` | `A2-SYNTHETIC-KEY` | `.ok (some creds)` |

  Peer `peer.py auth-route` on the trusted fixtures; caller trusts trusted-ca,
  host `"localhost"`, `HarnessClock`. The peer accepts a control connection
  first and reads the fixed eight-octet AMQP header written with
  `Channel.write`; it then accepts the subject connection and decides its route
  from the first application bytes.
- **When:** driver reads `A2_AUTH_ROW`; performs the control connection
  (`Channel.client`, write the eight-octet header `AMQP\x00\x01\x00\x00`,
  `Channel.close`); reads the `CONTROL` reports; performs one `Client.connect`
  with `Options.sasl := some Auth.handler`; closes a returned client or records
  the typed error; reads the peer `SUBJECT`/`MATRIX` reports and teardown;
  asserts the row's relations.
- **Then:** (1) control: peer reports `CONTROL header=414d515000010000 ok` and
  `MATRIX control=ok`, affirming the same application-byte reader observes the
  eight header bytes on the control connection; (2) R1: `connect` returns a
  client, peer reports `SUBJECT_HANDSHAKE ok`, route `amqp`, `bytes=8`, `init=-`,
  `amqp_open=1`, no `SASL_INIT` line, and `close` succeeds; (3) R9: `connect`
  returns a client, peer reports `SUBJECT_HANDSHAKE ok`, route `sasl`,
  `SASL_INIT PLAIN <hex>` whose decoded bytes equal `[0] ++ name.toUTF8 ++ [0]
  ++ key.toUTF8` derived from the driver's own `IO.getEnv` values, mechanism
  `PLAIN`, `amqp_open=1`, bytes differing from the base64-decoded-key and
  swapped-field near misses, and `close` succeeds; (4) each R2..R8: `connect`
  returns structurally `.error .config`, peer reports `SUBJECT_HANDSHAKE ok`
  and `MATRIX control=ok route=none bytes=0 init=- amqp_open=0`, zero
  application bytes on the subject; (5) the R2..R8 zero-byte observation is
  affirmed by the same reader reporting route `amqp`/`sasl` and
  `amqp_open=1` on the control connection and on R1/R9; (6) no failure output
  embeds credential bytes; each row is asserted separately.
- **Why:** the environment is the only credential ingress, and its incomplete
  states must fail closed before any application byte rather than downgrade to
  no authentication.
- **Reachability:** `new surface`; base observation as above. The handler, the
  environment rule, and the module/namespace are absent; the base client
  exposes no shipped environment-driven no-auth/SASL route.
- **Mock shape:** `peer.py auth-route`: independent stdlib TLS server and
  SASL/AMQP parser with a counted stream on the subject; reports `READY <port>`,
  `CONTROL header=<hex> ok|mismatch`, `CONTROL closed extra=<n>`,
  `SUBJECT_CONNECTION accepted`, `SUBJECT_HANDSHAKE ok|fail`,
  `SASL_INIT PLAIN <hex>` only on the SASL route,
  `MATRIX control=<ok|mismatch> route=<amqp|sasl|none> bytes=<n> init=<hex|->
  amqp_open=<0|1>`, `TEARDOWN`; no assertions.
- **Commands (from `packages/amqp-leanin/tests/auth`, nine invocations under
  the build above):**
  ```sh
  env -u LD_LIBRARY_PATH -u AMQP_LEANIN_POLICY_NAME -u AMQP_LEANIN_POLICY_KEY A2_AUTH_ROW=R1 ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-auth-contract AUTH5
  env -u LD_LIBRARY_PATH -u AMQP_LEANIN_POLICY_NAME AMQP_LEANIN_POLICY_KEY= A2_AUTH_ROW=R2 ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-auth-contract AUTH5
  env -u LD_LIBRARY_PATH -u AMQP_LEANIN_POLICY_NAME AMQP_LEANIN_POLICY_KEY=A2-SYNTHETIC-KEY A2_AUTH_ROW=R3 ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-auth-contract AUTH5
  env -u LD_LIBRARY_PATH -u AMQP_LEANIN_POLICY_KEY AMQP_LEANIN_POLICY_NAME= A2_AUTH_ROW=R4 ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-auth-contract AUTH5
  env -u LD_LIBRARY_PATH AMQP_LEANIN_POLICY_NAME= AMQP_LEANIN_POLICY_KEY= A2_AUTH_ROW=R5 ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-auth-contract AUTH5
  env -u LD_LIBRARY_PATH AMQP_LEANIN_POLICY_NAME= AMQP_LEANIN_POLICY_KEY=A2-SYNTHETIC-KEY A2_AUTH_ROW=R6 ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-auth-contract AUTH5
  env -u LD_LIBRARY_PATH -u AMQP_LEANIN_POLICY_KEY AMQP_LEANIN_POLICY_NAME=A2-TEST-POLICY A2_AUTH_ROW=R7 ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-auth-contract AUTH5
  env -u LD_LIBRARY_PATH AMQP_LEANIN_POLICY_NAME=A2-TEST-POLICY AMQP_LEANIN_POLICY_KEY= A2_AUTH_ROW=R8 ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-auth-contract AUTH5
  env -u LD_LIBRARY_PATH AMQP_LEANIN_POLICY_NAME=A2-TEST-POLICY AMQP_LEANIN_POLICY_KEY=A2-SYNTHETIC-KEY A2_AUTH_ROW=R9 ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-auth-contract AUTH5
  ```
- **Exit status:** 0 holds for that row; 1 own assertion failed; 2 setup
  failure before assertion; all nine invocations are executed and each row's
  status is reported separately.

## AUTH6

**A verified TLS peer parses PLAIN while an untrusted-CA peer receives zero application bytes.**

- **Actor:** compiled caller `AuthDriver.lean` (`AUTH6`), two owner-lane
  connect episodes, trusted control first, untrusted second, with the
  process-environment handler.
- **Boundary/public operations:** `AmqpLeanIn.Auth.handler`;
  `AmqpLeanIn.Client.connect e addr "localhost" opts` with `Options.sasl :=
  some Auth.handler` and `caFile := some
  "../channel/fixtures/trusted-ca.pem"`; typed `Client.Error`; `Client.close`;
  peer TLS/counted-stream boundary.
- **Given:** the two policy variables set as in AUTH2; peer `peer.py
  auth-tls-gate` binds two loopback listeners and reports `READY <trusted-port>
  <untrusted-port>`: the trusted listener presents the trusted leaf/key, the
  untrusted listener presents the untrusted leaf/key; the caller trusts only
  trusted-ca, host `"localhost"`, `HarnessClock`. Both legs use the same
  counted-stream reader; the trusted leg parses the SASL exchange and the
  untrusted leg reads any decrypted application bytes through the handshake
  attempt.
- **When:** caller connects with `Options.sasl := some Auth.handler` to the
  trusted port, reads the trusted reports, closes the returned client; then
  connects with the same options to the untrusted port, reads the untrusted
  reports, and observes the returned error; no client is returned on the
  untrusted leg.
- **Then:** (1) trusted leg: `connect` returns a client; peer reports
  `TRUSTED_CONNECTION accepted`, `TRUSTED_HANDSHAKE ok`, `SASL_INIT PLAIN <hex>`
  whose decoded bytes equal `[0] ++ envName.toUTF8 ++ [0] ++ envKey.toUTF8`
  derived from the driver's own `IO.getEnv` values, and `TRUSTED_APP_BYTES <n>`
  with `n > 0`; `close` succeeds; (2) untrusted leg: `connect` returns
  structurally `.error (.transport (.tls .untrustedCa))` and no client; peer
  reports `UNVERIFIED_CONNECTION accepted`, `UNVERIFIED_HANDSHAKE ok` or `fail`,
  and `UNVERIFIED_APP_BYTES 0`, so no SASL header, `sasl-init`, AMQP header, or
  Open crossed; (3) the trusted leg is the affirmative control for the same
  counted reader; (4) no failure output embeds credential bytes or peer
  initial-response hex.
- **Why:** credentials must be bound to the environment and must not be sent
  when the client's TLS chain verification refuses the peer.
- **Reachability:** `new surface`; base observation as above. The handler and
  TLS-gated credential boundary are absent; `Client.connect` is the
  byte-pinned existing control, while no shipped PLAIN/env handler exists.
- **Mock shape:** `peer.py auth-tls-gate`: two stdlib TLS listeners with the
  fixed fixture chains and one counted-stream wrapper; reports `READY
  <trusted-port> <untrusted-port>`, `TRUSTED_CONNECTION accepted`,
  `TRUSTED_HANDSHAKE ok`, `SASL_INIT PLAIN <hex>`, `TRUSTED_APP_BYTES <n>`,
  `UNVERIFIED_CONNECTION accepted`, `UNVERIFIED_HANDSHAKE ok|fail`,
  `UNVERIFIED_APP_BYTES <n>`, `TEARDOWN eof|closed|timeout`.
- **Command (from `packages/amqp-leanin/tests/auth`):**
  ```sh
  env -u LD_LIBRARY_PATH AMQP_LEANIN_POLICY_NAME=A2-TEST-POLICY \
    AMQP_LEANIN_POLICY_KEY=A2-SYNTHETIC-KEY \
    ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-auth-contract AUTH6
  ```
- **Exit status:** 0 holds; 1 own assertion failed; 2 setup failure before
  assertion.

## AUTH7

**Redaction at the public boundary holds under affirmative controls and in captured output.**

- **Actor:** compiled caller `AuthDriver.lean` (`AUTH7`), one process with the
  sentinel environment performing in-process renderings and two owner-lane
  connects with `Auth.handler` against a redacting peer.
- **Boundary/public operations:** `AmqpLeanIn.Auth.load`, opaque `Credentials`
  and its `Repr`, `AmqpLeanIn.Auth.handler`,
  `AmqpLeanIn.Client.connect e addr "localhost" opts` with `Options.sasl :=
  some Auth.handler`; typed `Client.Error` renderings; the process's own
  stdout/stderr captured by the invoking shell; peer wire observation. No
  source-text inspection is used.
- **Given:** `AMQP_LEANIN_POLICY_NAME=A2-TEST-POLICY`,
  `AMQP_LEANIN_POLICY_KEY=A2-SENTINEL-KEY-9F3C` (synthetic sentinel key `S`);
  peer `peer.py auth-redact` on the trusted fixtures (trusted-ca, host
  `"localhost"`, `HarnessClock`), serving connection 1 with a successful outcome
  and AMQP Open and connection 2 with `sasl-outcome` code 1 (`auth`). In both
  the peer reports `SASL_INIT <n> PLAIN redacted` and never the initial-response
  bytes.
- **When:** in-process: (a) the sentinel detector is true iff the text contains
  `S`, the lowercase hex of `S` UTF-8, or the uppercase hex of `S` UTF-8;
  (b) raw-string control `hit ("prefix " ++ S ++ " suffix")`; (c) independently
  derived `Repr` control `hit (repr ([S], some S))`; (d) `Auth.load` with
  explicit lookup returning `some S` for both variables gives `.ok (some creds)`,
  and the detector is false on `repr creds`, `repr (some creds)`, and
  `repr (some (Auth.load lookup))`; (e) the detector is false on
  `repr (Auth.load (fun _ => some ""))` for the `.config` error; (f) connect
  with `Options.sasl := some Auth.handler` to connection 1 returns a client and
  closing it succeeds; connect to connection 2 returns structurally `.error
  (.authentication "PLAIN" "auth")`, no client, and the detector is false on
  `repr` of that error; (g) the driver writes only fixed labels and
  `AUTH7: pass`. After the process exits, the invoking shell captures combined
  stdout and stderr of this one invocation and applies the same detector with
  its own raw-string control.
- **Then:** (1) both in-process affirmative controls hold; (2) the detector
  finds neither sentinel text nor lowercase/uppercase UTF-8 hex in `repr
  Credentials`, `repr (some Credentials)`, `repr` of the `.ok (some creds)` load
  result, or `repr` of the `.config` and `.authentication "PLAIN" "auth"`
  errors; (3) connection 1 returns a client and connection 2 returns exactly
  `.error (.authentication "PLAIN" "auth")`, with peer `SASL_INIT ... redacted`
  lines carrying no credential bytes; (4) captured combined stdout/stderr of
  the AUTH7 invocation contains no sentinel text or lowercase/uppercase hex;
  (5) no failure output of driver or peer embeds the sentinel or its encodings.
- **Why:** a value that can carry a password must not reach a log or error
  through a derived rendering, and the affirmative controls prevent an empty
  rendering from passing by accident.
- **Reachability:** `new surface`; base observation as above.
  `AmqpLeanIn.Auth.Credentials` with its redacting `Repr`, `load`, `handler`,
  and the module/namespace are absent; no shipped public credential value or
  typed authentication error boundary exists to render.
- **Mock shape:** `peer.py auth-redact`: independent stdlib TLS server and
  SASL/AMQP parser; two sequential connections; reports `READY <port>`,
  `CONNECTION <1|2> accepted`, `HANDSHAKE <1|2> ok`,
  `SASL_INIT <1|2> PLAIN redacted`, `OUTCOME 1 ok`, `OUTCOME 2 auth`,
  `TEARDOWN <1|2> eof|closed|timeout`; never reports credential bytes and
  writes no credential bytes to stderr.
- **Invocation and parent-shell capture check (from `packages/amqp-leanin/tests/auth`):**
  ```sh
  CAP=$(mktemp /tmp/a2-auth7-capture.XXXXXX)
  env -u LD_LIBRARY_PATH AMQP_LEANIN_POLICY_NAME=A2-TEST-POLICY \
    AMQP_LEANIN_POLICY_KEY=A2-SENTINEL-KEY-9F3C \
    ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-auth-contract AUTH7 \
    >"$CAP" 2>&1
  STATUS=$?
  S='A2-SENTINEL-KEY-9F3C'
  H=$(printf '%s' "$S" | od -An -tx1 | tr -d ' \n')
  HU=$(printf '%s' "$H" | tr 'a-f' 'A-F')
  printf '%s\n' "prefix $S suffix" | grep -qF -e "$S" -e "$H" -e "$HU"
  CONTROL=$?
  grep -qF -e "$S" -e "$H" -e "$HU" "$CAP"
  FOUND=$?
  rm -f "$CAP"
  test "$STATUS" -eq 0 && test "$CONTROL" -eq 0 && test "$FOUND" -eq 1
  ```
  `CONTROL` must be 0 (the detector sees the sentinel in its raw-string
  control) and `FOUND` must be 1 (the captured output contains none of the
  three forms).
- **Exit status:** 0 holds; 1 own assertion failed; 2 setup failure before
  assertion.

## AUTH8

**Pure credential loading and PLAIN construction match the environment matrix and the RFC 4616 byte sequence.**

- **Actor:** compiled `AmqpLeanIn.Auth` caller `AuthDriver.lean` (`AUTH8`),
  in-process; no peer, no socket, no TLS.
- **Boundary/public operations:** `AmqpLeanIn.Auth.nameVariable`,
  `keyVariable`, `load : (String -> Option String) -> Except Client.Error
  (Option Credentials)`, opaque `Credentials`, `plainResponse : Credentials ->
  ByteArray`.
- **Given:** policy variables unset; fixed synthetic operands `name :=
  "A2-TEST-POLICY"` and `key := "QUJD"` (base64 text whose decoded bytes `41 42
  43` differ from the key text); no peer process.
- **When:** caller calls `load` with a lookup over nine constructed
  environments (absent is `none`, present empty is `some ""`, present non-empty
  is `some name` or `some key`), obtains each result, calls `plainResponse` for
  the both-non-empty result, and constructs expected and near-miss byte
  sequences from the same operands.
- **Then:** (1) `Auth.nameVariable == "AMQP_LEANIN_POLICY_NAME"` and
  `Auth.keyVariable == "AMQP_LEANIN_POLICY_KEY"`; (2) the same nine-row matrix
  as AUTH5: R1 structurally `.ok none`, R9 structurally `.ok (some _)`, R2..R8
  structurally `.error .config`; (3) for R9, `plainResponse creds` equals byte
  for byte `[0] ++ name.toUTF8 ++ [0] ++ key.toUTF8` derived from the same row
  operands; (4) the sequence differs from the non-empty-authzid, base64-decoded
  key, swapped-fields, and name-only near-miss candidates derived from the same
  operands, and the candidates are pairwise distinct; (5) no credential bytes
  are printed or included in failure output.
- **Why:** the environment rule and the RFC 4616 message are the pure core of
  the credential layer; pinning them with relation-bound operands separates
  them from transport behaviour.
- **Reachability:** `new surface`; base observation as above. The module and
  the public `load`, `plainResponse`, `Credentials`, `nameVariable`,
  `keyVariable` names are absent; no public pure environment rule or PLAIN
  builder exists at base.
- **Mock shape:** none; `peer.py` is not spawned for AUTH8.
- **Command (from `packages/amqp-leanin/tests/auth`):**
  ```sh
  env -u LD_LIBRARY_PATH -u AMQP_LEANIN_POLICY_NAME -u AMQP_LEANIN_POLICY_KEY \
    ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-auth-contract AUTH8
  ```
- **Exit status:** 0 holds; 1 own assertion failed; 2 setup failure before
  assertion.

## AUTH9

**The Service Bus profile handler runs the PLAIN exchange over the offered Service Bus mechanism list.**

- **Actor:** compiled `AuthDriver.lean` caller (`amqp-leanin-auth-contract
  AUTH9`), one owner-lane connect episode with the profile-parameterised
  environment handler for the Service Bus profile.
- **Boundary/public operations:** `AmqpLeanIn.Auth.handlerWith` with
  `SpecAMQP.Client.Profile.ServiceBus.serviceBus` (and the underlying
  `AmqpLeanIn.Auth.plainHandlerWith` path it invokes), supplied through
  `Options.sasl := some ...` to
  `AmqpLeanIn.Client.connect e addr "localhost" opts`; the independent loopback
  TLS peer `peer.py auth-sb-plain`; `AmqpLeanIn.Client.close`. No production
  branch on broker name is involved; mechanism selection is the Service Bus
  profile's `BrokerProfile.selectAuthentication` over the announced offer.
- **Given:** fixed synthetic process environment
  `AMQP_LEANIN_POLICY_NAME=A2-TEST-POLICY` and
  `AMQP_LEANIN_POLICY_KEY=A2-SYNTHETIC-KEY`; peer mode `auth-sb-plain` on the
  fixed loopback fixtures `../channel/fixtures/trusted-leaf.pem` /
  `trusted-leaf-key.pem`, announcing the Service Bus observed mechanism list
  `MSSBCBS`, `PLAIN`, `ANONYMOUS`, `EXTERNAL` in that order; caller trusts
  `../channel/fixtures/trusted-ca.pem`, host `"localhost"`, `HarnessClock`.
- **When:** caller connects once with
  `Options.sasl := some (AmqpLeanIn.Auth.handlerWith
  SpecAMQP.Client.Profile.ServiceBus.serviceBus)`; reads the peer report from
  `READY` through `TRACE` (including the `MECHANISMS` line); closes the
  returned client; reads through `TEARDOWN`.
- **Then:** (1) exactly one `CONNECTION accepted` after `READY`, then
  `HANDSHAKE ok` before SASL, then
  `MECHANISMS MSSBCBS,PLAIN,ANONYMOUS,EXTERNAL` exactly (the protocol's actual
  announced offer, so a peer advertising only `PLAIN` cannot pass); (2)
  `SASL_INIT` mechanism is exactly `"PLAIN"` and its decoded initial-response
  bytes equal `[0] ++ name.toUTF8 ++ [0] ++ key.toUTF8` derived from the
  driver's own `IO.getEnv AmqpLeanIn.Auth.nameVariable` and
  `IO.getEnv AmqpLeanIn.Auth.keyVariable` values, and the bytes differ from the
  non-empty-authzid, base64-decoded-key, swapped-fields and name-only
  near-misses derived from the same operands; (3) `TRACE` is exactly
  `TRACE sasl-header,sasl-mechanisms,sasl-init,sasl-outcome,amqp-header,amqp-open`;
  (4) `connect` returns a client, `close` returns without error, and peer
  teardown is `TEARDOWN eof` or `TEARDOWN closed`; (5) no failure output
  contains credential bytes.
- **Why:** the Service Bus profile's own `selectAuthentication` drives the
  PLAIN exchange over its offered mechanisms and the caller supplies no
  broker-name branch.
- **Reachability:** `new surface` at base revision
  `4cd4146548846aa8643082b6a2ff44cf002f28a9`. No pre-fix assertion red is
  manufactured and no cut is staged; the base observation below establishes
  that the profile-generic `AmqpLeanIn.Auth` boundary is absent under any
  name. The base observation was made on a fresh tree extracted with
  `git archive 4cd4146548846aa8643082b6a2ff44cf002f28a9` into a directory
  outside the repository, without adding the AUTH9 tests to that tree.

  *Absence evidence (observed base refusal for the absent name), on the
  extracted tree:*

  ```sh
  grep -n -E 'handlerWith|plainHandlerWith|BrokerProfile|ServiceBus' \
    packages/amqp-leanin/AmqpLeanIn/Auth.lean
  # exit 1, no output

  grep -n -E 'AUTH9|auth-sb-plain|SB_MECHANISMS' \
    packages/amqp-leanin/tests/auth/AuthDriver.lean \
    packages/amqp-leanin/tests/auth/peer.py \
    packages/amqp-leanin/tests/auth/auth-contract.md
  # exit 1, no output
  ```

  *Equivalent-exposure check (under another name), on the extracted tree:*

  ```sh
  grep -R -n -E 'ServiceBus|BrokerProfile|handlerWith|plainHandlerWith|handlerFor|plainHandlerFor|withProfile' \
    packages/amqp-leanin/AmqpLeanIn
  # exit 1, no output

  grep -n -E 'profile' packages/amqp-leanin/AmqpLeanIn/Auth.lean
  # exit 0, matches:
  #   33:profile, `AmqpLeanIn.Channel` for reads and writes, and the frame layer for
  #   128:private def profile : SpecAMQP.Client.Profile.RabbitMQ.Profile := {}
  #   199:      match SpecAMQP.Client.Sasl.step profile engine (.octets header.data) with
  #   225:            match SpecAMQP.Client.Sasl.step profile engine
  #   239:                  match SpecAMQP.Client.Sasl.step profile engine'
  #   249:  match SpecAMQP.Client.Sasl.step profile SpecAMQP.Client.Sasl.Engine.initial
  ```

  The only profile reference at base is the fixed file-private
  `profile : SpecAMQP.Client.Profile.RabbitMQ.Profile := {}` and its uses;
  public `plainHandler` and `handler` take no profile parameter, and
  `Client.Sasl.step`'s generic profile parameter is not exposed through any
  `AmqpLeanIn.Auth` boundary at base.

  *Detector-validity control (separate role, the same search detector on
  byte-pinned existing base surfaces), against commit `4cd4146`:*

  | Path | Blob id | `git show` SHA-256 |
  |---|---|---|
  | `packages/amqp-leanin/AmqpLeanIn/Auth.lean` | `419f2602dabcb008ab9beb3bfa98e021043f236c` | `bb173e1e691746d84afe84ba7e1c89ece8223591c201fa08f24375ccc5678e0c` |
  | `packages/amqp-leanin/tests/auth/AuthDriver.lean` | `f48652d1bbf947618a887eda19ac9488adc5aec7` | `8eee51e2f5ada78d03366c43ac116d29346b05719547fcdd072cd32f752d491f` |
  | `packages/amqp-leanin/tests/auth/peer.py` | `8f8d8138857bcbdafeac749afc95e1dbf01f5b28` | `607e85ed3fb6e17d5361f6da427c2774b66fa7bc6d3e26430e6d857aa8e22e0f` |
  | `packages/amqp-leanin/tests/auth/auth-contract.md` | `63bedc812321add652494bfac9d508de0da34be8` | `891a3804d1e3696d74a2e007fac0438e0db3f2ab9a93fb3bfec6efb86d41242e` |

  The same grep detector finds known base symbols on the extracted tree:

  ```sh
  grep -n -E 'RabbitMQ\.Profile|profile|plainHandler|handler' \
    packages/amqp-leanin/AmqpLeanIn/Auth.lean
  # exit 0, matches include:
  #   128:private def profile : SpecAMQP.Client.Profile.RabbitMQ.Profile := {}
  #   258:def plainHandler (creds : Credentials) : AmqpLeanIn.Client.SaslHandler := fun ch =>
  #   267:def handler : AmqpLeanIn.Client.SaslHandler := fun ch =>
  # plus doc/use lines 27, 28, 30, 33, 199, 225, 239, 249, 281

  grep -n -E '^## AUTH[1-8]$' \
    packages/amqp-leanin/tests/auth/auth-contract.md
  # exit 0, matches lines 172, 219, 262, 308, 362, 447, 503, 584: ## AUTH1 .. ## AUTH8

  grep -n -E 'sasl_mechanisms_body|^PLAIN = ' \
    packages/amqp-leanin/tests/auth/peer.py
  # exit 0, matches: line 99 PLAIN = "PLAIN"; line 387 def sasl_mechanisms_body();
  # and its call sites on lines 582, 611, 659, 707, 826, 937

  grep -n -E 'scenarioAUTH[1-8]|"AUTH[1-8]"' \
    packages/amqp-leanin/tests/auth/AuthDriver.lean
  # exit 0, matches scenarioAUTH1..scenarioAUTH8 at lines 495, 556, 599, 644, 742, 852,
  # 923, 1028 and dispatch strings at lines 1102..1109
  ```

  The detectors therefore find the known existing base symbols on the
  byte-pinned tree while the absence searches find no `handlerWith`,
  `plainHandlerWith`, `AUTH9`, `auth-sb-plain` or `SB_MECHANISMS` token.
- **Mock shape:** `peer.py auth-sb-plain`: independent stdlib TLS server and
  SASL/AMQP value parser over the fixed trusted loopback fixtures; sends one
  `sasl-mechanisms` frame carrying exactly `MSSBCBS`, `PLAIN`, `ANONYMOUS`,
  `EXTERNAL`; reports `READY <port>`, `CONNECTION accepted|none`,
  `HANDSHAKE ok|fail`, `MECHANISMS MSSBCBS,PLAIN,ANONYMOUS,EXTERNAL`,
  `SASL_INIT <mechanism> <initial-response-hex>`, `TRACE <events>`,
  `TEARDOWN eof|closed|timeout`; asserts nothing. Existing modes
  (`auth-plain`, `auth-challenge`, `auth-reject-matrix`, `auth-route`,
  `auth-tls-gate`, `auth-redact`), their helper functions, and
  `sasl_mechanisms_body` stay byte-identical.
- **Command (from `packages/amqp-leanin/tests/auth`):**
  ```sh
  env -u LD_LIBRARY_PATH AMQP_LEANIN_POLICY_NAME=A2-TEST-POLICY \
    AMQP_LEANIN_POLICY_KEY=A2-SYNTHETIC-KEY \
    ../../../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-auth-contract AUTH9
  ```
- **Exit status:** 0 holds; 1 own assertion failed; 2 setup failure before
  assertion.

## Limits

- The `SaslHandler` seam passes only `Channel`, so the SASL exchange has no
  injected deadline or stop control; a peer that stalls during SASL is bounded
  only by transport liveness, not by `Options.timeout`. Peer socket timeouts
  bound scenario liveness only.
- Complete SASL frame assembly buffers up to the peer's declared frame length;
  no additional product size cap is invented.
- The handler consumes the SASL exchange through the successful outcome and
  does not accept pipelined post-outcome octets in the same buffered read;
  trailing octets are refused as `.protocol` framing failures rather than
  forwarded.
- PLAIN via the RabbitMQ profile's selection is the default, and the
  profile-parameterised `plainHandlerWith`/`handlerWith` route runs the Service
  Bus profile's PLAIN path (AUTH9): no mechanism negotiation beyond "PLAIN
  offered or refused", no CBS, no re-authentication, and no storage of
  credentials beyond the handler closure.
- The carrier's sequential single-direction pump applies; a write that requires
  peer input surfaces `.transport .writeNeedsRead`.
- The key text is carried undecoded as UTF-8; no live broker or Service Bus
  smoke is part of these contracts.
