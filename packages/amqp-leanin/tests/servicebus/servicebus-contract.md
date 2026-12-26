# Service Bus off-gate live smoke contract (SB1–SB12)

**Status:** off-gate manual smoke evidence. No gated test invokes the network or
a live broker. The committed evidence is the sanitised transcript
(`servicebus-smoke-transcript.txt`), this contract document, the file SHA-256
values below and the observed queue/DLQ counts. The smoke script creates and
deletes one scratch queue and never creates a SAS policy
(`policy-created=no`); the existing root SAS policy named by `SB_POLICY` is
used with its key loaded from `SB_KEYS_FILE`.

## Invocation (placeholders only)

Runtime configuration is untracked environment only; no live value is echoed,
logged or committed:

```bash
export SB_HOST=<host>
export SB_PORT=<port>
export SB_POLICY=<policy>
export SB_QUEUE=<queue>
export SB_SUB=<subscription>
export SB_RG=<resource-group>
export SB_NS=<namespace>
export SB_KEYS_FILE=<key-store-path>

# SB_KEYS_FILE is a JSON object holding primaryKey or secondaryKey.
packages/amqp-leanin/scripts/servicebus-smoke.sh
```

The script exports `AMQP_LEANIN_POLICY_NAME`/`AMQP_LEANIN_POLICY_KEY` to the
compiled `ServiceBusSmoke` driver only. Default driver path is
`lean/.lake/amqp-leanin/build/bin/amqp-leanin-servicebus-smoke` (override
`SB_SMOKE_DRIVER`). Scratch queue: `maxDeliveryCount` 2, `lockDuration` PT1M.

Build command (worktree root, `.#leanin`, heavy-build lock):

```bash
LAKE_NO_CACHE=1 lake build
LAKE_NO_CACHE=1 lake build amqp-leanin-servicebus-smoke
```

Observed build result: `Build completed successfully (336 jobs).`, exit 0.

## Scenario shape

- **Actor:** operator running `packages/amqp-leanin/scripts/servicebus-smoke.sh`
  with untracked runtime configuration, driving the compiled
  `ServiceBusSmoke` executable against the experimental Service Bus namespace,
  with independent `az servicebus queue` observations.
- **Boundary:** public `AmqpLeanIn.Client` /
  `AmqpLeanIn.Auth.handlerWith SpecAMQP.Client.Profile.ServiceBus.serviceBus` /
  `BrokerProfile.renderAddress serviceBus` / B2 raw accessors / B3
  `rejectWithError` and `sendOutcome` against the live Service Bus AMQP 1.0
  endpoint over verified TLS (platform default trust roots, `caFile := none`,
  configured `host`, non-empty `openHostname`), plus the script's independent
  `az` calls only for scratch queue administration/counts and its
  `sanitise` detector.

### SB1

- **Outcome:** Service Bus profile handler connects with SAS policy credentials
  and a non-empty open hostname; sender target and receiver source are rendered
  queue node names; a fresh connect with `openHostname := none` is refused by
  the broker before attach. Wire mechanism selection is pinned separately by
  AUTH9; this live step proves connect/auth acceptance with the Service Bus
  profile handler.
- **Observed transcript lines:**

  ```text
  sb1.sender-target=queue-node-name
  sb1.receiver-source=queue-node-name
  sb1.connect=ok
  sb1.open-hostname=accepted
  sb1.sasl=plain-profile-selected
  sb1.addressing=accepted
  sb1.omitted-open-hostname=refused kind=transport
  SB1: pass
  ```

### SB2

- **Outcome:** message fidelity — header durable true, priority 5, ttl 60000,
  delivery-count 0, first-acquirer absent; properties message-id ulong
  1234567890123, correlation-id uuid, symbol content-type
  `application/octet-stream`, symbol content-encoding `identity`,
  creation-time, group-id `smoke-group-1`, reply-to-group-id
  `smoke-reply-group-1`; client annotation `x-smoke-client-ann` string
  `keep-fid-1`; broker annotations `x-opt-enqueued-time` timestamp,
  `x-opt-sequence-number` integral, `x-opt-locked-until` timestamp, optional
  partition-key string, delivery-annotations `x-opt-lock-token` uuid;
  application-properties `str-key`/`u32-key`/`u64-key`/`bool-key`/`i32-key`
  exact typed values; Data body exact; three non-string
  message-id/correlation-id constructor cases (ulong/uuid, uuid/binary,
  binary/ulong) preserved; accept.
- **Observed transcript lines:**

  ```text
  sb2.annotation.partition-key=present
  sb2.fidelity=preserved
  sb2.msg-id-ulong=preserved
  sb2.correlation-id-uuid=preserved
  sb2.msg-id-uuid=preserved
  sb2.correlation-id-binary=preserved
  sb2.msg-id-binary=preserved
  sb2.correlation-id-ulong=preserved
  SB2: pass
  ```

### SB3

- **Outcome:** unsettled `sendOutcome` is `.sent`; raw header delivery-count 0
  and first-acquirer absent; accept succeeds; independent count shows no active
  or dead-lettered message after the step.
- **Observed transcript lines:**

  ```text
  sb3.send-outcome=sent
  sb3.accept=ok
  sb3.delivery-count=0
  sb3.first-acquirer=absent
  SB3: pass
  ```

### SB4

- **Outcome:** release provider limit — four deliveries (initial plus three
  explicit releases) each redeliver immediately with delivery-count 0,
  first-acquirer absent, new lock token, same enqueued-time/sequence, message
  never dead-lettered despite `maxDeliveryCount` 2; accept.
- **Observed transcript lines:**

  ```text
  sb4.redelivery1.delivery-count=0
  sb4.redelivery1.first-acquirer=absent
  sb4.redelivery1.lock-token=new
  sb4.redelivery2.delivery-count=0
  sb4.redelivery2.first-acquirer=absent
  sb4.redelivery2.lock-token=new
  sb4.redelivery3.delivery-count=0
  sb4.redelivery3.first-acquirer=absent
  sb4.redelivery3.lock-token=new
  sb4.deliveries=4
  sb4.provider-limit=release-no-increment-no-max
  SB4: pass
  ```

### SB5A

- **Outcome:** explicit reject provider limit — receive with delivery-count 0
  and `rejectWithError` with fixed synthetic condition/description; no
  redelivery; independent `az` observes active 0, DLQ 1 immediately after.
- **Observed transcript lines:**

  ```text
  sb5a.reject-with-error=ok
  sb5a.redelivery=absent
  sb5.provider-limit=reject-deadletters-immediately-no-reason
  SB5A: pass
  az after-sb5-reject active=0 dlq=1
  ```

### SB5B

- **Outcome:** receive from `<queue>/$deadletterqueue`: message-id 505, symbol
  content-type/content-encoding, marker `sb5-reject`, Data body,
  `DeadLetterReason`/`DeadLetterErrorDescription` absent, rejected
  condition/description absent from all sections, `x-opt-message-state`
  present; accept; DLQ drained.
- **Observed transcript lines:**

  ```text
  sb5b.dlq-message=received
  sb5b.dead-letter-reason=absent
  sb5b.dead-letter-description=absent
  sb5b.rejected-condition=absent
  sb5b.message-state=present
  sb5b.accept=ok
  SB5B: pass
  az after-sb5-dlq-drain active=0 dlq=0
  ```

### SB6

- **Outcome:** redelivery after connection loss/lock expiry — first delivery
  delivery-count 0, first-acquirer absent, closed unsettled; after lock expiry
  reconnect receives delivery-count 1, first-acquirer absent,
  `x-opt-message-state` present, new lock token, same enqueued-time/sequence,
  accept. Polling is a liveness bound only, not an elapsed-time assertion.
- **Observed transcript lines:**

  ```text
  sb6.delivery1=count-0-unsettled-closed
  sb6.redelivery=received
  sb6.delivery2.delivery-count=1
  sb6.delivery2.lock-token=new
  sb6.delivery2.message-state=present
  sb6.accept=ok
  SB6: pass
  ```

### SB7A

- **Outcome:** lock-expiry `maxDeliveryCount` provider limit — delivery 1
  (count 0) closed, delivery 2 (count 1, new lock token, same
  enqueued-time/sequence) closed unsettled; broker dead-letters at
  maxDeliveryCount; independent `az` observes active 0, DLQ 1.
- **Observed transcript lines:**

  ```text
  sb7a.delivery1=count-0-unsettled-closed
  sb7a.delivery2=count-1-unsettled-closed
  sb7.provider-limit=lock-expiry-increments-max-delivery-deadletters
  SB7A: pass
  az after-sb7-max-delivery active=0 dlq=1
  ```

### SB7B

- **Outcome:** DLQ delivery — header delivery-count 2,
  application-properties `DeadLetterReason=MaxDeliveryCountExceeded` and
  `DeadLetterErrorDescription` present, `x-opt-message-state` present,
  message-id 707, symbol content-type/content-encoding, marker `sb7`, exact
  Data body; accept; DLQ drained.
- **Observed transcript lines:**

  ```text
  sb7b.dlq-message=received
  sb7b.header.delivery-count=2
  sb7b.dead-letter-reason=MaxDeliveryCountExceeded
  sb7b.dead-letter-description=present
  sb7b.message-state=present
  sb7b.accept=ok
  SB7B: pass
  az after-sb7-dlq-drain active=0 dlq=0
  ```

### SB8

- **Outcome:** drain and accounting — two messages sent with `.sent` outcomes,
  `drainReceiver` emitted, receiver with credit window 4 receives both tagged
  `sb8-a`/`sb8-b`, accepts both, accounting has empty
  `receivedUnsettled`/`outstanding` and settled count at least 2.
- **Observed transcript lines:**

  ```text
  sb8.send-a=sent
  sb8.send-b=sent
  sb8.drain-receiver=emitted
  sb8.received=2
  sb8.accepted=2
  sb8.accounting=settled
  sb8.provider-limit=drain-available-settled
  SB8: pass
  ```

### SB9A

- **Outcome:** refusal provider limit on a fresh connection — binary
  application-property is refused; classification failed with condition
  `amqp:link:message-size-exceeded`; no refused message enqueued.
- **Observed transcript lines:**

  ```text
  sb9a.binary-app-property.classification=failed condition=amqp:link:message-size-exceeded description=Serialization operation failed due to unsupported type System.Byte[] for key 'bin-key'.
  SB9A: pass
  az after-sb9-binary-property active=0 dlq=0
  ```

### SB9B

- **Outcome:** refusal provider limit on a fresh connection — string
  content-type is refused; classification failed with condition
  `amqp:invalid-field`; no refused message enqueued.
- **Observed transcript lines:**

  ```text
  sb9b.string-content-type.classification=failed condition=amqp:invalid-field description=The format code '0xA1' at frame buffer offset '56' is invalid or unexpected.
  SB9B: pass
  az after-sb9-string-content-type active=0 dlq=0
  ```

### SB9C

- **Outcome:** refusal provider limit on a fresh connection — string
  content-encoding is refused; classification failed with condition
  `amqp:invalid-field`; no refused message enqueued.
- **Observed transcript lines:**

  ```text
  sb9c.string-content-encoding.classification=failed condition=amqp:invalid-field description=The format code '0xA1' at frame buffer offset '82' is invalid or unexpected.
  SB9C: pass
  az after-sb9-string-content-encoding active=0 dlq=0
  ```

### SB10

- **Outcome:** script administration, independent counts and cleanup —
  scratch queue created with `maxDeliveryCount` 2 and `lockDuration` PT1M;
  interleaved `az` counts at every state boundary; EXIT trap deletes the scratch
  queue and verifies queue absent and namespace queue count 0; exits 0 only
  when all steps and cleanup succeed. No scratch SAS policy is created
  (`policy-created=no`); the existing root policy is used.
- **Observed transcript lines:**

  ```text
  queue: created max-delivery-count=2 lock-duration=PT1M
  az initial active=0 dlq=0
  az after-sb1 active=0 dlq=0
  az after-sb2 active=0 dlq=0
  az after-sb3 active=0 dlq=0
  az after-sb4 active=0 dlq=0
  az after-sb5-reject active=0 dlq=1
  az after-sb5-dlq-drain active=0 dlq=0
  az after-sb6 active=0 dlq=0
  az after-sb7-max-delivery active=0 dlq=1
  az after-sb7-dlq-drain active=0 dlq=0
  az after-sb8 active=0 dlq=0
  az after-sb9-binary-property active=0 dlq=0
  az after-sb9-string-content-type active=0 dlq=0
  az after-sb9-string-content-encoding active=0 dlq=0
  result: all-steps-passed
  cleanup: queue-show=absent queue-count=0 active-before-delete=0 dlq-before-delete=0 policy-created=no
  ```

#### Independent `az` count table

| Observation point | Active | DLQ | Expected | Result |
| --- | --- | --- | --- | --- |
| initial | 0 | 0 | active=0 dlq=0 | observed |
| after SB1 | 0 | 0 | active=0 dlq=0 | observed |
| after SB2 | 0 | 0 | active=0 dlq=0 | observed |
| after SB3 | 0 | 0 | active=0 dlq=0 | observed |
| after SB4 | 0 | 0 | active=0 dlq=0 | observed |
| after SB5A reject | 0 | 1 | active=0 dlq=1 | observed |
| after SB5B DLQ drain | 0 | 0 | active=0 dlq=0 | observed |
| after SB6 | 0 | 0 | active=0 dlq=0 | observed |
| after SB7A max-delivery | 0 | 1 | active=0 dlq=1 | observed |
| after SB7B DLQ drain | 0 | 0 | active=0 dlq=0 | observed |
| after SB8 | 0 | 0 | active=0 dlq=0 | observed |
| after SB9A binary property | 0 | 0 | active=0 dlq=0 | observed |
| after SB9B string content-type | 0 | 0 | active=0 dlq=0 | observed |
| after SB9C string content-encoding | 0 | 0 | active=0 dlq=0 | observed |
| cleanup (queue show absent) | 0 | 0 | queue-count=0 | observed |
| post-run independent `az servicebus queue list` length | — | — | namespace queue count 0 | observed 0 |

### SB11

- **Outcome:** sanitisation detector — `sanitize_and_print` replaces
  host/namespace/resource-group/subscription/policy/queue/key with placeholders
  (`<host>`, `<namespace>`, `<resource-group>`, `<subscription>`,
  `<policy>`, `<queue>`, `<key>`), first proves the detector finds the
  synthetic sentinel `SB_SMOKE_SANITISE_CONTROL_SENTINEL_7f3a9c` in its control
  line, rejects any remaining sensitive value, GUID or subscription-path
  string, prints the sanitised transcript and ends with
  `sanitise: control=present actual=absent`. The committed transcript and this
  document contain placeholders only, with no confidential identifiers or
  credentials.
- **Observed transcript lines:**

  ```text
  sanitise: control=present actual=absent
  ```

### SB12

- **Outcome:** artifact/build/offline check — the
  `amqp-leanin-servicebus-smoke` target builds with `LAKE_NO_CACHE=1` under the
  heavy-build lock; library build and existing nine targets are unchanged;
  driver/script/lakefile/contract/transcript exist at their paths; no live
  identifier or credential is in tracked files; the transcript is from the
  final driver/script/lakefile bytes (hashes below).
- **Observed:** build completed successfully (336 jobs), exit 0; the nine
  existing `lean_exe` target declarations remain at
  `packages/amqp-leanin/lakefile.lean` lines 90, 100, 111, 122, 133, 144, 155,
  166, 177; live script exit 0; transcript 121 lines with 13 step pass lines.

## Observed provider limits

| Limit | Observation |
| --- | --- |
| Explicit release | Redelivers immediately; delivery-count stays 0; first-acquirer absent; new lock token each time; message never dead-lettered despite `maxDeliveryCount` 2 (SB4, 4 deliveries; transcript `sb4.provider-limit=release-no-increment-no-max`). |
| Explicit reject | Dead-letters immediately with no `DeadLetterReason`/`DeadLetterErrorDescription` and no rejected condition/description in any section; only `x-opt-message-state` and broker annotations plus original sections/properties/data remain (SB5A/SB5B). |
| Lock expiry + maxDeliveryCount | Lock expiry increments delivery-count (0→1) and new lock token; at `maxDeliveryCount` 2 the broker dead-letters with header delivery-count 2 and application-properties `DeadLetterReason=MaxDeliveryCountExceeded`, `DeadLetterErrorDescription` present (SB7A/SB7B). |
| Binary application-property | Refused with condition `amqp:link:message-size-exceeded` and provider description `Serialization operation failed due to unsupported type System.Byte[] for key 'bin-key'.`; no message enqueued (SB9A). |
| String content-type | Refused with condition `amqp:invalid-field` and provider description `The format code '0xA1' at frame buffer offset '56' is invalid or unexpected.`; no message enqueued (SB9B). |
| String content-encoding | Refused with condition `amqp:invalid-field` and provider description `The format code '0xA1' at frame buffer offset '82' is invalid or unexpected.`; no message enqueued (SB9C). |
| Send outcome | Accepted unsettled send resolves `.sent` (SB3, SB8); refused sends classify failed with the conditions above (SB9A–SB9C). |
| Drain | `drainReceiver` drains available messages with settled/accounted deliveries (`sb8.accounting=settled`, `sb8.provider-limit=drain-available-settled`). |

## Base observation at `4cd4146548846aa8643082b6a2ff44cf002f28a9` (`new surface`)

The smoke driver, script, lakefile target, contract document and transcript are
absent under any name at the nominated base revision. No pre-fix assertion red
or staged cut is used; this three-role base observation replaces the pre-fix
run. The base tree was extracted with:

```bash
BASE=/tmp/b5-item3-base.fvYIBM
git -C <worktree> archive 4cd4146548846aa8643082b6a2ff44cf002f28a9 | tar -x -C "$BASE"
# archive exit 0, tar exit 0
```

### Absence evidence

Run on the extracted tree:

```text
test ! -e packages/amqp-leanin/tests/servicebus
  exit 0, no output
test ! -e packages/amqp-leanin/scripts/servicebus-smoke.sh
  exit 0, no output
grep -n -E 'servicebus-smoke|ServiceBusSmoke|amqp-leanin-servicebus-smoke' packages/amqp-leanin/lakefile.lean
  exit 1, no output
grep -R -n -E 'SB_HOST|SB_PORT|SB_POLICY|SB_QUEUE|SB_KEYS_FILE|SB_SMOKE_DRIVER|az servicebus|max-delivery-count|lock-duration' packages/amqp-leanin scripts tests
  exit 1, no output
```

### Equivalent-exposure check (under another name)

Run on the extracted tree:

```text
find packages/amqp-leanin/tests -maxdepth 2 -type d
  exit 0, output:
  packages/amqp-leanin/tests
  packages/amqp-leanin/tests/addressing
  packages/amqp-leanin/tests/auth
  packages/amqp-leanin/tests/channel
  packages/amqp-leanin/tests/channel/fixtures
  packages/amqp-leanin/tests/client
  packages/amqp-leanin/tests/disposition
  packages/amqp-leanin/tests/message
  packages/amqp-leanin/tests/service
  packages/amqp-leanin/tests/supervisor

grep -R -n -E 'servicebus-smoke|ServiceBusSmoke|amqp-leanin-servicebus-smoke' . --exclude-dir=.git --exclude-dir=.lake
  exit 0, output (planning metadata only):
  ./ROADMAP.md:1190:        "packages/amqp-leanin/scripts/servicebus-smoke.sh",
  ./ROADMAP.md:1381:        "packages/amqp-leanin/scripts/servicebus-smoke.sh",

grep -n 'lean_exe' packages/amqp-leanin/lakefile.lean
  exit 0, output (nine base targets, none a Service Bus smoke):
  90:lean_exe «amqp-leanin-echo» where
  100:lean_exe «amqp-leanin-channel-contract» where
  111:lean_exe «amqp-leanin-client-contract» where
  122:lean_exe «amqp-leanin-auth-contract» where
  133:lean_exe «amqp-leanin-supervisor-contract» where
  144:lean_exe «amqp-leanin-service-contract» where
  155:lean_exe «amqp-leanin-addressing-contract» where
  166:lean_exe «amqp-leanin-message-contract» where
  177:lean_exe «amqp-leanin-disposition-contract» where
```

The only whole-tree matches are two `ROADMAP.md` owned-path metadata strings;
no file, driver, script or target exists at that path or under another name
(`packages/amqp-leanin/scripts` does not exist in the base tree). Note: the
recorded decision record expected this grep to exit 1 with no output; the
observed exit 0 with these two metadata-only `ROADMAP.md` lines is recorded as
observed.

### Detector-validity control (separate role, same search detector on byte-pinned base surfaces)

Blob ids and content hashes of existing base surfaces:

| Path at `4cd4146` | Blob oid | `git show` SHA-256 |
| --- | --- | --- |
| `packages/amqp-leanin/lakefile.lean` | `b6cfa14ce9e4f6f0f56834f1b0b3ab17895a1ff2` | `be9b1b051e23acccb4c04ae11c236366c27b6ba6bef2c1275d64d3adf8f3ac47` |
| `packages/amqp-leanin/tests/auth/auth-contract.md` | `63bedc812321add652494bfac9d508de0da34be8` | `891a3804d1e3696d74a2e007fac0438e0db3f2ab9a93fb3bfec6efb86d41242e` |
| `packages/amqp-leanin/AmqpLeanIn/Auth.lean` | `419f2602dabcb008ab9beb3bfa98e021043f236c` | `bb173e1e691746d84afe84ba7e1c89ece8223591c201fa08f24375ccc5678e0c` |
| `scripts/gate.sh` | `5788586b8d85af4d14d4051c07f7aaf03694a800` | `538423c5a8c62de8f58adb7b540a94e97607d2cb4891af76507e680ac86274f7` |

Same detectors on those byte-pinned surfaces:

```text
grep -n 'lean_exe' packages/amqp-leanin/lakefile.lean
  exit 0, finds the nine existing target declarations at lines 90, 100, 111,
  122, 133, 144, 155, 166, 177 (listed above)
test -d packages/amqp-leanin/tests/auth
  exit 0, no output
test -f scripts/gate.sh
  exit 0, no output
grep -n -E '^## AUTH[1-8]$' packages/amqp-leanin/tests/auth/auth-contract.md
  exit 0, output:
  172:## AUTH1
  219:## AUTH2
  262:## AUTH3
  308:## AUTH4
  362:## AUTH5
  447:## AUTH6
  503:## AUTH7
  584:## AUTH8
```

## Final provenance

- **Recorded UTC timestamp:** `2026-12-26T09:14:11Z`
- **Worktree revision:** branch `wi/b5-firstbus`, HEAD/base
  `4cd4146548846aa8643082b6a2ff44cf002f28a9`; working tree dirty with the
  Service Bus/Auth/lakefile/library/test changes and untracked
  `packages/amqp-leanin/scripts/` and `packages/amqp-leanin/tests/servicebus/`.
  Freeze hashes recorded before and after the live run were identical.
- **Artifact SHA-256 values:**
  - `packages/amqp-leanin/tests/servicebus/ServiceBusSmoke.lean`:
    `74b6e53f0ae8eeae82b3c2d251d1652c59832c33e0f839d6eca8b5890b738c7c`
  - `packages/amqp-leanin/scripts/servicebus-smoke.sh`:
    `1253e8ebbb4baa37c1049bbd5fd220011856ecbc7f6388a4fb6e22a8110ed737`
  - `packages/amqp-leanin/lakefile.lean`:
    `1e7de1b013124192ffbc37c35113960b4f32b061191ba35e8ea170a40f558a13`
  - `packages/amqp-leanin/tests/servicebus/servicebus-smoke-transcript.txt`:
    `4b8ce7fd91a5f9436d32359a3eb14f300af07707f5d70fb3f25bb596fd65d21c`
    (121 lines)
- **Build command and exit:** under
  `/run/current-system/sw/bin/flock /tmp/maren-heavy-build.lock` in the
  `.#leanin` shell from the worktree root:
  `cd packages/amqp-leanin && LAKE_NO_CACHE=1 lake build && LAKE_NO_CACHE=1 lake build amqp-leanin-servicebus-smoke`
  — exit 0, `Build completed successfully (336 jobs).`
- **Live run command and exit:** from the worktree root, with runtime
  configuration sourced only in the invoking non-echoing shell from the
  untracked env file (`SB_HOST`, `SB_PORT`, `SB_POLICY`, `SB_QUEUE`, `SB_SUB`,
  `SB_RG`, `SB_NS`, `SB_KEYS_FILE`), `packages/amqp-leanin/scripts/servicebus-smoke.sh`
  — exit 0, stdout 121 lines (sanitised, copied verbatim to the transcript),
  stderr 0 bytes.
- **Cleanup observation:** `cleanup: queue-show=absent queue-count=0
  active-before-delete=0 dlq-before-delete=0 policy-created=no`; independent
  post-run `az servicebus queue list` count `0`. Root-policy note:
  `policy-created=no` — existing `SB_POLICY` root SAS policy used; no scratch
  SAS policy created.
- **Sanitisation:** `sanitise: control=present actual=absent`; the same
  detector finds the synthetic sentinel control and finds none of the
  sensitive environment/key values, GUID forms or subscription-path strings in
  the transcript or this document.
