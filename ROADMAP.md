# Roadmap: LeanIn client and Service Bus profile

This roadmap adds a LeanIn-backed AMQP client to the existing specification and
reference endpoint. The client is unproved runtime code: its engine layers are
evidenced by behavior contracts against the specification's in-memory peer, and
its runtime items at the loopback boundary; its core is stated and proved
separately in the formalization track. The existing endpoint, its corpus, and its
proofs remain; the client is additive.

The pure engine lives under `lean/Client/` and imports `Spec`, not the proof tree.
The LeanIn adapter lives in a separate Lake package, `packages/amqp-leanin/`, and
owns the socket, TLS, runtime, mailboxes, and service host. RabbitMQ is a local,
off-gate smoke; the external namespace is a later, off-gate smoke. Neither is part
of the gate.

The toolchain move to Lean 4.35 is the first item. The current downstream pin is
recorded as a divergence rather than an equality claim.

The aggregate gate is `scripts/gate.sh`. It runs the root contract suite, the
package build once the package exists, and the proof-integrity gate. It does not run
a live broker.

No live target identifiers or credentials are committed. Live configuration is read
from the untracked environment; captured exchanges are sanitised before they become
vectors.

```json
{
  "version": 2,
  "amendments": [
    {
      "revision": 2,
      "source": "#steering",
      "reason": "The Lean 4.35 migration required five tactic-only proof files plus the syntax-only Ref/Message change and EndpointConformance; the retired spec-manifest evidence is replaced by generated-table evidence.",
      "changes": [
        {
          "item": "T1",
          "field": "ownedPaths",
          "kind": "scope",
          "from": [
            "lean/lean-toolchain",
            "flake.nix",
            "flake.lock",
            "lean/lake-manifest.json",
            "toolchain/downstream-pins.toml",
            "tests/contracts/s0_lean_environment.sh",
            "PLAN.md"
          ],
          "to": [
            "lean/lean-toolchain",
            "flake.nix",
            "flake.lock",
            "lean/lake-manifest.json",
            "toolchain/downstream-pins.toml",
            "tests/contracts/s0_lean_environment.sh",
            "PLAN.md",
            "lean/Proofs/ValueCarrierAgreement.lean",
            "lean/Proofs/ValueLayerLaws.lean",
            "lean/Proofs/CodecFrameLaws.lean",
            "lean/Proofs/FrameConformance.lean",
            "lean/Proofs/ReadersAgree.lean",
            "lean/Ref/Message.lean",
            "lean/Proofs/EndpointConformance.lean"
          ]
        },
        {
          "item": "T1",
          "field": "evidence",
          "kind": "criterion",
          "from": [
            "s0_lean_environment.sh passes on 4.35 and records the downstream divergence",
            "the root contract suite, including s1_proof_integrity.sh, passes on the new toolchain",
            "the committed spec-manifest and generated tables are consistent with the new build"
          ],
          "to": [
            "the generated tables are consistent with the new build",
            "the root contract suite, including s1_proof_integrity.sh, passes on the new toolchain",
            "s0_lean_environment.sh passes on 4.35 and records the downstream divergence",
            "the five tactic-only proof files and the syntax-only Ref/Message change preserve statements, signatures, definitions, and axioms"
          ]
        }
      ]
    },
    {
      "revision": 3,
      "source": "#steering",
      "reason": "Correct the T1 proof-module count: four tactic-only modules and two identifier-only modules, plus the syntax-only Ref/Message change.",
      "changes": [
        {
          "item": "T1",
          "field": "evidence",
          "kind": "criterion",
          "from": [
            "the generated tables are consistent with the new build",
            "the root contract suite, including s1_proof_integrity.sh, passes on the new toolchain",
            "s0_lean_environment.sh passes on 4.35 and records the downstream divergence",
            "the five tactic-only proof files and the syntax-only Ref/Message change preserve statements, signatures, definitions, and axioms"
          ],
          "to": [
            "the generated tables are consistent with the new build",
            "the root contract suite, including s1_proof_integrity.sh, passes on the new toolchain",
            "s0_lean_environment.sh passes on 4.35 and records the downstream divergence",
            "four tactic-only proof modules (CodecFrameLaws, FrameConformance, ReadersAgree, EndpointConformance) and two identifier-only modules (ValueCarrierAgreement, ValueLayerLaws) preserve statements, signatures, definitions, and axioms; the Ref/Message change is syntax-only"
          ]
        }
      ]
    },
    {
      "revision": 4,
      "source": "#steering",
      "reason": "The 2026-12-25 LeanIn 0.34 spike (RECORD/LeanIn034Spike.md) and the reshape plan (RECORD/LeanIn034Reshape.md) replace the 0.10.1 thread-and-gate design with the owner-lane connection shape on LeanIn v0.34.0 and sc_tls v0.9.0: F1 becomes the 0.34 pin and build-scaffold slice, F2 a pinned TLS carrier over sc_tls sessions, A1 an owner-lane connection machine, S2 a supervisor over connectPinned episodes, and S1 a service host over owner-lane source machines with bounded Mpsc handler handoff. wi/s1 is retired.",
      "changes": [
        {
          "item": "F1",
          "field": "outcome",
          "kind": "criterion",
          "from": "packages/amqp-leanin resolves LeanIn at a pinned revision, builds offline on 4.35, and runs a loopback TCP echo; the root libraries import no LeanIn.",
          "to": "packages/amqp-leanin resolves LeanIn v0.34.0 and sc_tls v0.9.0 from the root flake's pinned sources, builds offline on 4.35 with precompiled modules and the leanin shell's native inputs, and runs a loopback connectPinned/PinnedConn echo; the superseded 0.10.1 modules are removed and the root libraries import no LeanIn."
        },
        {
          "item": "F1",
          "field": "ownedPaths",
          "kind": "scope",
          "from": [
            "packages/amqp-leanin/lakefile.lean",
            "packages/amqp-leanin/lake-manifest.json",
            "packages/amqp-leanin/lean-toolchain",
            "packages/amqp-leanin/AmqpLeanIn.lean",
            "packages/amqp-leanin/README.md",
            "flake.nix",
            "flake.lock"
          ],
          "to": [
            "packages/amqp-leanin/lakefile.lean",
            "packages/amqp-leanin/lake-manifest.json",
            "packages/amqp-leanin/lean-toolchain",
            "packages/amqp-leanin/AmqpLeanIn.lean",
            "packages/amqp-leanin/README.md",
            "flake.nix",
            "flake.lock",
            "scripts/gate.sh",
            "packages/amqp-leanin/AmqpLeanIn/Channel.lean",
            "packages/amqp-leanin/AmqpLeanIn/Error.lean",
            "packages/amqp-leanin/AmqpLeanIn/Client.lean",
            "packages/amqp-leanin/AmqpLeanIn/Driver.lean",
            "packages/amqp-leanin/AmqpLeanIn/Supervisor.lean",
            "packages/amqp-leanin/AmqpLeanIn/Auth.lean",
            "packages/amqp-leanin/tests/channel/driver.lean",
            "packages/amqp-leanin/tests/client/driver.lean",
            "packages/amqp-leanin/tests/auth/driver.lean",
            "packages/amqp-leanin/tests/auth/driver-post.lean",
            "packages/amqp-leanin/tests/supervisor/driver.lean"
          ]
        },
        {
          "item": "F1",
          "field": "evidence",
          "kind": "criterion",
          "from": [
            "lake build in packages/amqp-leanin resolves the pinned LeanIn offline",
            "a loopback TCP echo runs through the package",
            "rg shows no LeanIn import in lean/Spec, lean/Contracts, or lean/Proofs"
          ],
          "to": [
            "lake build in packages/amqp-leanin resolves LeanIn v0.34.0 and sc_tls v0.9.0 offline in the leanin shell",
            "a loopback connectPinned/PinnedConn echo runs through the package",
            "the superseded 0.10.1 modules are removed and rg shows no LeanIn import in lean/Spec, lean/Contracts, or lean/Proofs"
          ]
        },
        {
          "item": "F2",
          "field": "outcome",
          "kind": "criterion",
          "from": "One channel connects by host and port, verifies TLS, reads and writes whole buffers, reports typed failures, and honours deadlines and cancellation.",
          "to": "A pinned byte carrier over PinnedConn runs a sc_tls v0.9 Tls.Session/Tls.Server.Session pump on the connection owner lane: verified TLS handshakes, whole-buffer reads and writes, clean close_notify distinct from truncation, typed failures, and deadline/cancellation controls that never recall an in-flight native read."
        },
        {
          "item": "F2",
          "field": "evidence",
          "kind": "criterion",
          "from": [
            "a loopback TLS peer completes a verified exchange",
            "an untrusted CA and a hostname mismatch are refused with typed errors",
            "deadline, cancellation, close, and truncation contracts pass"
          ],
          "to": [
            "a loopback TLS peer completes a verified exchange through the session pump on the owner lane",
            "an untrusted CA and a hostname mismatch are refused with typed Tls.Error values (untrustedCa, hostnameMismatch)",
            "clean close_notify yields .eof on both ends while an abrupt transport close yields .refused .truncated and never clean EOF",
            "deadline and cancellation controls settle as typed failures without recalling an accepted native read, and post-close operations are refused with the typed closed error",
            "every session call drains takeOutput and inputEof is called once on transport EOF"
          ]
        },
        {
          "item": "A1",
          "field": "outcome",
          "kind": "criterion",
          "from": "One driver owns a connection with a reader task, one writer gate, and mailboxes, and exposes send and receive over the pure engine.",
          "to": "One connection episode runs as a Runtime.connectPinned body on the owner lane: a single in-flight native read arm, one serialized writer batching octets into sendAllAsync, the pure state, connection, session, link, transfer, disposition and settlement engines, and an owner-lane close and drain state machine; the public handle sends and receives over the pure engine."
        },
        {
          "item": "A1",
          "field": "evidence",
          "kind": "criterion",
          "from": [
            "a loopback end-to-end send and receive completes",
            "concurrent callers are serialized by one writer gate",
            "close and drain leave no unsettled work unaccounted"
          ],
          "to": [
            "a loopback end-to-end send and receive completes, with settlement and accounting through the pure engines",
            "exactly one native read is in flight and no command or per-link work cancels it (no second read is observed)",
            "concurrent callers are serialized by the single owner-lane writer; batched octets preserve order and flush at end of turn, before parking, and at the threshold",
            "close with an in-flight read returns through the owner-lane close state machine without waiting for or cancelling the read, and leaves no unsettled work unaccounted",
            "deferred settlement and the connection epoch identity are preserved; SASL is negotiated inline before the AMQP open"
          ]
        },
        {
          "item": "A2",
          "field": "outcome",
          "kind": "criterion",
          "from": "The client reads a policy name and key from the untracked environment, uses them only over verified TLS, and reports typed authentication failures without leaking the key.",
          "to": "The client reads a policy name and key from the untracked environment, authenticates inline over verified TLS on the connection owner lane, and reports typed authentication failures without leaking the key."
        },
        {
          "item": "A2",
          "field": "evidence",
          "kind": "criterion",
          "from": [
            "credential loading and PLAIN construction are pinned by contracts",
            "a rejected credential is a typed failure, not a silent reconnect",
            "redaction is tested with an affirmative control and no key appears in logs"
          ],
          "to": [
            "credential loading and PLAIN construction are pinned by contracts",
            "PLAIN authenticates inline on the owner lane over verified TLS before the AMQP open",
            "a rejected credential is a typed failure, not a silent reconnect",
            "redaction is tested with an affirmative control and no key appears in logs"
          ]
        },
        {
          "item": "S2",
          "field": "outcome",
          "kind": "criterion",
          "from": "The client reconnects with bounded backoff, re-attaches its links, and keeps the connection alive without dropping settled work.",
          "to": "The supervisor runs connectPinned connection episodes and reconnects from .done/.lost with bounded backoff on the injected harness clock, re-attaches its links under a pure on-loss policy (unsettled deliveries marked link-detached; no old delivery tag settled on a new link), and keeps the cumulative settled ledger across epochs."
        },
        {
          "item": "S2",
          "field": "evidence",
          "kind": "criterion",
          "from": [
            "a dropped loopback connection is re-established within the stated bound",
            "links are re-attached and no settled delivery is replayed",
            "supervisor-root liveness and bounded recovery (100 ms exponential backoff capped at 1 s) run on an injected harness clock"
          ],
          "to": [
            "a dropped loopback connection is re-established within the stated bound (100 ms exponential backoff capped at 1 s on an injected harness clock)",
            "links are re-attached after reconnect and no settled delivery is replayed",
            "on loss, unsettled deliveries are marked link-detached and no old delivery tag is settled on a new link",
            "the cumulative settled ledger survives connection epochs; supervisor-root liveness holds and close settles after a retained failure"
          ]
        },
        {
          "item": "S1",
          "field": "outcome",
          "kind": "criterion",
          "from": "The host serves a configured set of sources with bounded credit and concurrency, settles only after a handler returns, and drains cleanly.",
          "to": "The host serves a configured set of sources, each a born-pinned connection machine on its owner lane, with bounded handler admission tied to receiver credit and handlers on worker carriers reached through bounded Mpsc handoff with reply cells; one in-flight delivery per ordered link; handler disposition and credit intents are applied in order by the owner; drain stops credit, waits for admitted handlers under a bounded drain deadline and settles them; close settles through the owner-lane close state machine."
        },
        {
          "item": "S1",
          "field": "evidence",
          "kind": "criterion",
          "from": [
            "a multi-source loopback peers every source with bounded concurrency",
            "a handler failure releases or rejects according to policy and never accepts",
            "drain stops credit and waits for in-flight handlers to complete, then settles them; there is no product deadline or duration, and the only bound is a harness liveness watchdog, not a contract guarantee"
          ],
          "to": [
            "a multi-source loopback peers every source, each on its own owner-lane connection machine, with bounded concurrency",
            "handlers run on worker carriers through bounded Mpsc handoff with reply cells; one in-flight delivery per ordered link with parallelism across links; receiver credit is released at settlement and tied to the bounded admission queue",
            "a handler failure releases or rejects according to policy and never accepts",
            "deferred settlement decisions are preserved across the handoff",
            "drain stops credit and waits for admitted handlers under a configured drain deadline, then settles them; deadline expiry is a typed outcome, not a silent hang",
            "close completes through the owner-lane close state machine and the peer observes CLOSE_RECEIVED then P1_EOF within a liveness harness bound (no product deadline)"
          ]
        }
      ]
    },
    {
      "revision": 5,
      "source": "journal:J002",
      "reason": "F2 journal J002 raised a blocked ownership claim: each reshape slice adds modules or a target to packages/amqp-leanin and must extend the package library glob in lakefile.lean and update the package README's pins and API surface, which F1 owned alone. Share lakefile.lean and README.md across the reshape slices as an advisory shared surface.",
      "changes": [
        {
          "item": "F2",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "packages/amqp-leanin/AmqpLeanIn/Channel.lean",
            "packages/amqp-leanin/AmqpLeanIn/Error.lean",
            "packages/amqp-leanin/tests/channel"
          ],
          "to": [
            "packages/amqp-leanin/AmqpLeanIn/Channel.lean",
            "packages/amqp-leanin/AmqpLeanIn/Error.lean",
            "packages/amqp-leanin/tests/channel",
            "packages/amqp-leanin/lakefile.lean",
            "packages/amqp-leanin/README.md"
          ],
          "basis": "shared-surface"
        },
        {
          "item": "A1",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "packages/amqp-leanin/AmqpLeanIn/Client.lean",
            "packages/amqp-leanin/AmqpLeanIn/Driver.lean",
            "packages/amqp-leanin/tests/client"
          ],
          "to": [
            "packages/amqp-leanin/AmqpLeanIn/Client.lean",
            "packages/amqp-leanin/AmqpLeanIn/Driver.lean",
            "packages/amqp-leanin/tests/client",
            "packages/amqp-leanin/lakefile.lean",
            "packages/amqp-leanin/README.md"
          ],
          "basis": "shared-surface"
        },
        {
          "item": "A2",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "packages/amqp-leanin/AmqpLeanIn/Auth.lean",
            "packages/amqp-leanin/tests/auth"
          ],
          "to": [
            "packages/amqp-leanin/AmqpLeanIn/Auth.lean",
            "packages/amqp-leanin/tests/auth",
            "packages/amqp-leanin/lakefile.lean",
            "packages/amqp-leanin/README.md"
          ],
          "basis": "shared-surface"
        },
        {
          "item": "S2",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "packages/amqp-leanin/AmqpLeanIn/Supervisor.lean",
            "packages/amqp-leanin/tests/supervisor"
          ],
          "to": [
            "packages/amqp-leanin/AmqpLeanIn/Supervisor.lean",
            "packages/amqp-leanin/tests/supervisor",
            "packages/amqp-leanin/lakefile.lean",
            "packages/amqp-leanin/README.md"
          ],
          "basis": "shared-surface"
        },
        {
          "item": "S1",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "packages/amqp-leanin/AmqpLeanIn/Service.lean",
            "packages/amqp-leanin/AmqpLeanIn/Host.lean",
            "packages/amqp-leanin/tests/service"
          ],
          "to": [
            "packages/amqp-leanin/AmqpLeanIn/Service.lean",
            "packages/amqp-leanin/AmqpLeanIn/Host.lean",
            "packages/amqp-leanin/tests/service",
            "packages/amqp-leanin/lakefile.lean",
            "packages/amqp-leanin/README.md"
          ],
          "basis": "shared-surface"
        }
      ]
    },
    {
      "revision": 6,
      "source": "#proposal",
      "reason": "A1's precompiled package library imports the root Client engines, so Lake builds the Client library's shared facet; the root lakefile's Client glob also includes Client/Test/*, whose seven entry points define main and fail the shared link. A1 therefore needs a narrow edit to lean/lakefile.lean splitting Client/Test/* into their own default-target library while keeping the root build and client tests unchanged.",
      "changes": [
        {
          "item": "A1",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "packages/amqp-leanin/AmqpLeanIn/Client.lean",
            "packages/amqp-leanin/AmqpLeanIn/Driver.lean",
            "packages/amqp-leanin/tests/client",
            "packages/amqp-leanin/lakefile.lean",
            "packages/amqp-leanin/README.md"
          ],
          "to": [
            "packages/amqp-leanin/AmqpLeanIn/Client.lean",
            "packages/amqp-leanin/AmqpLeanIn/Driver.lean",
            "packages/amqp-leanin/tests/client",
            "packages/amqp-leanin/lakefile.lean",
            "packages/amqp-leanin/README.md",
            "lean/lakefile.lean"
          ],
          "basis": "shared-surface"
        }
      ]
    },
    {
      "revision": 7,
      "source": "#proposal",
      "reason": "S1 raised a design blocker: the service host's evidence needs receiver credit released at settlement (bounded admission) and a receiver drain Flow across a reconnectable connection, while the merged A1 Client/Driver grants receiver link-credit 8 once with no replenishment and the S2 Supervisor has no drainReceiver. Rather than implement a second owner-lane connection machine in Host.lean, S1 extends the existing AmqpLeanIn.Driver/Client/Supervisor body additively (configurable credit window replenished at settlement; Supervisor.drainReceiver with retained drain intent; defaults preserving the A1/S2 contracts) and builds Host on the Supervisor with prepare receiving the connected supervisor.",
      "changes": [
        {
          "item": "S1",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "packages/amqp-leanin/AmqpLeanIn/Service.lean",
            "packages/amqp-leanin/AmqpLeanIn/Host.lean",
            "packages/amqp-leanin/tests/service",
            "packages/amqp-leanin/lakefile.lean",
            "packages/amqp-leanin/README.md"
          ],
          "to": [
            "packages/amqp-leanin/AmqpLeanIn/Service.lean",
            "packages/amqp-leanin/AmqpLeanIn/Host.lean",
            "packages/amqp-leanin/tests/service",
            "packages/amqp-leanin/lakefile.lean",
            "packages/amqp-leanin/README.md",
            "packages/amqp-leanin/AmqpLeanIn/Driver.lean",
            "packages/amqp-leanin/AmqpLeanIn/Client.lean",
            "packages/amqp-leanin/AmqpLeanIn/Supervisor.lean"
          ],
          "basis": "shared-surface"
        }
      ]
    },
    {
      "revision": 8,
      "source": "#proposal",
      "reason": "B4's RabbitMQ live smoke needs a non-default Lean executable target in packages/amqp-leanin/lakefile.lean and its documentation in the package README, shared with B5 (additive entries only).",
      "changes": [
        {
          "item": "B4",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "packages/amqp-leanin/scripts/rabbitmq-smoke.sh",
            "packages/amqp-leanin/tests/rabbitmq",
            "flake.nix"
          ],
          "to": [
            "packages/amqp-leanin/scripts/rabbitmq-smoke.sh",
            "packages/amqp-leanin/tests/rabbitmq",
            "flake.nix",
            "packages/amqp-leanin/lakefile.lean",
            "packages/amqp-leanin/README.md"
          ],
          "basis": "shared-surface"
        }
      ]
    },
    {
      "revision": 9,
      "source": "#proposal",
      "reason": "The locked nixpkgs provides rabbitmq-server 4.0.9, not the spike's 4.3.1; B4 adds one dedicated additive input (nixpkgs-rabbitmq at rev 151fa4e8ddfdd8dd25d945ad94ed54a13de9f6e4) for the RabbitMQ smoke package/shell only, leaving existing inputs and closures unchanged.",
      "changes": [
        {
          "item": "B4",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "packages/amqp-leanin/scripts/rabbitmq-smoke.sh",
            "packages/amqp-leanin/tests/rabbitmq",
            "flake.nix",
            "packages/amqp-leanin/lakefile.lean",
            "packages/amqp-leanin/README.md"
          ],
          "to": [
            "packages/amqp-leanin/scripts/rabbitmq-smoke.sh",
            "packages/amqp-leanin/tests/rabbitmq",
            "flake.nix",
            "packages/amqp-leanin/lakefile.lean",
            "packages/amqp-leanin/README.md",
            "flake.lock"
          ],
          "basis": "shared-surface"
        }
      ]
    },
    {
      "revision": 10,
      "source": "#steering",
      "reason": "The publish-only consumer asks the B8 connection-string parser to accept Endpoint plus SharedAccessKeyName and SharedAccessKey while tolerating an optional EntityPath segment, refusing only incomplete or unsupported auth and redacting key and string in errors; and asks B7 to record the exact external Lake require stanza in the amqp-leanin-v0.1.0 tag release notes.",
      "changes": [
        {
          "item": "B7",
          "field": "evidence",
          "kind": "criterion",
          "from": [
            "packages/amqp-leanin/lakefile.lean requires leanin, leanin-core, sc_tls and specamqp from pinned git revisions with no relative path into lean/.lake, and the in-repository package build and loopback contracts still pass offline in the pinned shell; the aggregate gate passes",
            "the flake pins LeanIn v0.34.1, sc_tls v0.9.0 and Lean 4.35.0, the package README, root README.md and AGENTS.md record the pins, and tests/contracts/s0_lean_environment.sh checks the materialized pin",
            "an external Lake project outside the repository requires the package by git URL, subdirectory and revision, builds it, and runs the sender loopback contract green; the accepted revision is tagged amqp-leanin-v0.1.0"
          ],
          "to": [
            "packages/amqp-leanin/lakefile.lean requires leanin, leanin-core, sc_tls and specamqp from pinned git revisions with no relative path into lean/.lake, and the in-repository package build and loopback contracts still pass offline in the pinned shell; the aggregate gate passes",
            "the flake pins LeanIn v0.34.1, sc_tls v0.9.0 and Lean 4.35.0, the package README, root README.md and AGENTS.md record the pins, and tests/contracts/s0_lean_environment.sh checks the materialized pin",
            "an external Lake project outside the repository requires the package by git URL, subdirectory and revision, builds it, and runs the sender loopback contract green; the accepted revision is tagged amqp-leanin-v0.1.0 with release notes stating the exact Lake require stanza (git URL, subDir packages/amqp-leanin, rev or tag) for an external project's lakefile"
          ]
        },
        {
          "item": "B7",
          "field": "outcome",
          "kind": "criterion",
          "from": "packages/amqp-leanin resolves its dependencies through pinned git revisions rather than relative paths into lean/.lake, is pinned on LeanIn v0.34.1 with sc_tls v0.9.0 and Lean 4.35.0, and builds and runs the sender loopback contract from an external Lake project that requires it by git URL and subdirectory at a tagged revision. The in-repository gate keeps building the package offline from the pinned closure.",
          "to": "packages/amqp-leanin resolves its dependencies through pinned git revisions rather than relative paths into lean/.lake, is pinned on LeanIn v0.34.1 with sc_tls v0.9.0 and Lean 4.35.0, and builds and runs the sender loopback contract from an external Lake project that requires it by git URL and subdirectory at a tagged revision. The tag amqp-leanin-v0.1.0 carries release notes recording the exact Lake require stanza (git URL, subDir packages/amqp-leanin, revision or tag) an external project pastes into its lakefile. The in-repository gate keeps building the package offline from the pinned closure."
        },
        {
          "item": "B8",
          "field": "evidence",
          "kind": "criterion",
          "from": [
            "pure tests pin the builder output to the expected sections: properties with string message-id and symbol content-type application/json, application-properties of string and ulong values, one Data body of the UTF-8 bytes, and a round trip through encodeMessage and decodeMessage",
            "a loopback contract parses a connection string with Endpoint, SharedAccessKeyName and SharedAccessKey into credentials, runs the Service Bus profile PLAIN exchange on the loopback peer, sends the built message and resolves sendOutcome sent; malformed or incomplete strings are refused with a typed error before any byte is written, and the key never appears in Repr or error text",
            "the existing auth, message and disposition scenarios pass unchanged and the aggregate gate passes"
          ],
          "to": [
            "pure tests pin the builder output to the expected sections: properties with string message-id and symbol content-type application/json, application-properties of string and ulong values, one Data body of the UTF-8 bytes, and a round trip through encodeMessage and decodeMessage",
            "a loopback contract parses a connection string with Endpoint, SharedAccessKeyName and SharedAccessKey, including an optional EntityPath segment accepted and ignored, into credentials, runs the Service Bus profile PLAIN exchange on the loopback peer, sends the built message and resolves sendOutcome sent; a missing or empty SharedAccessKeyName or SharedAccessKey or an unsupported authentication field is refused with a typed error before any byte is written, and neither the key nor the full connection string appears in Repr or error text",
            "the existing auth, message and disposition scenarios pass unchanged and the aggregate gate passes"
          ]
        },
        {
          "item": "B8",
          "field": "outcome",
          "kind": "criterion",
          "from": "AmqpLeanIn provides a public publish message builder that produces the freeform Message for a publish-only message (string message-id, symbol content-type application/json, optional string and ulong application-properties, one UTF-8 Data body) and a connection-string parser that yields Auth.Credentials from SharedAccessKeyName and SharedAccessKey with secrets withheld from renderings and errors; both are exercised by a loopback contract and pure tests and leave the existing Message and Auth surfaces unchanged.",
          "to": "AmqpLeanIn provides a public publish message builder that produces the freeform Message for a publish-only message (string message-id, symbol content-type application/json, optional string and ulong application-properties, one UTF-8 Data body) and a connection-string parser that yields Auth.Credentials from SharedAccessKeyName and SharedAccessKey, accepting Endpoint=sb://<namespace>.servicebus.windows.net/;SharedAccessKeyName=...;SharedAccessKey=... and tolerating an optional EntityPath=... segment; it refuses only genuinely incomplete or unsupported authentication (for example a missing or empty key name or key) and withholds the key and the full connection string from renderings and errors. Both are exercised by a loopback contract and pure tests and leave the existing Message and Auth surfaces unchanged."
        }
      ]
    },
    {
      "revision": 11,
      "source": "#steering",
      "reason": "B7 verified Shape A: Lake 4.35 rebases a committed leanin-core path entry under an external dependency's directory and LeanIn v0.34.1 hardcodes its sibling core build dir, so the package requires leanin, sc_tls and specamqp (subdir lean) directly by git revision and resolves leanin-core from the pinned LeanIn checkout (in-repo via the closure-derived package-overrides.json, externally via LeanIn's own manifest); the external route contract verifies the https+subDir+tag stanza via local Git transport in fresh-update and committed-manifest build-only modes.",
      "changes": [
        {
          "item": "B7",
          "field": "evidence",
          "kind": "criterion",
          "from": [
            "packages/amqp-leanin/lakefile.lean requires leanin, leanin-core, sc_tls and specamqp from pinned git revisions with no relative path into lean/.lake, and the in-repository package build and loopback contracts still pass offline in the pinned shell; the aggregate gate passes",
            "the flake pins LeanIn v0.34.1, sc_tls v0.9.0 and Lean 4.35.0, the package README, root README.md and AGENTS.md record the pins, and tests/contracts/s0_lean_environment.sh checks the materialized pin",
            "an external Lake project outside the repository requires the package by git URL, subdirectory and revision, builds it, and runs the sender loopback contract green; the accepted revision is tagged amqp-leanin-v0.1.0 with release notes stating the exact Lake require stanza (git URL, subDir packages/amqp-leanin, rev or tag) for an external project's lakefile"
          ],
          "to": [
            "packages/amqp-leanin/lakefile.lean requires leanin, sc_tls and specamqp (subDir lean) from pinned git revisions, with mathlib and its eight inherited dependencies pinned in the manifest, and resolves leanin-core from the pinned LeanIn v0.34.1 sibling checkout (in-repo via the closure-derived .lake/package-overrides.json, externally via LeanIn's own manifest path entry), with no relative path into ../../lean/.lake; the in-repository package build and loopback contracts pass offline in the pinned shell and the aggregate gate passes",
            "the flake pins LeanIn v0.34.1, sc_tls v0.9.0 and Lean 4.35.0, the package README, root README.md and AGENTS.md record the pins, and tests/contracts/s0_lean_environment.sh checks the materialized pin",
            "an external Lake project outside the repository requires the package by its https URL, packages/amqp-leanin subdirectory and amqp-leanin-v0.1.0 tag through local Git transport with the pinned dependency closure pre-seeded, builds it in a fresh lake update plus build mode and a clean committed-manifest lake build-only mode, and runs the sender loopback contract green; the accepted revision is tagged amqp-leanin-v0.1.0 with release notes stating the exact Lake require stanza (git URL, subDir packages/amqp-leanin, rev or tag) for an external project's lakefile"
          ]
        }
      ]
    },
    {
      "revision": 12,
      "source": "#proposal",
      "reason": "B8 adds a new package contract target whose target and binary the aggregate gate's package block must check; scripts/gate.sh is the shared surface already owned by B7/P0/F1 and no item is in flight.",
      "changes": [
        {
          "item": "B8",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "packages/amqp-leanin/AmqpLeanIn/Publish.lean",
            "packages/amqp-leanin/AmqpLeanIn/Auth.lean",
            "packages/amqp-leanin/tests/publish",
            "packages/amqp-leanin/lakefile.lean",
            "packages/amqp-leanin/README.md",
            "README.md",
            "AGENTS.md"
          ],
          "to": [
            "packages/amqp-leanin/AmqpLeanIn/Publish.lean",
            "packages/amqp-leanin/AmqpLeanIn/Auth.lean",
            "packages/amqp-leanin/tests/publish",
            "packages/amqp-leanin/lakefile.lean",
            "packages/amqp-leanin/README.md",
            "README.md",
            "AGENTS.md",
            "scripts/gate.sh"
          ],
          "basis": "boundary"
        }
      ]
    }
  ],
  "collector": "dag/publish-support",
  "base": "main",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "nix develop -c bash scripts/gate.sh",
  "interfaces": [
    {
      "id": "CLIENT-STATE",
      "name": "client state, events, and effects",
      "owner": "E0",
      "surface": [
        "lean/Client/State.lean"
      ]
    },
    {
      "id": "BROKER-PROFILE",
      "name": "broker profile: address rendering, auth selection, annotations, outcomes",
      "owner": "E0",
      "surface": [
        "lean/Client/BrokerProfile.lean"
      ]
    },
    {
      "id": "MESSAGE",
      "name": "freeform AMQP message value",
      "owner": "E1",
      "surface": [
        "lean/Client/Message.lean"
      ]
    },
    {
      "id": "CHANNEL",
      "name": "LeanIn byte channel over TCP and verified TLS",
      "owner": "F2",
      "surface": [
        "packages/amqp-leanin/AmqpLeanIn/Channel.lean"
      ]
    },
    {
      "id": "ENGINE-CONN",
      "name": "connection and SASL emitters",
      "owner": "E2",
      "surface": [
        "lean/Client/Connection.lean",
        "lean/Client/Sasl.lean"
      ]
    },
    {
      "id": "ENGINE-SESSION",
      "name": "session and link emitters",
      "owner": "E3",
      "surface": [
        "lean/Client/Session.lean",
        "lean/Client/Link.lean"
      ]
    },
    {
      "id": "ENGINE-TRANSFER",
      "name": "transfer and disposition emitters",
      "owner": "E4",
      "surface": [
        "lean/Client/Transfer.lean",
        "lean/Client/Disposition.lean"
      ]
    },
    {
      "id": "SETTLEMENT",
      "name": "settlement policy and delivery outcomes",
      "owner": "E5",
      "surface": [
        "lean/Client/Settlement.lean"
      ]
    },
    {
      "id": "RABBITMQ-PROFILE",
      "name": "RabbitMQ address, auth, and outcome profile",
      "owner": "R1",
      "surface": [
        "lean/Client/Profile/RabbitMQ.lean"
      ]
    },
    {
      "id": "SERVICEBUS-PROFILE",
      "name": "Service Bus entity, annotation, and auth profile",
      "owner": "A3",
      "surface": [
        "lean/Client/Profile/ServiceBus.lean"
      ]
    },
    {
      "id": "CLIENT",
      "name": "LeanIn client driver",
      "owner": "A1",
      "surface": [
        "packages/amqp-leanin/AmqpLeanIn/Client.lean",
        "packages/amqp-leanin/AmqpLeanIn/Driver.lean"
      ]
    },
    {
      "id": "SERVICE",
      "name": "service host over a set of sources",
      "owner": "S1",
      "surface": [
        "packages/amqp-leanin/AmqpLeanIn/Service.lean",
        "packages/amqp-leanin/AmqpLeanIn/Host.lean"
      ]
    },
    {
      "id": "TRANSACTION",
      "name": "transaction engine",
      "owner": "X0",
      "surface": [
        "lean/Client/Transaction.lean"
      ]
    },
    {
      "id": "CLIENT-CORE-SPEC",
      "name": "engine interface statement",
      "owner": "C0",
      "surface": [
        "lean/Contracts/ClientCore.lean"
      ]
    },
    {
      "id": "CLIENT-SETTLEMENT-SPEC",
      "name": "settlement law statement",
      "owner": "C2",
      "surface": [
        "lean/Contracts/ClientSettlement.lean"
      ]
    }
  ],
  "settlements": [],
  "items": [
    {
      "id": "T1",
      "title": "Lean 4.35 and a matching mathlib",
      "outcome": "The specification builds and every existing gate passes on Lean 4.35 with a matching mathlib, and the downstream pin is recorded as a divergence rather than an equality claim.",
      "dependsOn": [],
      "ownedPaths": [
        "lean/lean-toolchain",
        "flake.nix",
        "flake.lock",
        "lean/lake-manifest.json",
        "toolchain/downstream-pins.toml",
        "tests/contracts/s0_lean_environment.sh",
        "PLAN.md",
        "lean/Proofs/ValueCarrierAgreement.lean",
        "lean/Proofs/ValueLayerLaws.lean",
        "lean/Proofs/CodecFrameLaws.lean",
        "lean/Proofs/FrameConformance.lean",
        "lean/Proofs/ReadersAgree.lean",
        "lean/Ref/Message.lean",
        "lean/Proofs/EndpointConformance.lean"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the generated tables are consistent with the new build",
        "the root contract suite, including s1_proof_integrity.sh, passes on the new toolchain",
        "s0_lean_environment.sh passes on 4.35 and records the downstream divergence",
        "four tactic-only proof modules (CodecFrameLaws, FrameConformance, ReadersAgree, EndpointConformance) and two identifier-only modules (ValueCarrierAgreement, ValueLayerLaws) preserve statements, signatures, definitions, and axioms; the Ref/Message change is syntax-only"
      ],
      "commit": "toolchain: move to Lean 4.35"
    },
    {
      "id": "P0",
      "title": "Retire the ownership scheme and record the aggregate gate",
      "outcome": "The repository no longer enforces the retired ownership table; scripts/gate.sh is the aggregate gate; the manifest gate is retired or re-scoped, and the proof-integrity prose matches its pattern list.",
      "dependsOn": [],
      "ownedPaths": [
        "AGENTS.md",
        "scripts/gate.sh",
        "tests/contracts/s0_spec_manifest.sh",
        "tests/contracts/s1_proof_integrity.sh"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "AGENTS.md describes path ownership through the roadmap and the selected workflow",
        "scripts/gate.sh runs the root suite and the package build when present",
        "s0_spec_manifest.sh is retired or re-scoped to immutable and generated artifacts",
        "s1_proof_integrity.sh and AGENTS.md name the same banned constructs"
      ],
      "commit": "repo: retire the ownership scheme and add the aggregate gate"
    },
    {
      "id": "F1",
      "title": "LeanIn client package skeleton",
      "outcome": "packages/amqp-leanin resolves LeanIn v0.34.0 and sc_tls v0.9.0 from the root flake's pinned sources, builds offline on 4.35 with precompiled modules and the leanin shell's native inputs, and runs a loopback connectPinned/PinnedConn echo; the superseded 0.10.1 modules are removed and the root libraries import no LeanIn.",
      "dependsOn": [
        "T1",
        "P0"
      ],
      "ownedPaths": [
        "packages/amqp-leanin/lakefile.lean",
        "packages/amqp-leanin/lake-manifest.json",
        "packages/amqp-leanin/lean-toolchain",
        "packages/amqp-leanin/AmqpLeanIn.lean",
        "packages/amqp-leanin/README.md",
        "flake.nix",
        "flake.lock",
        "scripts/gate.sh",
        "packages/amqp-leanin/AmqpLeanIn/Channel.lean",
        "packages/amqp-leanin/AmqpLeanIn/Error.lean",
        "packages/amqp-leanin/AmqpLeanIn/Client.lean",
        "packages/amqp-leanin/AmqpLeanIn/Driver.lean",
        "packages/amqp-leanin/AmqpLeanIn/Supervisor.lean",
        "packages/amqp-leanin/AmqpLeanIn/Auth.lean",
        "packages/amqp-leanin/tests/channel/driver.lean",
        "packages/amqp-leanin/tests/client/driver.lean",
        "packages/amqp-leanin/tests/auth/driver.lean",
        "packages/amqp-leanin/tests/auth/driver-post.lean",
        "packages/amqp-leanin/tests/supervisor/driver.lean"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "lake build in packages/amqp-leanin resolves LeanIn v0.34.0 and sc_tls v0.9.0 offline in the leanin shell",
        "a loopback connectPinned/PinnedConn echo runs through the package",
        "the superseded 0.10.1 modules are removed and rg shows no LeanIn import in lean/Spec, lean/Contracts, or lean/Proofs"
      ],
      "commit": "leanin: add the client package skeleton",
      "branch": "wi/f1-leanin034"
    },
    {
      "id": "E0",
      "title": "Client state, effects, and broker-profile vocabulary",
      "outcome": "The pure client state, event/effect vocabulary, and broker-profile interface are fixed and compile, with no LeanIn or IO import.",
      "dependsOn": [
        "T1",
        "P0"
      ],
      "ownedPaths": [
        "lean/Client/State.lean",
        "lean/Client/BrokerProfile.lean",
        "lean/Client/Test/Interface.lean",
        "lean/lakefile.lean"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the Client library compiles in the root package",
        "an interface contract pins the state, effect, and profile vocabulary",
        "the module imports neither LeanIn nor an IO module"
      ],
      "commit": "client: fix the state and broker-profile vocabulary"
    },
    {
      "id": "E1",
      "title": "Freeform message model",
      "outcome": "A message value covers all AMQP sections, properties, annotations, body variants, and unknown described types, and round-trips through the codec.",
      "dependsOn": [
        "T1",
        "P0"
      ],
      "ownedPaths": [
        "lean/Client/Message.lean",
        "lean/Client/Test/Message.lean"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "round-trip contracts for data, amqp-value, and amqp-sequence bodies",
        "property, application-property, annotation, and footer round-trips",
        "unknown described types and arbitrary annotation keys pass through unchanged"
      ],
      "commit": "client: add the freeform message model"
    },
    {
      "id": "F2",
      "title": "LeanIn TCP and verified TLS channel",
      "outcome": "A pinned byte carrier over PinnedConn runs a sc_tls v0.9 Tls.Session/Tls.Server.Session pump on the connection owner lane: verified TLS handshakes, whole-buffer reads and writes, clean close_notify distinct from truncation, typed failures, and deadline/cancellation controls that never recall an in-flight native read.",
      "dependsOn": [
        "F1"
      ],
      "ownedPaths": [
        "packages/amqp-leanin/AmqpLeanIn/Channel.lean",
        "packages/amqp-leanin/AmqpLeanIn/Error.lean",
        "packages/amqp-leanin/tests/channel",
        "packages/amqp-leanin/lakefile.lean",
        "packages/amqp-leanin/README.md"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "a loopback TLS peer completes a verified exchange through the session pump on the owner lane",
        "an untrusted CA and a hostname mismatch are refused with typed Tls.Error values (untrustedCa, hostnameMismatch)",
        "clean close_notify yields .eof on both ends while an abrupt transport close yields .refused .truncated and never clean EOF",
        "deadline and cancellation controls settle as typed failures without recalling an accepted native read, and post-close operations are refused with the typed closed error",
        "every session call drains takeOutput and inputEof is called once on transport EOF"
      ],
      "commit": "leanin: add the TCP and TLS channel",
      "branch": "wi/f2-leanin034"
    },
    {
      "id": "E2",
      "title": "Connection and SASL emitters",
      "outcome": "The engine emits open, close, and SASL frames, validates them against the specification, and selects PLAIN or ANONYMOUS.",
      "dependsOn": [
        "E0"
      ],
      "consumes": [
        "CLIENT-STATE"
      ],
      "ownedPaths": [
        "lean/Client/Connection.lean",
        "lean/Client/Sasl.lean",
        "lean/Client/Test/Connection.lean"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "in-process connection and SASL peers (the specification's own endpoint) accept the emitted frames",
        "illegal-state and unoffered-mechanism refusals are surfaced",
        "the emitted octets agree with Spec.Frame.writeFrame"
      ],
      "commit": "client: emit the connection and SASL layer (landed as 99dc615, 1e7e163, dc7095c, 066a5e5, 20048aa)"
    },
    {
      "id": "E3",
      "title": "Session and link emitters",
      "outcome": "The engine emits begin, attach, detach, and end, allocates handles, and refuses illegal session or link transitions.",
      "dependsOn": [
        "E0"
      ],
      "consumes": [
        "CLIENT-STATE"
      ],
      "ownedPaths": [
        "lean/Client/Session.lean",
        "lean/Client/Link.lean",
        "lean/Client/Test/Session.lean"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "loopback peers accept begin, attach, detach, and end",
        "handle reuse and unattached-handle refusals are surfaced",
        "the emitted octets agree with Spec.Frame.writeFrame"
      ],
      "commit": "client: emit sessions and links"
    },
    {
      "id": "E4",
      "title": "Transfer and disposition emitters",
      "outcome": "The engine emits transfers, continuations, aborted deliveries, and dispositions, and rejects illegal transfer or disposition input.",
      "dependsOn": [
        "E1",
        "E3"
      ],
      "consumes": [
        "MESSAGE",
        "ENGINE-SESSION"
      ],
      "ownedPaths": [
        "lean/Client/Transfer.lean",
        "lean/Client/Disposition.lean",
        "lean/Client/Test/Transfer.lean"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "transfer and continuation bytes agree with Spec.Frame.writeFrame",
        "aborted deliveries are discarded",
        "illegal delivery-tag, delivery-id, and settlement cases are refused"
      ],
      "commit": "client: emit transfers and dispositions"
    },
    {
      "id": "E5",
      "title": "Settlement policy",
      "outcome": "The settlement policy maps accept, release, reject, and modify, carries delivery count and lock metadata, and states at-least-once without claiming exactly-once.",
      "dependsOn": [
        "E4"
      ],
      "consumes": [
        "ENGINE-TRANSFER"
      ],
      "ownedPaths": [
        "lean/Client/Settlement.lean",
        "lean/Client/Test/Settlement.lean"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the settlement table is pinned by contracts for every outcome",
        "delivery count, lock token, and settle modes are observable",
        "the at-least-once statement is recorded and no exactly-once claim is made"
      ],
      "commit": "client: add the settlement policy"
    },
    {
      "id": "R1",
      "title": "RabbitMQ profile",
      "outcome": "The RabbitMQ profile renders v2 targets and sources, selects SASL PLAIN, and maps outcomes and annotations.",
      "dependsOn": [
        "E0",
        "E1"
      ],
      "consumes": [
        "CLIENT-STATE",
        "BROKER-PROFILE",
        "MESSAGE"
      ],
      "ownedPaths": [
        "lean/Client/Profile/RabbitMQ.lean",
        "lean/Client/Test/RabbitMQ.lean"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "target and source address contracts cover /queues/:queue and /exchanges/:exchange/:routing-key",
        "percent-encoding and outcome mapping are pinned",
        "no broker is required for the profile contracts"
      ],
      "commit": "client: add the RabbitMQ profile"
    },
    {
      "id": "A3",
      "title": "Service Bus profile",
      "outcome": "The Service Bus profile renders entity addresses, x-opt annotations, and the PLAIN or CBS auth selection.",
      "dependsOn": [
        "E0",
        "E1"
      ],
      "consumes": [
        "CLIENT-STATE",
        "BROKER-PROFILE",
        "MESSAGE"
      ],
      "ownedPaths": [
        "lean/Client/Profile/ServiceBus.lean",
        "lean/Client/Test/ServiceBus.lean"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "queue and topic/subscription source and target addresses are pinned",
        "scheduled-enqueue, partition-key, and enqueued-time message annotations round-trip; delivery-count is the Header uint; the lock-token is the transfer delivery-tag/management uuid, with C6 blocked on that shared carrier",
        "PLAIN and CBS selection is explicit; CBS is not exercised in v1"
      ],
      "commit": "client: add the Service Bus profile"
    },
    {
      "id": "A1",
      "title": "LeanIn client driver",
      "outcome": "One connection episode runs as a Runtime.connectPinned body on the owner lane: a single in-flight native read arm, one serialized writer batching octets into sendAllAsync, the pure state, connection, session, link, transfer, disposition and settlement engines, and an owner-lane close and drain state machine; the public handle sends and receives over the pure engine.",
      "dependsOn": [
        "F2",
        "E2",
        "E3",
        "E4",
        "E5"
      ],
      "consumes": [
        "CHANNEL",
        "ENGINE-CONN",
        "ENGINE-SESSION",
        "ENGINE-TRANSFER",
        "SETTLEMENT",
        "CLIENT-STATE"
      ],
      "ownedPaths": [
        "packages/amqp-leanin/AmqpLeanIn/Client.lean",
        "packages/amqp-leanin/AmqpLeanIn/Driver.lean",
        "packages/amqp-leanin/tests/client",
        "packages/amqp-leanin/lakefile.lean",
        "packages/amqp-leanin/README.md",
        "lean/lakefile.lean"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "a loopback end-to-end send and receive completes, with settlement and accounting through the pure engines",
        "exactly one native read is in flight and no command or per-link work cancels it (no second read is observed)",
        "concurrent callers are serialized by the single owner-lane writer; batched octets preserve order and flush at end of turn, before parking, and at the threshold",
        "close with an in-flight read returns through the owner-lane close state machine without waiting for or cancelling the read, and leaves no unsettled work unaccounted",
        "deferred settlement and the connection epoch identity are preserved; SASL is negotiated inline before the AMQP open"
      ],
      "commit": "leanin: add the client driver",
      "branch": "wi/a1-leanin034"
    },
    {
      "id": "A2",
      "title": "SASL PLAIN credential handling",
      "outcome": "The client reads a policy name and key from the untracked environment, authenticates inline over verified TLS on the connection owner lane, and reports typed authentication failures without leaking the key.",
      "dependsOn": [
        "A1",
        "E2"
      ],
      "consumes": [
        "CLIENT",
        "ENGINE-CONN"
      ],
      "ownedPaths": [
        "packages/amqp-leanin/AmqpLeanIn/Auth.lean",
        "packages/amqp-leanin/tests/auth",
        "packages/amqp-leanin/lakefile.lean",
        "packages/amqp-leanin/README.md"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "credential loading and PLAIN construction are pinned by contracts",
        "PLAIN authenticates inline on the owner lane over verified TLS before the AMQP open",
        "a rejected credential is a typed failure, not a silent reconnect",
        "redaction is tested with an affirmative control and no key appears in logs"
      ],
      "commit": "leanin: add SASL PLAIN credentials",
      "branch": "wi/a2-leanin034"
    },
    {
      "id": "S2",
      "title": "Connection supervisor",
      "outcome": "The supervisor runs connectPinned connection episodes and reconnects from .done/.lost with bounded backoff on the injected harness clock, re-attaches its links under a pure on-loss policy (unsettled deliveries marked link-detached; no old delivery tag settled on a new link), and keeps the cumulative settled ledger across epochs.",
      "dependsOn": [
        "A1",
        "A2"
      ],
      "consumes": [
        "CLIENT",
        "SETTLEMENT"
      ],
      "ownedPaths": [
        "packages/amqp-leanin/AmqpLeanIn/Supervisor.lean",
        "packages/amqp-leanin/tests/supervisor",
        "packages/amqp-leanin/lakefile.lean",
        "packages/amqp-leanin/README.md"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "a dropped loopback connection is re-established within the stated bound (100 ms exponential backoff capped at 1 s on an injected harness clock)",
        "links are re-attached after reconnect and no settled delivery is replayed",
        "on loss, unsettled deliveries are marked link-detached and no old delivery tag is settled on a new link",
        "the cumulative settled ledger survives connection epochs; supervisor-root liveness holds and close settles after a retained failure"
      ],
      "commit": "leanin: add the connection supervisor",
      "branch": "wi/s2-leanin034"
    },
    {
      "id": "S1",
      "title": "Service host over a set of sources",
      "outcome": "The host serves a configured set of sources, each a born-pinned connection machine on its owner lane, with bounded handler admission tied to receiver credit and handlers on worker carriers reached through bounded Mpsc handoff with reply cells; one in-flight delivery per ordered link; handler disposition and credit intents are applied in order by the owner; drain stops credit, waits for admitted handlers under a bounded drain deadline and settles them; close settles through the owner-lane close state machine.",
      "dependsOn": [
        "S2",
        "E5"
      ],
      "consumes": [
        "CLIENT",
        "SETTLEMENT",
        "BROKER-PROFILE"
      ],
      "ownedPaths": [
        "packages/amqp-leanin/AmqpLeanIn/Service.lean",
        "packages/amqp-leanin/AmqpLeanIn/Host.lean",
        "packages/amqp-leanin/tests/service",
        "packages/amqp-leanin/lakefile.lean",
        "packages/amqp-leanin/README.md",
        "packages/amqp-leanin/AmqpLeanIn/Driver.lean",
        "packages/amqp-leanin/AmqpLeanIn/Client.lean",
        "packages/amqp-leanin/AmqpLeanIn/Supervisor.lean"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "a multi-source loopback peers every source, each on its own owner-lane connection machine, with bounded concurrency",
        "handlers run on worker carriers through bounded Mpsc handoff with reply cells; one in-flight delivery per ordered link with parallelism across links; receiver credit is released at settlement and tied to the bounded admission queue",
        "a handler failure releases or rejects according to policy and never accepts",
        "deferred settlement decisions are preserved across the handoff",
        "drain stops credit and waits for admitted handlers under a configured drain deadline, then settles them; deadline expiry is a typed outcome, not a silent hang",
        "close completes through the owner-lane close state machine and the peer observes CLOSE_RECEIVED then P1_EOF within a liveness harness bound (no product deadline)"
      ],
      "commit": "leanin: add the service host",
      "branch": "wi/s1-leanin034"
    },
    {
      "id": "X0",
      "title": "Transaction engine",
      "outcome": "The engine declares and discharges transactions, carries a txn-id, and emits transactional state on transfers and dispositions.",
      "dependsOn": [
        "E4",
        "E5"
      ],
      "consumes": [
        "ENGINE-TRANSFER",
        "SETTLEMENT"
      ],
      "ownedPaths": [
        "lean/Client/Transaction.lean",
        "lean/Client/Test/Transaction.lean"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "declare and discharge agree with Spec.Transactions",
        "transactional state is carried on transfers and dispositions",
        "unknown, repeated, and detached transaction ids are refused"
      ],
      "commit": "client: add the transaction layer"
    },
    {
      "id": "X1",
      "title": "Transactional service handling",
      "outcome": "The service host groups sends, acknowledgements, and settlement into a transaction and commits or rolls back on handler outcome.",
      "dependsOn": [
        "S1",
        "X0"
      ],
      "consumes": [
        "SERVICE",
        "TRANSACTION",
        "SETTLEMENT"
      ],
      "ownedPaths": [
        "packages/amqp-leanin/AmqpLeanIn/Transaction.lean",
        "packages/amqp-leanin/tests/transactions/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "a handler's sends and settlement commit together",
        "a handler failure rolls the transaction back without partial settlement",
        "a lost coordinator connection is a typed failure, not a partial commit"
      ],
      "commit": "leanin: add transactional service handling"
    },
    {
      "id": "C0",
      "title": "Engine interface statement",
      "outcome": "The engine interface states that every emitted frame is admitted by the specification's outbound step, a refused step emits nothing, effects preserve order, and the state corresponds to the specification.",
      "dependsOn": [
        "E0"
      ],
      "consumes": [
        "CLIENT-STATE"
      ],
      "ownedPaths": [
        "lean/Contracts/ClientCore.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the formalization contract records Kind, Statement, Why, Witness, axioms, Module, Imports, and Depends on",
        "the interface Prop elaborates in its named module",
        "the realizability item is named and its witness is C1"
      ],
      "commit": "proof: state the client core interface"
    },
    {
      "id": "C1",
      "title": "Engine realizability",
      "outcome": "The concrete engine satisfies the C0 interface, with a kernel-checked proof, a clean axiom report, and a non-vacuous witness.",
      "dependsOn": [
        "C0",
        "E2",
        "E3",
        "E4",
        "E5"
      ],
      "consumes": [
        "CLIENT-CORE-SPEC",
        "ENGINE-CONN",
        "ENGINE-SESSION",
        "ENGINE-TRANSFER",
        "SETTLEMENT"
      ],
      "ownedPaths": [
        "lean/Proofs/ClientCoreRealizability.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the kernel accepts the delivered module and its imports",
        "the axiom report stays within the repository's allowed set",
        "the witness instantiates the interface hypotheses"
      ],
      "commit": "proof: realize the client core interface"
    },
    {
      "id": "C2",
      "title": "Settlement laws",
      "outcome": "The settlement policy's laws are stated and proved: terminal outcomes absorb, the outcome mapping is fixed, and no exactly-once claim is made.",
      "dependsOn": [
        "E1",
        "E5"
      ],
      "consumes": [
        "MESSAGE",
        "SETTLEMENT"
      ],
      "ownedPaths": [
        "lean/Contracts/ClientSettlement.lean",
        "lean/Proofs/ClientSettlement.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the formalization contract is approved before proof effort",
        "the kernel accepts the delivered module and its imports",
        "the axiom report and witness are inspected"
      ],
      "commit": "proof: state and prove the client settlement laws"
    },
    {
      "id": "V1",
      "title": "Local RabbitMQ smoke",
      "outcome": "A Lean client sends a message to a local RabbitMQ broker and a Lean receiver settles it, with an independent observation and a sanitised transcript.",
      "dependsOn": [
        "A1",
        "R1"
      ],
      "consumes": [
        "CLIENT",
        "RABBITMQ-PROFILE"
      ],
      "ownedPaths": [
        "packages/amqp-leanin/scripts/rabbitmq-smoke.sh",
        "packages/amqp-leanin/tests/rabbitmq/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "a recorded off-gate run starts a local RabbitMQ container, declares the queue, sends, receives, and settles",
        "an independent client observes the message body and properties",
        "the transcript is sanitised and contains no credentials or target identifiers"
      ],
      "commit": "leanin: add the local RabbitMQ smoke"
    },
    {
      "id": "V2",
      "title": "External namespace smoke",
      "outcome": "A Lean client sends, receives, serves a set of sources, and commits a transaction against the external namespace, with an independent observation and a sanitised transcript.",
      "dependsOn": [
        "S1",
        "A2",
        "A3",
        "X1"
      ],
      "consumes": [
        "SERVICE",
        "SERVICEBUS-PROFILE",
        "TRANSACTION"
      ],
      "ownedPaths": [
        "packages/amqp-leanin/scripts/servicebus-smoke.sh",
        "packages/amqp-leanin/tests/live/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "a recorded off-gate run reads the endpoint and credentials from the untracked environment",
        "send, receive, service over a set of sources, and a transaction are observed independently",
        "the transcript is sanitised and contains no credentials or target identifiers"
      ],
      "commit": "leanin: add the live service smoke"
    },
    {
      "id": "B1",
      "title": "Addressable links and connection host name",
      "outcome": "A connection opens with an optional configured host name and its sender and receiver links attach with optional configured terminus addresses: sender source and target, receiver source and target. Service Bus requires a non-empty open hostname and entity node names in the sender target and receiver source; RabbitMQ takes vhost:<name> in the open hostname and /queues/... or /exchanges/... targets from its profile. Every new field defaults to none and preserves the existing open and attach bytes.",
      "dependsOn": [
        "A1",
        "S1",
        "F2",
        "R1",
        "A3"
      ],
      "consumes": [
        "ENGINE-CONN",
        "ENGINE-SESSION",
        "CLIENT",
        "SERVICE",
        "CHANNEL",
        "BROKER-PROFILE",
        "RABBITMQ-PROFILE",
        "SERVICEBUS-PROFILE"
      ],
      "ownedPaths": [
        "lean/Client/Connection.lean",
        "lean/Client/Link.lean",
        "lean/Client/Test/Connection.lean",
        "lean/Client/Test/Session.lean",
        "packages/amqp-leanin/AmqpLeanIn/Driver.lean",
        "packages/amqp-leanin/AmqpLeanIn/Client.lean",
        "packages/amqp-leanin/AmqpLeanIn/Supervisor.lean",
        "packages/amqp-leanin/AmqpLeanIn/Service.lean",
        "packages/amqp-leanin/AmqpLeanIn/Host.lean",
        "packages/amqp-leanin/tests/addressing",
        "packages/amqp-leanin/lakefile.lean",
        "packages/amqp-leanin/README.md"
      ],
      "overlap": "serialize",
      "order": 1,
      "overlapNote": "Shares Driver, Client, Supervisor, Service, Host, lakefile.lean and README.md with B2 and B3; the items land serially because the same modules change.",
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the pure connection open request carries an optional hostname and the link attach request carries optional source and target terminus addresses; pure client tests pin the encodings and the unchanged default bytes",
        "a loopback peer parses the open hostname and the sender target and receiver source on a configured connection, including distinct sender target and receiver source and profile-rendered Service Bus node names and RabbitMQ /queues/... paths",
        "the driver, supervisor and host source options carry the host name and the link addresses per source with defaults preserving the existing parameters",
        "AC1-AC20, SC1-SC13 and SV1-SV13b pass on the unchanged defaults and the aggregate gate passes"
      ],
      "commit": "leanin: address links and connections",
      "branch": "wi/b1-firstbus"
    },
    {
      "id": "B2",
      "title": "Message section fidelity and raw header accessors",
      "outcome": "Client.Message preserves every section through send, receive, reattach and redelivery, and exposes raw AMQP accessors for the header facts (delivery-count, first-acquirer), standard properties, application-properties and delivery and message annotations, with present and absent distinct. No redelivered field is invented (the AMQP header has none) and no attempt-count convention is applied.",
      "dependsOn": [
        "A1",
        "E1",
        "S1"
      ],
      "consumes": [
        "MESSAGE",
        "CLIENT",
        "SERVICE"
      ],
      "ownedPaths": [
        "lean/Client/Message.lean",
        "lean/Client/Test/Message.lean",
        "packages/amqp-leanin/tests/message",
        "packages/amqp-leanin/lakefile.lean",
        "packages/amqp-leanin/README.md"
      ],
      "overlap": "serialize",
      "order": 2,
      "overlapNote": "Shares lakefile.lean and README.md with B1 and B3; the items land serially because the package targets and API docs change.",
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "Client.Message exposes descriptor-resolving raw accessors for header delivery-count and first-acquirer, standard properties, application-properties, delivery annotations and message annotations; present and absent are distinct and decoded value types are preserved",
        "a loopback contract sends standard properties with symbol content-type and content-encoding, application-properties of string, uint, ulong, long, boolean and binary values and one Data body, receives the message unchanged, and observes the broker-provided header delivery-count and first-acquirer raw values across release or reattach without normalization",
        "the existing AC, SC and SV wire pins stay unchanged and the aggregate gate passes"
      ],
      "commit": "leanin: add message section accessors",
      "branch": "wi/b2-firstbus"
    },
    {
      "id": "B3",
      "title": "Rejected-with-error, handler disposition, and send outcome",
      "outcome": "A rejected outcome can carry an AMQP error (condition symbol and description) through settlement, disposition, client and supervisor. The host handler returns the delivery disposition (accept, release, or reject with condition and description) instead of a host success or failure policy; a handler or worker fault leaves the delivery unsettled or released, never accepted and never auto-rejected. A send reports sent, failed, or unknown. Existing no-error accept, release and reject and the delivery-number send stay for the existing contracts.",
      "dependsOn": [
        "A1",
        "S1",
        "E5"
      ],
      "consumes": [
        "SETTLEMENT",
        "CLIENT",
        "SERVICE",
        "MESSAGE"
      ],
      "ownedPaths": [
        "lean/Client/Settlement.lean",
        "lean/Client/Disposition.lean",
        "lean/Client/Test/Settlement.lean",
        "lean/Client/Test/Transfer.lean",
        "packages/amqp-leanin/AmqpLeanIn/Driver.lean",
        "packages/amqp-leanin/AmqpLeanIn/Client.lean",
        "packages/amqp-leanin/AmqpLeanIn/Supervisor.lean",
        "packages/amqp-leanin/AmqpLeanIn/Service.lean",
        "packages/amqp-leanin/AmqpLeanIn/Host.lean",
        "packages/amqp-leanin/tests/disposition",
        "packages/amqp-leanin/tests/service",
        "packages/amqp-leanin/lakefile.lean",
        "packages/amqp-leanin/README.md"
      ],
      "overlap": "serialize",
      "order": 3,
      "overlapNote": "Shares Driver, Client, Supervisor, Service, Host, lakefile.lean and README.md with B1 and B2; the items land serially because the same modules change.",
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the settlement and disposition layers emit a rejected outcome carrying an error (condition symbol, description string); the existing reject without error emits the same bytes as before",
        "a loopback contract observes the rejected error condition and description at the peer; the handler's accept, release and reject(condition, description) decisions produce the matching dispositions; a handler fault or lost worker leaves the delivery unsettled or released and never accepted or rejected",
        "a send reports sent on an accepted disposition of an unsettled transfer, failed on a rejected disposition or link error, and unknown when the connection is lost before a disposition; no FailureDisposition policy remains in Service or Host",
        "the service scenarios are re-pinned for the handler-returned disposition; SV1-SV13b, SC1-SC13, AC1-AC20 and the aggregate gate pass"
      ],
      "commit": "leanin: add rejection errors and send outcomes",
      "branch": "wi/b3-firstbus"
    },
    {
      "id": "B4",
      "title": "RabbitMQ live smoke",
      "outcome": "A recorded off-gate run against a local RabbitMQ from the pinned nixpkgs proves the generic mechanism over AMQP 1.0: vhost in the open hostname, /queues addressing, property and section fidelity, raw delivery-count and first-acquirer, accept, release and reject(condition, description) including the broker's dead-letter policy, redelivery after detach or connection loss, drain, and send outcome, confirmed by an independent observation.",
      "dependsOn": [
        "B1",
        "B2",
        "B3",
        "R1"
      ],
      "consumes": [
        "CLIENT",
        "SERVICE",
        "RABBITMQ-PROFILE"
      ],
      "ownedPaths": [
        "packages/amqp-leanin/scripts/rabbitmq-smoke.sh",
        "packages/amqp-leanin/tests/rabbitmq",
        "flake.nix",
        "packages/amqp-leanin/lakefile.lean",
        "packages/amqp-leanin/README.md",
        "flake.lock"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "a recorded off-gate run starts a local RabbitMQ 4.3.1 from the pinned nixpkgs with a TLS listener, declares a queue with its dead-letter exchange and queue, and exercises vhost hostname, /queues addressing, property and section preservation, raw delivery-count and first-acquirer, accept, release, reject(condition, description) into the dead-letter queue, and redelivery after detach or connection loss",
        "an independent observation confirms the queue and dead-letter queue state and the message body and properties; the sanitised transcript contains no credentials or target identifiers",
        "the smoke records that RabbitMQ's dead-letter x-death reason is the broker's rejected and does not carry the error description, and that receiver settle mode second is refused"
      ],
      "commit": "leanin: add the RabbitMQ live smoke",
      "branch": "wi/b4-firstbus"
    },
    {
      "id": "B5",
      "title": "Service Bus profile auth wiring and live smoke",
      "outcome": "The Service Bus profile selects SASL PLAIN when it is offered, and the authentication layer runs its PLAIN path with that profile as it does for RabbitMQ. A recorded off-gate run against an empty experimental Service Bus namespace proves the generic mechanism over AMQP 1.0: SASL PLAIN with a SAS policy, the required open hostname, entity node-name source and target addressing, property and section fidelity, raw delivery-count and first-acquirer, accept, release and reject(condition, description) with the broker's dead-letter behaviour and lock-expiry delivery count, redelivery after loss, drain, and send outcome, confirmed by an independent observation.",
      "dependsOn": [
        "B1",
        "B2",
        "B3",
        "A3"
      ],
      "consumes": [
        "SERVICEBUS-PROFILE",
        "CLIENT",
        "CHANNEL",
        "SERVICE"
      ],
      "ownedPaths": [
        "lean/Client/Profile/ServiceBus.lean",
        "lean/Client/Test/ServiceBus.lean",
        "packages/amqp-leanin/AmqpLeanIn/Auth.lean",
        "packages/amqp-leanin/tests/auth",
        "packages/amqp-leanin/tests/servicebus",
        "packages/amqp-leanin/scripts/servicebus-smoke.sh",
        "packages/amqp-leanin/lakefile.lean",
        "packages/amqp-leanin/README.md"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "Service Bus profile tests pin selectAuthentication choosing PLAIN when offered and none otherwise; the authentication layer runs its PLAIN path for the Service Bus profile",
        "a recorded off-gate run reads the namespace, entity and credentials only from untracked environment, creates and deletes a scratch queue, and exercises open hostname, entity addressing, section and property preservation, raw delivery-count and first-acquirer, accept, release, reject(condition, description), lock-expiry redelivery and send outcome",
        "an independent observation (queue and dead-letter counts) confirms the broker state; the sanitised transcript contains no namespace, resource-group, subscription, or credential strings",
        "the run records the provider limits: explicit release does not increment delivery-count or reach maxDeliveryCount; lock expiry increments delivery-count and dead-letters at maxDeliveryCount with DeadLetterReason in application-properties; explicit reject dead-letters with no dead-letter reason or description; binary application-properties and string content-type or content-encoding are refused"
      ],
      "commit": "leanin: wire the Service Bus profile and live smoke",
      "branch": "wi/b5-firstbus"
    },
    {
      "id": "B6",
      "title": "Sender-only connection without receiver attach or credit",
      "outcome": "A client, supervisor or host connection can be sender-only: it emits no receiver link attach and grants no receiver credit, while the existing default still attaches both links and grants the receiver credit. A publish-only Service Bus caller opens with a non-empty host name, a sender target entity node name and SASL PLAIN, sends a message carrying a string message-id, symbol content-type application/json, primitive application-properties and one UTF-8 Data body on the sender link only, and resolves sendOutcome as sent; the loopback peer observes no receiver attach or credit and the existing contracts stay green.",
      "dependsOn": [
        "B1",
        "B2",
        "B3",
        "B5"
      ],
      "consumes": [
        "CLIENT",
        "SERVICE",
        "MESSAGE",
        "SERVICEBUS-PROFILE"
      ],
      "ownedPaths": [
        "packages/amqp-leanin/AmqpLeanIn/Driver.lean",
        "packages/amqp-leanin/AmqpLeanIn/Client.lean",
        "packages/amqp-leanin/AmqpLeanIn/Supervisor.lean",
        "packages/amqp-leanin/AmqpLeanIn/Service.lean",
        "packages/amqp-leanin/AmqpLeanIn/Host.lean",
        "packages/amqp-leanin/tests/sender",
        "packages/amqp-leanin/lakefile.lean",
        "packages/amqp-leanin/README.md",
        "README.md",
        "AGENTS.md"
      ],
      "overlap": "serialize",
      "order": 4,
      "overlapNote": "Shares packages/amqp-leanin/lakefile.lean, packages/amqp-leanin/README.md, README.md and AGENTS.md with B7 and B8; the target list, contract inventory and public API documentation are one construct, so the items land serially in order.",
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "a loopback contract shows a sender-only connection to the Service Bus profile emits the open, the sender attach and the transfer but no receiver link attach and no receiver credit grant, and sendOutcome resolves sent on an accepted disposition for a message with string message-id, symbol content-type application/json, primitive application-properties and one UTF-8 Data body",
        "a sender-only Supervisor connection reattaches and resolves sendOutcome without attaching a receiver link; the default options still attach both links and grant the receiver credit as before",
        "the existing client, supervisor, service, disposition, message, addressing, auth and channel contract scenarios pass unchanged and the aggregate gate passes"
      ],
      "commit": "leanin: allow a sender-only connection",
      "branch": "wi/b6-sender-only"
    },
    {
      "id": "B7",
      "title": "Packaged Lake dependency and LeanIn v0.34.1",
      "outcome": "packages/amqp-leanin resolves its dependencies through pinned git revisions rather than relative paths into lean/.lake, is pinned on LeanIn v0.34.1 with sc_tls v0.9.0 and Lean 4.35.0, and builds and runs the sender loopback contract from an external Lake project that requires it by git URL and subdirectory at a tagged revision. The tag amqp-leanin-v0.1.0 carries release notes recording the exact Lake require stanza (git URL, subDir packages/amqp-leanin, revision or tag) an external project pastes into its lakefile. The in-repository gate keeps building the package offline from the pinned closure.",
      "dependsOn": [
        "B6"
      ],
      "consumes": [
        "CLIENT",
        "SERVICE",
        "SERVICEBUS-PROFILE"
      ],
      "ownedPaths": [
        "flake.nix",
        "flake.lock",
        "packages/amqp-leanin/lakefile.lean",
        "packages/amqp-leanin/lake-manifest.json",
        "packages/amqp-leanin/README.md",
        "README.md",
        "AGENTS.md",
        "scripts/gate.sh",
        "tests/contracts/s0_lean_environment.sh"
      ],
      "overlap": "serialize",
      "order": 5,
      "overlapNote": "Shares flake.nix, flake.lock, packages/amqp-leanin/lakefile.lean and lake-manifest.json, packages/amqp-leanin/README.md, README.md and AGENTS.md with earlier and concurrent items; the dependency pins and the Lake manifest are one construct and must land serially, so the items land in order.",
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "packages/amqp-leanin/lakefile.lean requires leanin, sc_tls and specamqp (subDir lean) from pinned git revisions, with mathlib and its eight inherited dependencies pinned in the manifest, and resolves leanin-core from the pinned LeanIn v0.34.1 sibling checkout (in-repo via the closure-derived .lake/package-overrides.json, externally via LeanIn's own manifest path entry), with no relative path into ../../lean/.lake; the in-repository package build and loopback contracts pass offline in the pinned shell and the aggregate gate passes",
        "the flake pins LeanIn v0.34.1, sc_tls v0.9.0 and Lean 4.35.0, the package README, root README.md and AGENTS.md record the pins, and tests/contracts/s0_lean_environment.sh checks the materialized pin",
        "an external Lake project outside the repository requires the package by its https URL, packages/amqp-leanin subdirectory and amqp-leanin-v0.1.0 tag through local Git transport with the pinned dependency closure pre-seeded, builds it in a fresh lake update plus build mode and a clean committed-manifest lake build-only mode, and runs the sender loopback contract green; the accepted revision is tagged amqp-leanin-v0.1.0 with release notes stating the exact Lake require stanza (git URL, subDir packages/amqp-leanin, rev or tag) for an external project's lakefile"
      ],
      "commit": "leanin: package the adapter as a pinned dependency",
      "branch": "wi/b7-packaging"
    },
    {
      "id": "B8",
      "title": "Publish message builder and connection-string PLAIN credentials",
      "outcome": "AmqpLeanIn provides a public publish message builder that produces the freeform Message for a publish-only message (string message-id, symbol content-type application/json, optional string and ulong application-properties, one UTF-8 Data body) and a connection-string parser that yields Auth.Credentials from SharedAccessKeyName and SharedAccessKey, accepting Endpoint=sb://<namespace>.servicebus.windows.net/;SharedAccessKeyName=...;SharedAccessKey=... and tolerating an optional EntityPath=... segment; it refuses only genuinely incomplete or unsupported authentication (for example a missing or empty key name or key) and withholds the key and the full connection string from renderings and errors. Both are exercised by a loopback contract and pure tests and leave the existing Message and Auth surfaces unchanged.",
      "dependsOn": [
        "B2",
        "B5"
      ],
      "consumes": [
        "MESSAGE",
        "CLIENT",
        "SERVICEBUS-PROFILE"
      ],
      "ownedPaths": [
        "packages/amqp-leanin/AmqpLeanIn/Publish.lean",
        "packages/amqp-leanin/AmqpLeanIn/Auth.lean",
        "packages/amqp-leanin/tests/publish",
        "packages/amqp-leanin/lakefile.lean",
        "packages/amqp-leanin/README.md",
        "README.md",
        "AGENTS.md",
        "scripts/gate.sh"
      ],
      "overlap": "serialize",
      "order": 6,
      "overlapNote": "Shares packages/amqp-leanin/lakefile.lean, packages/amqp-leanin/README.md, README.md and AGENTS.md with B6 and B7, and AmqpLeanIn/Auth.lean with the landed B5; the target list, contract inventory and documentation are one construct, so the items land serially in order.",
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "pure tests pin the builder output to the expected sections: properties with string message-id and symbol content-type application/json, application-properties of string and ulong values, one Data body of the UTF-8 bytes, and a round trip through encodeMessage and decodeMessage",
        "a loopback contract parses a connection string with Endpoint, SharedAccessKeyName and SharedAccessKey, including an optional EntityPath segment accepted and ignored, into credentials, runs the Service Bus profile PLAIN exchange on the loopback peer, sends the built message and resolves sendOutcome sent; a missing or empty SharedAccessKeyName or SharedAccessKey or an unsupported authentication field is refused with a typed error before any byte is written, and neither the key nor the full connection string appears in Repr or error text",
        "the existing auth, message and disposition scenarios pass unchanged and the aggregate gate passes"
      ],
      "commit": "leanin: add publish message and credential helpers",
      "branch": "wi/b8-helpers"
    }
  ]
}
```

## First-bus DAG (2026-12-26)

The reshape landed on main at `ef3b7a9`. The next DAG, `dag/first-bus` over base `main`, adds the
generic AMQP mechanisms a downstream workflow bus adapter needs. The split agreed with the
`sc-workflow-lean` session is mechanism over policy: SpecAMQP provides named queue addressing and
connection host name or vhost (B1), freeform message section fidelity and raw header accessors (B2),
rejected-with-error plus handler-chosen disposition and send outcome (B3), and provider verification
on RabbitMQ (B4) and Service Bus (B5). Workflow policy stays in the downstream adapter: envelope
schema, `attempts = delivery-count + 1`, settle-intent mapping, operator-visible reject-reason
reporting, queue topology, broker dead-letter policy, and deadline scans.

A deep spike on 2026-12-26 (`RECORD/FirstBusSpike.md`) probed both providers at the wire level and
recorded the requirements and provider limits: Service Bus requires SASL PLAIN with a SAS policy, a
non-empty open hostname and entity node names on sender target and receiver source; RabbitMQ takes
`vhost:<name>` in the open hostname and `/queues/...` targets, and refuses receiver settle mode
second. Neither provider stores a rejected error condition or description in its dead-letter queue;
Service Bus release does not increment `delivery-count` (lock expiry does and dead-letters at
maxDeliveryCount with `DeadLetterReason` in application-properties); the AMQP header carries
`delivery-count` and `first-acquirer`, and no `redelivered` field. Every new API field defaults to
none or additive paths so the existing AC, SC and SV contracts stay valid, except the service
handler disposition re-pin in B3.

## Publish-only consumer support DAG (2026-12-27)

A publish-only accounting sink asked for a native Lean sender on `amqp-leanin` in place of a
Service Bus SDK sidecar. It publishes one message per send with `sendOutcome` awaited, retries
`unknown` with the same message-id under Service Bus duplicate detection, and needs no receive,
transactions, or CBS/managed identity. Three items, `dag/publish-support` over base `main`, close
what that consumer needs, in order:

- **B6 Sender-only connection without receiver attach or credit** is the blocker. Every connection
  currently attaches a receiver link and grants receiver credit (default 8, auto-accept), which on
  a queue with a real consumer would consume messages. B6 adds a sender-only mode (no receiver
  attach, no credit) on client, supervisor and host with the default unchanged, proven by a
  loopback contract.
- **B7 Packaged Lake dependency and LeanIn v0.34.1** replaces the package's relative path requires
  into `lean/.lake` with pinned git revisions, tags a consumable revision, builds the package from
  an external Lake project, and moves the pin to LeanIn v0.34.1 for parity with the consumer's Lean
  4.35.0 / LeanIn v0.34.1 / sc_tls v0.9.0 runtime.
- **B8 Publish message builder and connection-string PLAIN credentials** adds a public builder for
  the publish-only message shape (string message-id, symbol content-type application/json,
  string and ulong application-properties, one UTF-8 Data body) and a connection-string parser
  yielding `Auth.Credentials` with secrets withheld.

# Future work (not on the DAG)

## LeanIn 0.10 migration (shipped; pinned-handle adoption planned)

LeanIn 0.10.0 (2026-12-10) is the runtime/transport release: owner-only `PinnedClient` with a stable executor token and lossless `Transport.recv?` stop/deadline, owner-route cancellation and handler affinity, mailbox `Channel` docs, TCP `PinnedConn` and outbound `PinnedClient` owner-loop bound, and the thread-per-core track (#35/#36-#43) landed; breaking: the WebSocket client is removed. 0.10.1 fixes the group-serving handler-error surfacing (`serveGroupCarriers`/`serveGroupCarriersShared` return the typed error, unbounded routes stop accepting before a second reply, abort-stop failures surfaced with public reachability an open finding) with no public serving/loop API change. TLS and HTTP removal is **0.11.0** (draft PR #106), not 0.10.

The collector now pins LeanIn at `e3a1837f...` (v0.10.1), and the `AmqpLeanIn` package builds on it (68 jobs). The pinned v0.9.2 evidence (F2 C1-C6/C7, A1, A2, S2, S1) stays valid as history for those bytes; from here the planned migration is:

- Adopt `PinnedClient`/`PinnedConn`, `Task.Sync.Channel`/`Join`/`Promise`, and the cancellation/finalizer semantics in A1, S1, and S2, replacing the `runOn` plumbing, with red-first contracts on the revised bytes.
- F2's TLS-to-`sc-tls-lean` migration waits for 0.11.0's TLS removal (#106); the 0.10.1 channel's TLS is still LeanIn's.
- 0.10.1 closes #85/#104 on the 0.10 line; #79 (serving-loop exposure), #105 (`Pinned.sleep` wakeable), #88/#68 (cross-carrier `cancelShared`) and the model/contract backlog remain 0.11 work.
- A3's shared-carrier C6 is a client-layer management/CBS question, not a LeanIn transport feature; v1 may keep CBS unexercised.

The pinned-handle adoption is a dedicated F2/A1/S1/S2 migration slice, not a blocker for the remaining DAG items.

## LeanIn 0.11 and 0.12 (shipped; superseded by the 0.34 reshape)

LeanIn 0.11.0 removed HTTP and TLS from LeanIn; the 0.10.x line remains for consumers that need them. Downstream engines now own HTTP and TLS, including certificate lookup and policy, so F2/A1's TLS migration to `sc-tls-lean` is the response to that removal rather than a LeanIn feature gap.

LeanIn 0.12.0 (2026-12-11) is the dependent-unblocking release: real release/acquire owner atomics on the carrier records (#103, audited, no API change); cross-executor `Pinned.cancel`/`Pinned.await` now compare the target executor token and not only the worker number, `cancelShared` keeps its target-captured foreign push, and the deferred `await` continuation uses the foreign-safe route (#68/#88/#111, contracts PCX1-PCX3); multi-carrier caller-owned `serveShared` places admitted bodies and accepted `Conn` completions on the caller's worker-0 lane (#118, with the global `runOn` caller-lane placement withdrawn); and the service-placement answer (#117) is best-effort placement with `Service.newLocal` providing continuation affinity only, synchronous `Handler.io` blocking its carrier, and cancellation settling accounting without interrupting IO so `drain` may return before the IO finishes. Proof credibility (#114-#116) and Windows (#60) remain deferred, and there are no further public removals beyond 0.11's HTTP/TLS.

This repository stayed on `e3a1837f...` (0.10.1) while the S1 item was in progress; that item is now retired (`wi/s1`, see below) and the planned "combined 0.12 migration after S1" is superseded by the LeanIn 0.34 reshape below. `Pinned.*` and `serveShared` were not used by `AmqpLeanIn` on 0.10.1; the new shape uses `PinnedConn` and `connectPinned`, and the service-placement and drain-before-IO-completion limits are recorded in the reshape's S1 section.

## LeanIn 0.34 and the reshaped AMQP client and service host (2026-12-25)

Since the 0.11/0.12 note above the runtime and its downstream engines moved much further: LeanIn is at **v0.34.0** (2026-12-23; v0.20.0 retired `Pinned.race2` in favour of `selectOwner`/`Submitted` and compiled-machine await), `sc-http-lean` is at **v0.29.0** (pins LeanIn v0.34.0 and `sc_tls` v0.9.0), `sc-tls-lean` main is at v0.9.0 (client `Tls.Session` and server `Tls.Server.Session` record sessions, runtime-free and socket-free), and `leanin-nats` (renamed from nats-lean) on `main` pins LeanIn v0.34.0 / sc-http-lean v0.28.0 / `sc_tls` v0.8.0 and has shipped its own LeanIn upgrade. All DAG items except S1 are merged on `dag/amqp-servicebus`; S1 is the item built on the 0.10.1 thread-and-gate shape.

A conversation with the live leanin, sc-http-lean, and nats-lean sessions on 2026-12-25 settled the shapes that now make sense:

- **Connection model.** One born-pinned connection per worker: `Runtime.connectPinned e addr timeout body : Task.EAsync Io.ConnectFailure (PinnedBodyExit α)` dials TCP and runs the body on the owner lane for the whole connection episode, with `.done`/`.lost` as the reconnect decision. Sessions, links, credit and settlement are pure state inside the connection machine on that owner lane, not shared objects or per-link tasks. More connections only for broker limits, independent auth/tenant/CBS, or credit isolation.
- **One reader, one writer, pure core.** The AMQP transition relation stays the pure spec/emitter layer. The driver keeps exactly one native read in flight (`PinnedConn.recvAsync`/`recvWith?`, `Submitted.start` + `Runtime.selectOwner`, or a single `PinnedConn.readEvent` arm), demuxes frames to link waiters in Lean, and never cancels the in-flight read to serve a command or per-link stop - an accepted native read or write cannot be recalled. Writes go through one serialized owner-lane writer using our own batching over `PinnedConn.sendAllAsync` (chunks in order; flush at end of turn, before parking, and at a bounded threshold; no hidden coalescing and no partial-write rollback).
- **Handlers.** Compiled `async def`/`Pinned` machines. A handler on its own handler worker awaits LeanIn work inline on its carrier (HTTP/TLS from sc-http-lean/sc-tls-lean; no `runOn`); connection state, AMQP writes, dispositions and credit stay on the connection owner lane and are reached through a bounded `Mpsc`/`StreamMailbox`/`LaneHandoff` command queue with a reply cell. Suspending or blocking handlers are handed off to handler workers (nats-lean's `LaneHandoff.Mpsc` + `SharedWake` + `ParkedLane` shape); ordering is one in-flight delivery per ordered link, with parallelism across links, and the worker returns typed disposition/credit intents that the owner batches in order.
- **Credits, drain and teardown.** Credit is owner-lane state, released at settlement and tied to a bounded handler-admission queue (an unbounded queue defeats the credit window). Teardown uses `Pinned.finally`, cancellation and draining of `Submitted` arms, a single owner-lane close/drain state machine with a bounded drain deadline, and the `Sched.Executor.stop`/`Runtime.Io.stop` order. Idle wake is one `Task.Join` wake cell plus atomically checked pending flags (and an optional timer arm), never a polling timer.
- **TLS.** `sc_tls` v0.9.0 `Tls.Session` is pumped on the same owner lane as the connection (feed ciphertext from `PinnedConn`, drain `takeOutput` to sends, `read`/`write` plaintext, `shutdown`), distinguishing clean `close_notify` from truncation (`Tls.Handshake` is only for record-free protocols). sc-http-lean's HTTP engines and `packages/transport-leanin` pools are HTTP-specific; only the pure-core + owner-lane-driver pattern and per-connection failure containment are reused.

**What this implies.** The 0.10.1 `Host`/`Supervisor` thread-and-gate design that S1 is built on is no longer the shape these releases recommend. The `wi/s1` branch is superseded by a combined reshape slice on LeanIn v0.34.0 and `sc_tls` v0.9.0: F2's channel becomes a TLS record pump over `PinnedConn`; A1's driver becomes the owner-lane connection machine; S1 becomes per-connection owner-lane machines plus bounded handler handoff (where the old C10 green close-stall was in the replaced shape); S2's supervisor consumes `connectPinned` `.done`/`.lost` episodes with a pure on-loss reattach/redelivery policy (unsettled deliveries marked link-detached; no old delivery tag settled on a new link) and CBS re-auth on the handler worker. The pure AMQP specification and emitter layers are unaffected.

A spike on 2026-12-25 then built and measured that shape on public LeanIn v0.34.0 / `sc_tls` v0.9.0 APIs (`RECORD/LeanIn034Spike.md`): one owner-lane connection loop reached 25 µs p50 loopback ping-pong and ~40–44 MB/s on one connection (50k frames, window 64), parked completely when idle (one turn, zero CPU ticks over 500 ms), pumped TLS with truncation distinguished from `close_notify`, and a bounded `Mpsc` handler handoff cost ~+16 µs p50 / +20 µs average over inline handling. The spike also recorded the build facts a downstream package needs (`precompileModules`, explicit `leanin-core` `require`, link arguments, `main` at the root namespace) and the open policy choices (TLS duplex serialisation, `servePinned` versus `Runtime.runFresh`).

The reshape plan is `RECORD/LeanIn034Reshape.md`, and the DAG's amendment revision 4 records the revised F1/F2/A1/A2/S2/S1 items. Revision 5 shares `packages/amqp-leanin/lakefile.lean` and `packages/amqp-leanin/README.md` across F2, A1, A2, S2 and S1: each slice extends the package's library glob or targets and updates its pins and API surface, so those two paths are an advisory shared surface rather than F1's alone. Revision 6 grants A1 a narrow edit to `lean/lakefile.lean` splitting `Client/Test/*` (whose entry points define `main`) out of the root `Client` library into their own default-target `ClientTest` library, so `Client` is a linkable shared facet for the precompiled adapter while the root build and client tests are unchanged. Revision 7 adds `packages/amqp-leanin/AmqpLeanIn/Driver.lean`, `Client.lean` and `Supervisor.lean` to S1's owned paths (shared surface with the merged A1 and S2): the service host extends the existing owner-lane connection body additively (a receiver credit window released at settlement, and a supervisor receiver drain with retained intent, defaults preserving the A1/S2 contracts) instead of writing a second connection machine, and `Host` is built on the supervisor. It runs as ordered slices, each landing its own evidence: slice 0 (revised F1) pins LeanIn v0.34.0 (`49e73fd5...`) and `sc_tls` v0.9.0 (`d6496a88...`), updates the flake, provisioning, `lakefile.lean` (`precompileModules`, `leanin-core`, link arguments) and gate, removes the superseded 0.10.1 modules, and replaces the echo smoke with a `connectPinned`/`PinnedConn` loopback echo; then F2 (pinned TLS carrier over `sc_tls` sessions), A1 (owner-lane client driver), A2 (SASL PLAIN credentials inline on the owner lane before the AMQP open), S2 (supervisor over `connectPinned` episodes), and S1 (service host over owner-lane source machines with bounded `Mpsc` handler handoff). Each slice's tests and contracts are re-pinned for the new mechanism, the spike's four measurements become package bench baselines, and an upstream limitation in our own Scidonia dependencies (LeanIn, sc-tls-lean, sc-http-lean, leanin-nats) is raised with the owning repository rather than worked around locally. `wi/s1` is retired as a delivery branch and kept frozen as reference until its deferred-settlement, drain-flow and close-contract evidence is harvested into the new S1.
