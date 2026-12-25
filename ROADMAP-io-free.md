# Roadmap: IO-free client dependency boundary

E0's user-steered criterion is the **full explicit transitive no-IO** closure, with the implicit
`Init` prelude excluded. Before this item, E0's own modules imported `Spec`, which reached
`Init.System.IO` through `Spec.Codec → Harness.Runner → Harness.Codec → Lean.Data.Json`; E0 could
not edit those paths. E0P landed at `90df689`: the current three-root C4 graph from
`Client.State`, `Client.BrokerProfile`, and `Client.Test.Interface` has no IO, and the JSON path
is isolated in `Spec/Codec/Json.lean`. E0 resumes on that landed boundary.

## E0P - IO-free client dependency boundary

The client engine's explicit dependency closure must not reach IO through `Spec`/`Harness`. The
item may introduce an IO-free client boundary under `lean/Client/Interface.lean`, or decouple the
`Spec`/`Harness` JSON path, provided the existing contracts and the independent reference reading
remain intact.

It is unproved runtime/boundary work: evidence is the graph check, the existing contract suite,
the proof-integrity gate, the Spec/Ref differential, and the generated-table check. The aggregate
gate remains `scripts/gate.sh`; live brokers are not part of it.

```json
{
  "version": 2,
  "collector": "dag/amqp-servicebus",
  "base": "edcafed097631e54d772fa4a06ea5738375c019b",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "nix develop -c bash scripts/gate.sh",
  "interfaces": [
    {
      "id": "CLIENT-IO-BOUNDARY",
      "name": "IO-free client boundary",
      "owner": "E0P",
      "surface": ["lean/Client/Interface.lean"]
    }
  ],
  "settlements": [],
  "items": [
    {
      "id": "E0P",
      "title": "IO-free client dependency boundary",
      "outcome": "The compiler-resolved explicit transitive dependency closure from Client.State and Client.BrokerProfile to Init.System.IO, excluding the implicit Init prelude, contains no IO path, via an IO-free client boundary or a Spec/Harness decoupling that preserves the existing contracts.",
      "dependsOn": [],
      "ownedPaths": [
        "lean/Spec/**",
        "lean/Harness/**",
        "lean/Contracts/**",
        "lean/Client/Interface.lean"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the compiler-resolved explicit transitive graph from Client.State and Client.BrokerProfile has no Init.System.IO path; a positive control shows the detector",
        "the root contract suite, proof-integrity, Spec/Ref differential, and generated-table checks pass",
        "the IO-free boundary contract binds the client's explicit imports"
      ],
      "commit": "spec: make the client dependency closure IO-free"
    }
  ]
}
```
