# Roadmap: E1 JSON codec import in the message test

The E0P split moved `Spec.Codec.toJson` to `Spec.Codec/Json.lean`. E1's landed test
still imports only `Spec.Codec`; this one-item follow-up adds the JSON import so the
24-check message model compiles and runs after the split.

```json
{
  "version": 2,
  "collector": "dag/amqp-servicebus",
  "base": "156a95b8f3772ba97295e53e2d9dd6caaf3d5be0",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "nix develop -c bash scripts/gate.sh",
  "interfaces": [],
  "settlements": [],
  "items": [
    {
      "id": "E1J",
      "title": "Import the JSON codec in the E1 message test",
      "outcome": "The E1 message test imports `Spec.Codec.Json` and its focused 24-check message model passes.",
      "dependsOn": [],
      "ownedPaths": ["lean/Client/Test/Message.lean"],
      "profile": "Focused",
      "workflow": "build-first",
      "evidence": [
        "the message test imports Spec.Codec.Json",
        "the focused message model reports 27 check(s) passed"
      ],
      "commit": "client: import the JSON codec in the message test"
    }
  ]
}
```
