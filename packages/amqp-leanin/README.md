# amqp-leanin

The LeanIn adapter for the SpecAMQP client. It is a separate Lake package and
unproved IO code: its runtime, socket layer, and verified TLS channel are not part
of the root package's specification or proof tree. The pure client engine lives
under `lean/Client/`; this package is the runtime boundary beneath it.

## Pins

| component | pin |
|---|---|
| Lean | `leanprover/lean4:v4.35.0` (`lean-toolchain`) |
| LeanIn | `scidonia/leanin` `v0.9.2`, commit `10f532be87525381cd681fff1012ebaab7b8757b` |
| sc_tls | `scidonia/sc-tls-lean` `v0.6.0`, commit `de0adf131e4ee262e2ec9777b2f5fe9084857970` |

The root `flake.lock` records the upstream LeanIn and sc_tls revisions and their
content hashes, and the root flake materialises those sources. The `spec` and
`leanin` shells copy them to the gitignored `lean/.lake/amqp-leanin/packages`;
the package's `lake-manifest.json` records them as path dependencies there, so a
build resolves both locally instead of fetching a Git revision. Build results are
written to `lean/.lake/amqp-leanin/build`.

The `leanin` shell is the pinned `spec` shell plus libuv and OpenSSL development
headers, which the socket shim and the transitive sc_tls C bridge need. The root
`spec` shell keeps its existing compiler environment and the aggregate gate runs
there; the package's default Lean library and its materialised source
dependencies build there without native inputs. Native-link targets are built
explicitly through `leanin`.

## Building

The package is not part of the root `lake build`. From the repository root:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline --no-update-lock-file .#spec --command \
  bash -euc 'cd packages/amqp-leanin && LAKE_NO_CACHE=1 lake build'
```

The first realisation of the flake needs the network; later shell entries and the
package build are offline. Lake 4.35 keeps a compiled configuration cache in the
package's own `.lake/config`, which is not configurable; it is transient build
state and is removed after the package checks.

## API surface

The package imports LeanIn narrowly: `LeanIn.Net.Tcp` for the client half and
`LeanIn.Runtime.Net` for the listener and connection operations. It does not
import the `LeanIn` umbrella or the HTTP library; verified TLS uses `LeanIn.Net.Tls`. The package's
default target is its Lean library; the native-link executable is a separate
target.

## Authentication

Authentication is not a client option. The process environment is the only
credential ingress, and exactly two variables are read:

| variable | meaning |
|---|---|
| `AMQP_LEANIN_POLICY_NAME` | the shared access policy's name |
| `AMQP_LEANIN_POLICY_KEY` | the policy's key, exactly as the issuer supplies it — base64 text for Service Bus — carried as PLAIN's password rather than decoded |

With neither variable set the client keeps its existing no-auth path. With both
set and non-empty it authenticates with SASL PLAIN, whose `sasl-init` carries
the RFC 4616 §2 message: an empty authorization identity, NUL, the policy name,
NUL, and the key text, all UTF-8. Any other pair — one variable set and the
other absent, either value empty, or both empty — fails closed before the client
writes a single application byte, as the payload-free
`AmqpLeanIn.Client.Error.config`. There is no local configuration file and no
caller-supplied credential. A peer that does not offer PLAIN ends the dialogue
as the typed `Error.authentication`, which carries only the mechanism and the
outcome the peer or the SASL layer reported.

The exchange runs on the channel `AmqpLeanIn.Channel.connect` returned, after
that constructor verified the peer's certificate against the configured trust
anchors and the requested host identity, and before the AMQP header exchange; a
peer that does not verify is refused before any SASL byte. The client has no
logger, and credential values are excluded from its errors and from the public
SASL request rendering. Supply the pair through the process environment: no
credential value belongs in a tracked file.

## TLS teardown

LeanIn bounds TLS teardown. If a stream cannot become quiet within that bound,
it reports an I/O close error and may retain the TLS session rather than free it
while work might still be active. The opaque TLS stream owns the client and
exposes no client handle for retry. The F2 Channel separately retains its own
`Tcp.Client` handle for typed teardown fallback: only a structured `.closed`
from that fallback becomes `.net.closed`; otherwise the TLS close failure is
reported. The Channel does not promise resource reclamation on this path.

