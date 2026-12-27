import Lake
open Lake DSL

/-
The LeanIn adapter package for the SpecAMQP client.

This is a separate Lake package, not part of the root `lake build`: its LeanIn
runtime, socket layer, and later TLS session are unproved IO code, while the
root `specamqp` package holds the specification and its proofs. It depends on
the root package's `lean/` subdirectory for the pure client engines that the
adapter drives, so elaborating its library compiles those modules from source
as well.

Every direct dependency is a pinned Git requirement: `leanin` from
scidonia/leanin at the v0.34.1 release commit, `tls` from scidonia/sc-tls-lean
at v0.9.0, `specamqp` from scidonia/specamqp at the pinned revision in the
`lean` subdirectory, and `mathlib` from leanprover-community/mathlib4 at the
pinned revision (required last, so its manifest entry wins over transitive
upstream requirements and an external consumer resolves the closure from this
package's manifest). LeanIn declares no `sc_tls` requirement, so `tls` is a
direct requirement of this package alongside `leanin`.

`«leanin-core»` is not a separate direct Git requirement: it is LeanIn's
sibling package, pinned by the LeanIn v0.34.1 commit and resolved from the
pinned LeanIn checkout through LeanIn's own manifest path requirement. Upstream
LeanIn hardcodes its sibling core build path as `__dir__/leanin-core`, so a
separate direct Git require would materialise `leanin-core` outside the LeanIn
checkout and break the `LeanIn:shared` link. This package's committed manifest
omits the `«leanin-core»` path entry entirely because external Lake rebases a
committed path entry when it inherits that manifest; external consumers get the
path entry from LeanIn's own manifest, while in-repository builds resolve it
through the package-local `.lake/package-overrides.json` path entry provisioned
by the pinned shell.

The pinned shells materialise that closure offline and stage a writable copy
under the gitignored package-local `.lake/packages`. Lake compiles dependency
modules into each package's own `.lake/build`, so the copy is writable while
the store closure it is staged from stays read-only. The default library needs
the `leanin` shell's native inputs: its `precompileModules` facet builds the
LeanIn native archives, and the executable links libuv and OpenSSL.
-/

package «amqp-leanin» where
  fixedToolchain := true
  -- Lake compiles an executable's root module as its own single-module
  -- library, so the package setting is what lets that root module resolve
  -- the required packages' shared libraries while Lean emits its C.
  precompileModules := true

require leanin from git "https://github.com/scidonia/leanin" @ "8fd028ee28d00368e40c2fcfad1c31258f4ef099"

require tls from git "https://github.com/scidonia/sc-tls-lean" @ "d6496a88f9a08288b9fb418a40144095175deb86"

/--
The root package's `lean/` subdirectory, for the client engines.

A Git requirement at a pinned revision with subdirectory `lean`: the client
vocabulary and the state, session, link, transfer, disposition, and settlement
engines live in this repository's `lean/` package and are what the adapter
drives.
-/
require specamqp from git "https://github.com/scidonia/specamqp" @ "314c92c662ae417261168dbf04cfe7fb7efc0932" / "lean"

/--
The pinned mathlib revision, required directly and last so an external project
resolves the closure from this package's manifest rather than the root
package's local mathlib requirement.
-/
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

/--
The package's default target is its Lean library. Elaborating it needs the
pinned Lean toolchain, the pinned Git dependency closure, the `leanin-core`
sibling, and the root package's modules; building its precompiled modules needs
the `leanin` shell's native inputs.

The glob selects the root `AmqpLeanIn` module and its submodules under
`AmqpLeanIn/` (the error vocabulary and the TLS channel). `precompileModules`
builds native objects for the modules, which the LeanIn `@[extern]` opaques
require.

The executable is a separate, non-default target: it links the LeanIn and sc_tls
native archives and therefore needs the `leanin` shell's libuv and OpenSSL
inputs. Building and running it is a focused check, not part of the root build.
-/
@[default_target]
lean_lib AmqpLeanIn where
  globs := #[.andSubmodules `AmqpLeanIn]
  precompileModules := true

/--
The package's loopback round-trip executable.

The LeanIn and sc_tls native archives are `extern_lib`s of the required
packages. Lake builds the extern libraries of every transitive dependency and
adds their archives as explicit `.a` paths to the link, so only the system and
toolchain libraries are named here: libuv for the socket shim, and OpenSSL for
the sc_tls bridge archive Lake includes. `-L`/`-l` flags for the project
archives would select shared `.so` files instead of the static archives.
-/
lean_exe «amqp-leanin-echo» where
  root := `AmqpLeanIn
  moreLinkArgs := #["-luv", "-lssl", "-lcrypto"]

/--
The channel behavior-contract driver. It lives under `tests/channel` and is a
separate, non-default target: it links the same native archives as the echo
executable, and building or running it is the focused contract check rather
than part of the library build.
-/
lean_exe «amqp-leanin-channel-contract» where
  root := `Driver
  srcDir := "tests/channel"
  moreLinkArgs := #["-luv", "-lssl", "-lcrypto"]

/--
The client behavior-contract driver. It lives under `tests/client` and is a
separate, non-default target: it links the same native archives as the channel
target, and building or running it is the focused contract check rather than
part of the library build.
-/
lean_exe «amqp-leanin-client-contract» where
  root := `ClientDriver
  srcDir := "tests/client"
  moreLinkArgs := #["-luv", "-lssl", "-lcrypto"]

/--
The authentication behavior-contract driver. It lives under `tests/auth` and is a
separate, non-default target: it links the same native archives as the channel and
client targets, and building or running it is the focused contract check rather
than part of the library build.
-/
lean_exe «amqp-leanin-auth-contract» where
  root := `AuthDriver
  srcDir := "tests/auth"
  moreLinkArgs := #["-luv", "-lssl", "-lcrypto"]

/--
The supervisor behavior-contract driver. It lives under `tests/supervisor` and is a
separate, non-default target: it links the same native archives as the auth target, and
building or running it is the focused contract check rather than part of the library
build.
-/
lean_exe «amqp-leanin-supervisor-contract» where
  root := `SupervisorDriver
  srcDir := "tests/supervisor"
  moreLinkArgs := #["-luv", "-lssl", "-lcrypto"]

/--
The service behavior-contract driver. It lives under `tests/service` and is a
separate, non-default target: it links the same native archives as the other
contract targets, and building or running it is the focused contract check
rather than part of the library build.
-/
lean_exe «amqp-leanin-service-contract» where
  root := `ServiceDriver
  srcDir := "tests/service"
  moreLinkArgs := #["-luv", "-lssl", "-lcrypto"]

/--
The addressing behavior-contract driver. It lives under `tests/addressing` and is a
separate, non-default target: it links the same native archives as the other contract
targets, and building or running it is the focused contract check rather than part of the
library build.
-/
lean_exe «amqp-leanin-addressing-contract» where
  root := `AddressingDriver
  srcDir := "tests/addressing"
  moreLinkArgs := #["-luv", "-lssl", "-lcrypto"]

/--
The message behavior-contract driver. It lives under `tests/message` and is a separate,
non-default target: it links the same native archives as the other contract targets, and
building or running it is the focused contract check rather than part of the library
build.
-/
lean_exe «amqp-leanin-message-contract» where
  root := `MessageDriver
  srcDir := "tests/message"
  moreLinkArgs := #["-luv", "-lssl", "-lcrypto"]

/--
The disposition behavior-contract driver. It lives under `tests/disposition` and is a
separate, non-default target: it links the same native archives as the other contract
targets, and building or running it is the focused contract check rather than part of the
library build.
-/
lean_exe «amqp-leanin-disposition-contract» where
  root := `DispositionDriver
  srcDir := "tests/disposition"
  moreLinkArgs := #["-luv", "-lssl", "-lcrypto"]

/--
The sender behavior-contract driver. It lives under `tests/sender` and is a
separate, non-default target: it links the same native archives as the other
contract targets, and building or running it is the focused contract check rather
than part of the library build.
-/
lean_exe «amqp-leanin-sender-contract» where
  root := `SenderDriver
  srcDir := "tests/sender"
  moreLinkArgs := #["-luv", "-lssl", "-lcrypto"]

/--
The publish behavior-contract driver. It lives under `tests/publish` and is a
separate, non-default target: it links the same native archives as the other
contract targets, and building or running it is the focused contract check rather
than part of the library build.
-/
lean_exe «amqp-leanin-publish-contract» where
  root := `PublishDriver
  srcDir := "tests/publish"
  moreLinkArgs := #["-luv", "-lssl", "-lcrypto"]

/--
The RabbitMQ live-smoke driver. It lives under `tests/rabbitmq` and is a separate,
non-default target: it links the same native archives as the other contract drivers,
and building or running it is the focused live check rather than part of the library
build.
-/
lean_exe «amqp-leanin-rabbitmq-smoke» where
  root := `RabbitMQSmoke
  srcDir := "tests/rabbitmq"
  moreLinkArgs := #["-luv", "-lssl", "-lcrypto"]

/--
The off-gate live Service Bus smoke driver. It lives under `tests/servicebus`
and is a separate, non-default target: it links the same native archives as the
other drivers, and running it is an operator smoke against a configured
Service Bus namespace rather than part of the library or gated build.
-/
lean_exe «amqp-leanin-servicebus-smoke» where
  root := `ServiceBusSmoke
  srcDir := "tests/servicebus"
  moreLinkArgs := #["-luv", "-lssl", "-lcrypto"]
