import Lake
open Lake DSL

/-
The LeanIn adapter package for the SpecAMQP client.

This is a separate Lake package, not part of the root `lake build`: its LeanIn
runtime, socket layer, and later TLS session are unproved IO code, while the
root `specamqp` package holds the specification and its proofs. It depends on
the root package for the pure client engines that the adapter drives, so
elaborating its library compiles those modules from source as well.

`leanin`, `«leanin-core»`, and `tls` are path requirements into the writable
copy the shells provision under the gitignored
`lean/.lake/amqp-leanin/packages` from the sources the root flake materialises
at the revisions in `flake.lock`. LeanIn 0.34 declares only its sibling
`leanin-core` package; it declares no `sc_tls` requirement, so `tls` is a
direct requirement of this package alongside `leanin` and `«leanin-core»`.
`specamqp` is a path requirement into this repository's `lean/` package, and
`packagesDir` names that package's provisioned closure rather than a directory
under this one: Lake stores the Git dependencies a manifest inherits, which
here are mathlib's own dependencies, under the requiring package's
`packagesDir`, so a package-local directory would fetch and duplicate that
closure instead of reusing the pinned copies. The path requirements above are
unaffected, because a path dependency is used where it is declared. The
package manifest records all of these resolutions, so a build resolves every
dependency locally. Build results are likewise written under the ignored tree,
so the only package-local residue is Lake's non-configurable configuration
cache.

The default library now needs the `leanin` shell's native inputs: its
`precompileModules` facet builds the LeanIn native archives, and the executable
links libuv and OpenSSL.
-/

package «amqp-leanin» where
  fixedToolchain := true
  packagesDir := "../../lean/.lake/packages"
  buildDir := "../../lean/.lake/amqp-leanin/build"
  -- Lake compiles an executable's root module as its own single-module
  -- library, so the package setting is what lets that root module resolve
  -- the required packages' shared libraries while Lean emits its C.
  precompileModules := true

require leanin from "../../lean/.lake/amqp-leanin/packages/LeanIn"

require «leanin-core» from "../../lean/.lake/amqp-leanin/packages/LeanIn/leanin-core"

require tls from "../../lean/.lake/amqp-leanin/packages/sc_tls"

/--
The root package, for the client engines.

A path requirement, not a Git one: the client vocabulary and the state, session,
link, transfer, disposition, and settlement engines live in this repository's
`lean/` package and are what the adapter drives.
-/
require specamqp from "../../lean"

/--
The package's default target is its Lean library. Elaborating it needs the
pinned Lean toolchain, the materialised LeanIn and sc_tls sources, the
`leanin-core` sibling, and the root package's modules; building its precompiled
modules needs the `leanin` shell's native inputs.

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
