import Lake
open Lake DSL

/-
The LeanIn adapter package for the SpecAMQP client.

This is a separate Lake package, not part of the root `lake build`: its LeanIn
runtime, socket layer, and later TLS session are unproved IO code, while the
root `specamqp` package holds the specification and its proofs. It depends on
the root package for the pure client engines that the adapter drives, so
elaborating its library compiles those modules from source as well.

`LeanIn` and `sc_tls` are path requirements into the writable copy the `spec`
shell provisions under the gitignored `lean/.lake/amqp-leanin/packages` from the
sources the root flake materialises at the revisions in `flake.lock`. Both are
named here, including `sc_tls`, because LeanIn's own lakefile requires `sc_tls`
from Git: a direct path requirement overrides that transitive requirement, so
the package manifest records a path and a build never needs a Git revision or
the network. `specamqp` is a path requirement into this repository's `lean/`
package, and `packagesDir` names that package's provisioned closure rather than
a directory under this one: Lake stores the Git dependencies a manifest
inherits, which here are mathlib's own dependencies, under the requiring
package's `packagesDir`, so a package-local directory would fetch and duplicate
that closure instead of reusing the pinned copies. The two path requirements
above are unaffected, because a path dependency is used where it is declared.
The package manifest records all three resolutions, so a build resolves every
dependency locally. Build results are likewise written under the ignored tree,
so the only package-local residue is Lake's non-configurable configuration
cache.
-/

package «amqp-leanin» where
  fixedToolchain := true
  packagesDir := "../../lean/.lake/packages"
  buildDir := "../../lean/.lake/amqp-leanin/build"

require LeanIn from "../../lean/.lake/amqp-leanin/packages/LeanIn"

require sc_tls from "../../lean/.lake/amqp-leanin/packages/sc_tls"

/--
The root package, for the client engines.

A path requirement, not a Git one: the client vocabulary and the state, session,
link, transfer, disposition, and settlement engines live in this repository's
`lean/` package and are what the adapter drives.
-/
require specamqp from "../../lean"

/--
The package's default target is its Lean library. Elaborating it needs the
pinned Lean toolchain, the materialised LeanIn sources, and the root package's
modules, but not libuv or OpenSSL, so the aggregate gate's `lake build` stays
viable in the unchanged `spec` shell.

The glob selects the root `AmqpLeanIn` module and every module beneath
`AmqpLeanIn/`: the root file is the echo smoke, while the channel, error, and
later client and driver modules live one directory down. Lake's default
`Glob.one` would select only the root module, leaving those submodules outside
the library and unbuilt by an unqualified `lake build`. `Glob.andSubmodules`
includes both, and is safe here only because `AmqpLeanIn.lean` exists; a library
without a root module must use `Glob.submodules` instead.

The executable is a separate, non-default target: it links the LeanIn socket
shim and therefore needs the `leanin` shell's libuv and OpenSSL development
inputs. Building and running it is a focused check, not part of the root build.
-/
@[default_target]
lean_lib AmqpLeanIn where
  globs := #[.andSubmodules `AmqpLeanIn]

/--
The package's loopback round-trip executable.

The LeanIn socket shim is an `extern_lib` of the LeanIn package. Lake builds the
extern libraries of every transitive dependency for an executable and adds their
archives to the link, so only libuv's system library is named here; the TCP path
uses no OpenSSL symbols.
-/
lean_exe «amqp-leanin-echo» where
  root := `AmqpLeanIn
  moreLinkArgs := #["-luv"]
