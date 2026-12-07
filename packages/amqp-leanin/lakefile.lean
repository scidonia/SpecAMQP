import Lake
open Lake DSL

/-
The LeanIn adapter package for the SpecAMQP client.

This is a separate Lake package, not part of the root `lake build`: its LeanIn
runtime, socket layer, and later TLS session are unproved IO code, while the
root package holds the specification and its proofs.

The two dependencies are path requirements into the writable copy the `spec`
shell provisions under the gitignored `lean/.lake/amqp-leanin/packages` from the
sources the root flake materialises at the revisions in `flake.lock`. Both are
named here, including `sc_tls`, because LeanIn's own lakefile requires `sc_tls`
from Git: a direct path requirement overrides that transitive requirement, so
the package manifest records a path and a build never needs a Git revision or
the network. Build results are likewise written under the ignored tree, so the
only package-local residue is Lake's non-configurable configuration cache.
-/

package «amqp-leanin» where
  fixedToolchain := true
  packagesDir := "../../lean/.lake/amqp-leanin/packages"
  buildDir := "../../lean/.lake/amqp-leanin/build"

require LeanIn from "../../lean/.lake/amqp-leanin/packages/LeanIn"

require sc_tls from "../../lean/.lake/amqp-leanin/packages/sc_tls"

/--
The package's default target is its Lean library. Elaborating it needs only the
pinned Lean toolchain and the materialised LeanIn sources, not libuv or OpenSSL,
so the root gate's `lake build` stays viable in the unchanged `spec` shell.

The executable is a separate, non-default target: it links the LeanIn socket
shim and therefore needs the `leanin` shell's libuv and OpenSSL development
inputs. Building and running it is a focused check, not part of the root build.
-/
@[default_target]
lean_lib AmqpLeanIn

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
