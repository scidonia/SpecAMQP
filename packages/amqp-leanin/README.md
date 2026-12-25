# amqp-leanin

The LeanIn adapter for the SpecAMQP client. It is a separate Lake package and
unproved IO code: its LeanIn runtime and socket layer are not part of the
root package's specification or proof tree. The pure client engine lives
under `lean/Client/`; this package is the runtime boundary beneath it.

## Pins

| component | pin |
|---|---|
| Lean | `leanprover/lean4:v4.35.0` (`lean-toolchain`) |
| LeanIn | `scidonia/leanin` `v0.34.0`, commit `49e73fd50da0d53ab2f9dbf07b659b24ef84397d` |
| sc_tls | `scidonia/sc-tls-lean` `v0.9.0`, commit `d6496a88f9a08288b9fb418a40144095175deb86` |

The root `flake.lock` records the upstream LeanIn and sc_tls revisions and their
content hashes, and the root flake materialises those sources. The `leanin`
shell copies them to the gitignored `lean/.lake/amqp-leanin/packages`, where
`LeanIn/` carries its sibling `leanin-core` package at
`LeanIn/leanin-core/` and `sc_tls/` holds the OpenSSL session bridge. The
package's `lake-manifest.json` records `leanin`, `«leanin-core»`, `tls`, and
`specamqp` as path dependencies pointing at those trees and the repository's
`lean/` package, keeping the inherited mathlib closure entries, so a build
resolves every dependency locally instead of fetching a Git revision. LeanIn
0.34 declares only its sibling `leanin-core`; it declares no `sc_tls`
requirement, so `tls` is a direct requirement of this package. Build results
are written to `lean/.lake/amqp-leanin/build`.

The `leanin` shell is the pinned `spec` shell plus libuv and OpenSSL
development and runtime inputs, which the LeanIn runtime and the sc_tls C
bridge compile and link against. The root `spec` shell stays compiler-only:
it runs the root specification build and contracts and supplies no native
inputs to this package.

## Building

The package is not part of the root `lake build`. Its default library sets
`precompileModules := true`, so it needs the `leanin` shell's native inputs;
build the library and the executable from the repository root with:

```sh
nix --extra-experimental-features "nix-command flakes" develop --offline --no-update-lock-file .#leanin --command \
  bash -euc 'cd packages/amqp-leanin && LAKE_NO_CACHE=1 lake build && LAKE_NO_CACHE=1 lake build amqp-leanin-echo'
```

The first realisation of the flake needs the network; later shell entries and
the package build are offline. The executable is a non-default target, so
`lake build` alone builds only the library. Lake 4.35 keeps a compiled
configuration cache in the package's own `.lake/config`, which is not
configurable; it is transient build state.

## API surface

`AmqpLeanIn.lean` is the package's root module and the single-module echo
smoke. It drives LeanIn 0.34's owner-lane transport: a dedicated listener
thread serves one loopback connection with `Runtime.serveGroupCarriers` and
echoes length-prefixed frames on the connection's `PinnedConn`; a client
episode on `Runtime.connectPinned` sends one framed payload containing every
byte value once through one `PinnedConn.sendAllAsync` writer, reads with at
most one `PinnedConn.readEvent` in flight at a time, compares the echoed frame
with the payload, and closes the `PinnedConn` before returning. No broker, TLS
session, injected harness clock, or randomness is involved; the 10 s dial timeout
passed to `Runtime.connectPinned` is the only clock use, and apart from that dial
timeout the echo round trip does not depend on elapsed time.

The executable target is `amqp-leanin-echo`; run it from the repository root
with `LD_LIBRARY_PATH` unset:

```sh
env -u LD_LIBRARY_PATH lean/.lake/amqp-leanin/build/bin/amqp-leanin-echo
```

On success it prints `amqp-leanin-echo: round-tripped 256 octets` and exits 0;
a failure goes to stderr with exit status 1. The binary links the LeanIn and
sc_tls native archives statically through Lake and has no `NEEDED` entry for
any project shared library.

This package is separate from the root `lake build`. The channel, client
driver, authentication, and supervisor modules are not present in this
package revision; they are rebuilt on the owner-lane carrier by the later
items that own those surfaces and their behaviour contracts.
