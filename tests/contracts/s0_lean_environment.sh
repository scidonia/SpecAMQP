#!/usr/bin/env bash
#
# S0 contract: the pinned Lean environment resolves offline and is not drifted.
#
#   tests/contracts/s0_lean_environment.sh        # inside the `spec` shell
#
# Observable contract:
#
#   1. the tracked `toolchain/downstream-pins.toml` records TemperMint's 4.31
#      Lean/mathlib pin, and that recorded pin differs from this project's; the
#      record is a downstream divergence, not a pin this repository shares, so
#      no downstream proof composition is claimed across it;
#   2. the toolchain on `PATH`, `lean/lean-toolchain`, the shell's
#      `SPECAMQP_LEAN_TOOLCHAIN`, and the flake's mathlib pin are this
#      project's Lean 4.35 closure;
#   3. the project resolves its mathlib closure from the provisioned, gitignored
#      `lean/.lake` and builds the generated modules with the remote cache
#      disabled;
#   4. a probe module importing the specification's mathlib surface compiles
#      offline, which is what every later `Spec` module depends on.
#
# Must run inside the pinned shell: `nix develop .#spec --command bash
# tests/contracts/s0_lean_environment.sh`.

set -euo pipefail

readonly root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"

die() {
  printf 's0_lean_environment: FAIL: %s\n' "$1" >&2
  exit 1
}

note() { printf 'ok   %s\n' "$1"; }

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

command -v lean >/dev/null || die "lean is not on PATH: run inside \`nix develop .#spec\`"
command -v lake >/dev/null || die "lake is not on PATH: run inside \`nix develop .#spec\`"

# 1. The downstream pin is recorded and diverges ----------------------------
readonly toolchain_file="$root/lean/lean-toolchain"
[ -f "$toolchain_file" ] || die "missing lean/lean-toolchain"
toolchain="$(tr -d '[:space:]' <"$toolchain_file")"

readonly local_mathlib="$(
  sed -n 's#.*mathlib4/\([0-9a-f]\{40\}\).*#\1#p' "$root/flake.nix" | head -1
)"
[ -n "$local_mathlib" ] || die "cannot read the mathlib revision from flake.nix"

readonly downstream_file="$root/toolchain/downstream-pins.toml"
[ -f "$downstream_file" ] || die "missing toolchain/downstream-pins.toml"

# Read the managed record structurally rather than trusting a comment or a
# table name. It must declare exactly one Lean identity, the downstream one,
# so an ambiguous record cannot silently satisfy the divergence check.
downstream_pins="$(
  python3 - "$downstream_file" <<'PY'
import sys, tomllib

with open(sys.argv[1], "rb") as handle:
    record = tomllib.load(handle)

pins = []

def collect(node):
    if isinstance(node, dict):
        if "toolchain" in node and "mathlib_revision" in node:
            pins.append((node["toolchain"], node["mathlib_revision"]))
        for value in node.values():
            collect(value)

collect(record)
if len(pins) != 1:
    print(f"expected exactly one Lean pin record, found {len(pins)}", file=sys.stderr)
    raise SystemExit(1)
print(pins[0][0])
print(pins[0][1])
PY
)" || die "cannot read the downstream Lean pin from toolchain/downstream-pins.toml"
downstream_toolchain="$(printf '%s\n' "$downstream_pins" | sed -n '1p')"
downstream_mathlib="$(printf '%s\n' "$downstream_pins" | sed -n '2p')"

[ "$downstream_toolchain" = "leanprover/lean4:v4.31.0" ] ||
  die "the downstream pin record says '$downstream_toolchain', expected TemperMint's 'leanprover/lean4:v4.31.0'"
[ "$downstream_mathlib" = "fabf563a7c95a166b8d7b6efca11c8b4dc9d911f" ] ||
  die "the downstream pin record says mathlib '$downstream_mathlib', expected TemperMint's 'fabf563a7c95a166b8d7b6efca11c8b4dc9d911f'"

# TemperMint's pin is its own, not a requirement this repository shares. The
# local closure must differ from it; equal values would restore the old
# equality claim this contract used to enforce.
[ "$downstream_toolchain" != "$toolchain" ] ||
  die "the recorded downstream Lean pin is '$downstream_toolchain', equal to the local '$toolchain': the divergence is not recorded"
[ "$downstream_mathlib" != "$local_mathlib" ] ||
  die "the recorded downstream mathlib revision is $downstream_mathlib, equal to the local $local_mathlib: the divergence is not recorded"
note "downstream Lean pin is recorded and differs: local $toolchain, downstream $downstream_toolchain"
note "downstream mathlib pin is recorded and differs: local ${local_mathlib:0:12}, downstream ${downstream_mathlib:0:12}"

# 2. Local closure identity -------------------------------------------------
[ "$toolchain" = "leanprover/lean4:v4.35.0" ] ||
  die "lean/lean-toolchain is '$toolchain', expected 'leanprover/lean4:v4.35.0'"
[ "${SPECAMQP_LEAN_TOOLCHAIN:-}" = "$toolchain" ] ||
  die "the shell exposes SPECAMQP_LEAN_TOOLCHAIN='${SPECAMQP_LEAN_TOOLCHAIN:-}' but the project pins '$toolchain'"

lean_version="$(lean --version 2>&1 | head -1)"
case "$lean_version" in
  *"4.35.0"*) note "lean on PATH is $lean_version" ;;
  *) die "lean is not the pinned 4.35.0: $lean_version" ;;
esac

[ "$local_mathlib" = "56a005855ea17e0b0958f73ec801ae140b0a1679" ] ||
  die "flake.nix pins mathlib '$local_mathlib', expected '56a005855ea17e0b0958f73ec801ae140b0a1679'"
[ "${SPECAMQP_MATHLIB_REVISION:-}" = "$local_mathlib" ] ||
  die "the shell exposes SPECAMQP_MATHLIB_REVISION='${SPECAMQP_MATHLIB_REVISION:-}' but flake.nix pins '$local_mathlib'"
note "local closure: $toolchain with mathlib ${local_mathlib:0:12}"

# 3. Offline resolution and generated modules -------------------------------
readonly lake_dir="$root/lean/.lake"
[ -d "$lake_dir/packages/mathlib" ] ||
  die "lean/.lake/packages/mathlib is missing: the shell did not provision the workspace"
[ -f "$root/lean/lake-manifest.json" ] || die "missing lean/lake-manifest.json"

# The committed manifest is the resolution record the prewarm was built with.
# If a pin changes, the prewarmed workspace's manifest changes with it and this
# check fails, rather than letting the project silently resolve against a
# different closure than the one it was compiled with.
if [ -f "$lake_dir/workspace/lake-manifest.json" ]; then
  cat >"$tmp/manifest_check.py" <<'PY'
import json, sys
committed = json.load(open(sys.argv[1]))
prewarm = json.load(open(sys.argv[2]))

def shape(manifest):
    return sorted((entry["name"], entry["type"], entry.get("rev")) for entry in manifest["packages"])

problems = []
if committed.get("name") != prewarm.get("name"):
    problems.append(f"package name: committed {committed.get('name')}, prewarm {prewarm.get('name')}")
if shape(committed) != shape(prewarm):
    problems.append(f"package set differs: committed {shape(committed)}, prewarm {shape(prewarm)}")
for problem in problems:
    print(f"  manifest: {problem}")
raise SystemExit(1 if problems else 0)
PY
  python3 "$tmp/manifest_check.py" "$root/lean/lake-manifest.json" \
    "$lake_dir/workspace/lake-manifest.json" ||
    die "lean/lake-manifest.json has drifted from the prewarmed workspace's resolution record"
  note "committed lake-manifest.json matches the prewarmed resolution record"
else
  printf 'skip manifest drift check: %s/workspace/lake-manifest.json not provisioned\n' "$lake_dir"
fi

(
  cd "$root/lean"
  LAKE_NO_CACHE=1 lake build Generated.Oasis.Constants Generated.Oasis.Types \
    Generated.Oasis.Fields Generated.Oasis.Encodings Generated.Oasis.Choices
) >"$tmp/build.log" 2>&1 || die "building the generated modules failed: $(tail -5 "$tmp/build.log")"
note "generated modules build against the provisioned closure (remote cache disabled)"

# 4. The specification's mathlib surface resolves offline -------------------
# These imports mirror the `Prewarm` module in `flake.nix`: if the prewarm list
# loses a module the specification needs, this probe fails rather than letting
# the gap surface later as a slow lazy build.
cat >"$tmp/Probe.lean" <<'PROBE'
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Basic

/-- The aggregation bound the specification's later arguments rely on: the sum of
a filtered list is bounded by the sum of the whole list, over integers under a
non-negativity hypothesis. -/
example (values : List Int) (nonneg : ∀ value ∈ values, 0 ≤ value) :
    (values.filter (fun value => 0 ≤ value)).sum ≤ values.sum :=
  List.Sublist.sum_le_sum (List.filter_sublist (p := fun value : Int => 0 ≤ value)) nonneg
PROBE
(
  cd "$root/lean"
  LAKE_NO_CACHE=1 lake env lean "$tmp/Probe.lean"
) >"$tmp/probe.log" 2>&1 || die "mathlib probe failed: $(tail -5 "$tmp/probe.log")"
note "mathlib probe compiles offline against the prewarmed closure"

printf 's0_lean_environment: PASS\n'
