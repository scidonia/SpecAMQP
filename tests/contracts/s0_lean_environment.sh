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
#      offline, which is what every later `Spec` module depends on;
#   5. the packaged `amqp-leanin` dependency pins (LeanIn v0.36.0, sc_tls
#      v0.9.0, Lean 4.35.0), its committed 12-entry Git manifest without a
#      `«leanin-core»` entry, the writable materialised closure copy, the
#      package-local `«leanin-core»` path override and the build directory /
#      compatibility symlink all agree with the tracked pins and lockfile.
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

# 2b. Packaged dependency pins and materialised closure ---------------------
readonly pkg_root="$root/packages/amqp-leanin"
readonly pkg_lakefile="$pkg_root/lakefile.lean"
readonly pkg_manifest="$pkg_root/lake-manifest.json"
readonly pkg_lake="$pkg_root/.lake"
readonly pkg_packages="$pkg_lake/packages"
readonly leanin_rev="02b5feb520ee03e2a33eef7cb38591c84be6e70a"
readonly sc_tls_rev="d6496a88f9a08288b9fb418a40144095175deb86"
readonly specamqp_rev="314c92c662ae417261168dbf04cfe7fb7efc0932"
readonly mathlib_rev="56a005855ea17e0b0958f73ec801ae140b0a1679"

# The flake declares the pinned LeanIn v0.36.0, sc_tls v0.9.0 and Lean 4.35.0
# closure; the lockfile records the same upstream revisions.
leanin_label="$(
  sed -n 's/.*LeanIn runtime package v\([0-9][0-9.]*\).*/\1/p' "$root/flake.nix" | head -1
)"
flake_pins="$(
  python3 - "$root/flake.nix" <<'PY'
import re, sys

text = open(sys.argv[1], encoding="utf-8").read()

def need(match, what):
    if not match:
        print(f"missing {what}", file=sys.stderr)
        raise SystemExit(1)
    return match.group(1)

leanin = need(re.search(r'(?ms)^\s*leanin\s*=\s*\{\s*url\s*=\s*"([^"]+)"', text), "leanin input")
sc_tls = need(re.search(r'(?ms)^\s*sc_tls\s*=\s*\{\s*url\s*=\s*"([^"]+)"', text), "sc_tls input")
lean_version = need(re.search(r'(?ms)pname\s*=\s*"lean4";\s*version\s*=\s*"([^"]+)"', text), "leanDistribution version")
tarball = need(re.search(r'lean-([0-9]+\.[0-9]+\.[0-9]+)-linux\.tar\.zst', text), "Lean release tarball")
print(leanin)
print(sc_tls)
print(lean_version)
print(tarball)
PY
)" || die "cannot read the pinned Lean/LeanIn/sc_tls inputs from flake.nix"
flake_leanin_url="$(printf '%s\n' "$flake_pins" | sed -n '1p')"
flake_sc_tls_url="$(printf '%s\n' "$flake_pins" | sed -n '2p')"
flake_lean_version="$(printf '%s\n' "$flake_pins" | sed -n '3p')"
flake_tarball_version="$(printf '%s\n' "$flake_pins" | sed -n '4p')"

[ "$flake_leanin_url" = "github:scidonia/leanin/$leanin_rev" ] ||
  die "flake.nix pins LeanIn '$flake_leanin_url' (v${leanin_label:-unknown}); expected v0.36.0 at 'github:scidonia/leanin/$leanin_rev'"
[ "$flake_sc_tls_url" = "github:scidonia/sc-tls-lean/$sc_tls_rev" ] ||
  die "flake.nix pins sc_tls '$flake_sc_tls_url'; expected v0.9.0 at 'github:scidonia/sc-tls-lean/$sc_tls_rev'"
[ "$flake_lean_version" = "4.35.0" ] && [ "$flake_tarball_version" = "4.35.0" ] ||
  die "flake.nix pins Lean version '$flake_lean_version' (tarball '$flake_tarball_version'), expected '4.35.0'"
note "flake pins LeanIn v0.36.0 (${leanin_rev:0:12}), sc_tls v0.9.0 (${sc_tls_rev:0:12}) and Lean 4.35.0"

python3 - "$root/flake.lock" "$leanin_rev" "$sc_tls_rev" <<'PY' || die "flake.lock does not record the pinned LeanIn v0.36.0 and sc_tls v0.9.0 revisions"
import json, sys

lock_path, leanin_rev, sc_tls_rev = sys.argv[1:4]
lock = json.load(open(lock_path, encoding="utf-8"))
expected = (
    ("leanin", leanin_rev, "scidonia", "leanin"),
    ("sc_tls", sc_tls_rev, "scidonia", "sc-tls-lean"),
)
problems = []
for node, rev, owner, repo in expected:
    locked = lock.get("nodes", {}).get(node, {}).get("locked", {})
    if locked.get("rev") != rev:
        problems.append(f"{node} locked rev {locked.get('rev')!r}, expected {rev!r}")
    if locked.get("owner") != owner or locked.get("repo") != repo:
        problems.append(f"{node} locked repo {locked.get('owner')!r}/{locked.get('repo')!r}, expected {owner!r}/{repo!r}")
if problems:
    print("\n".join(problems), file=sys.stderr)
    raise SystemExit(1)
PY
note "flake.lock records LeanIn ${leanin_rev:0:12} and sc_tls ${sc_tls_rev:0:12}"

[ -f "$pkg_lakefile" ] || die "missing packages/amqp-leanin/lakefile.lean"
if grep -Fq "../../lean" "$pkg_lakefile" || grep -Fq "lean/.lake" "$pkg_lakefile"; then
  die "packages/amqp-leanin/lakefile.lean still names a relative path into lean/.lake"
fi
lakefile_requires="$(
  python3 - "$pkg_lakefile" "$leanin_rev" "$sc_tls_rev" "$specamqp_rev" "$mathlib_rev" <<'PY'
import re, sys

path, leanin, sc_tls, specamqp, mathlib = sys.argv[1:6]
text = open(path, encoding="utf-8").read()
expected = {
    "leanin": ("https://github.com/scidonia/leanin", leanin, None),
    "tls": ("https://github.com/scidonia/sc-tls-lean", sc_tls, None),
    "specamqp": ("https://github.com/scidonia/specamqp", specamqp, "lean"),
    "mathlib": ("https://github.com/leanprover-community/mathlib4", mathlib, None),
}
pattern = re.compile(
    r'(?m)^\s*require\s+(?P<name>«[^»]+»|[A-Za-z0-9_]+)\s+from\s+git\s+"(?P<url>[^"]+)"\s+@\s+"(?P<rev>[^"]+)"(?:\s*/\s*"(?P<subdir>[^"]+)")?\s*$'
)
found = []
problems = []
for match in pattern.finditer(text):
    name = match.group("name")
    plain = name.strip("«»")
    if plain == "leanin-core":
        problems.append(f"direct require «leanin-core» at offset {match.start()}")
    found.append((match.start(), plain, match.group("url"), match.group("rev"), match.group("subdir")))
seen = {}
for pos, plain, url, rev, subdir in found:
    if plain in expected:
        if plain in seen:
            problems.append(f"duplicate direct Git require for {plain}")
        seen[plain] = (pos, (url, rev, subdir))
        if (url, rev, subdir) != expected[plain]:
            problems.append(f"require {plain}: got {(url, rev, subdir)!r}, expected {expected[plain]!r}")
missing = sorted(set(expected) - set(seen))
if missing:
    problems.append(f"missing direct Git requires: {', '.join(missing)}")
order = [plain for _, plain, *_ in found if plain in expected]
if order and order[-1] != "mathlib":
    problems.append(f"mathlib must be the last direct Git requirement, got order {order}")
if problems:
    print("\n".join(problems), file=sys.stderr)
    raise SystemExit(1)
print(",".join(f"{plain}@{seen[plain][1][1][:12]}" for plain in order))
PY
)" || die "packages/amqp-leanin/lakefile.lean does not declare the pinned direct Git requires (leanin, tls, specamqp, mathlib last; no direct «leanin-core»)"
note "package lakefile requires $lakefile_requires (no direct «leanin-core»)"

[ -f "$pkg_manifest" ] || die "missing packages/amqp-leanin/lake-manifest.json"
if grep -Fq "../../lean" "$pkg_manifest" || grep -Fq "lean/.lake" "$pkg_manifest"; then
  die "packages/amqp-leanin/lake-manifest.json still names a relative path into lean/.lake"
fi
manifest_entries="$(
  python3 - "$pkg_manifest" "$leanin_rev" "$sc_tls_rev" "$specamqp_rev" "$mathlib_rev" <<'PY'
import json, re, sys

path, leanin, sc_tls, specamqp, mathlib = sys.argv[1:6]
raw = open(path, encoding="utf-8").read()
manifest = json.loads(raw)
expected = {
    "leanin": ("https://github.com/scidonia/leanin", leanin, None),
    "tls": ("https://github.com/scidonia/sc-tls-lean", sc_tls, None),
    "specamqp": ("https://github.com/scidonia/specamqp", specamqp, "lean"),
    "mathlib": ("https://github.com/leanprover-community/mathlib4", mathlib, None),
    "plausible": ("https://github.com/leanprover-community/plausible", "dfa4f38190d07c37e315953e08b90fe2d95b3c24", None),
    "LeanSearchClient": ("https://github.com/leanprover-community/LeanSearchClient", "d6b4c7be5be75ec4917c873ac50c756dc1436372", None),
    "importGraph": ("https://github.com/leanprover-community/import-graph", "a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93", None),
    "proofwidgets": ("https://github.com/leanprover-community/ProofWidgets4", "df72b022e558978a1c50264cfc4d7fec86fa8e04", None),
    "aesop": ("https://github.com/leanprover-community/aesop", "4a174c490d8707121c4a9290800489f105d85e07", None),
    "Qq": ("https://github.com/leanprover-community/quote4", "dce0ad79c486cb1fb504af04f953c3466b0c6db8", None),
    "batteries": ("https://github.com/leanprover-community/batteries", "66e469188fe07963e5cf666c7d4433f45b8131c5", None),
    "Cli": ("https://github.com/leanprover/lean4-cli", "c24fe6078c630e89b489bffe59b3e20ac30d12c8", None),
}
problems = []
if manifest.get("version") != "1.3.0":
    problems.append(f"version {manifest.get('version')!r}, expected '1.3.0'")
if manifest.get("packagesDir") != ".lake/packages":
    problems.append(f"packagesDir {manifest.get('packagesDir')!r}, expected '.lake/packages'")
packages = manifest.get("packages", [])
if len(packages) != 12:
    problems.append(f"{len(packages)} package entries, expected 12")
by_name = {}
for entry in packages:
    name = entry.get("name")
    plain = str(name).strip("«»") if name is not None else ""
    if plain == "leanin-core":
        problems.append(f"committed manifest carries a {name!r} entry of type {entry.get('type')!r}")
    if entry.get("type") != "git":
        problems.append(f"entry {name!r} has type {entry.get('type')!r}, expected 'git'")
        continue
    if not re.fullmatch(r"[0-9a-f]{40}", str(entry.get("rev", ""))):
        problems.append(f"entry {name!r} rev {entry.get('rev')!r} is not a full 40-hex commit")
    by_name[name] = entry
for name, (url, rev, subdir) in expected.items():
    entry = by_name.get(name)
    if entry is None:
        problems.append(f"missing required Git entry {name!r}")
        continue
    if entry.get("url") != url:
        problems.append(f"entry {name!r} url {entry.get('url')!r}, expected {url!r}")
    if entry.get("rev") != rev:
        problems.append(f"entry {name!r} rev {entry.get('rev')!r}, expected {rev!r}")
    if entry.get("subDir") != subdir:
        problems.append(f"entry {name!r} subDir {entry.get('subDir')!r}, expected {subdir!r}")
extra = sorted(set(by_name) - set(expected))
if extra:
    problems.append(f"unexpected Git entries: {', '.join(map(str, extra))}")
if problems:
    print("\n".join(problems), file=sys.stderr)
    raise SystemExit(1)
for entry in packages:
    print("\t".join([
        str(entry["name"]),
        str(entry["url"]),
        str(entry["rev"]),
        "" if entry.get("subDir") is None else str(entry["subDir"]),
    ]))
PY
)" || die "packages/amqp-leanin/lake-manifest.json does not record the 12 pinned Git entries without «leanin-core»"
note "committed manifest lists 12 required Git entries (same query finds leanin, tls, specamqp, mathlib) and no «leanin-core» entry"

readonly closure_dir="$pkg_packages"
[ -d "$closure_dir" ] ||
  die "packages/amqp-leanin/.lake/packages is missing: the shell did not stage the writable closure"
closure_real="$(realpath "$closure_dir")"
while IFS=$'\t' read -r name url rev subdir; do
  [ -n "$name" ] || continue
  dir_name="${name//«/}"
  dir_name="${dir_name//»/}"
  repo="$closure_dir/$dir_name"
  [ ! -L "$repo" ] ||
    die "materialised closure repo $repo is a symlink, expected a writable copy under the package"
  [ -d "$repo" ] || die "materialised closure repo $repo is missing"
  [ -w "$repo" ] || die "materialised closure repo $repo is not writable"
  [ -d "$repo/.git" ] || die "materialised closure repo $repo has no .git directory"
  [ -w "$repo/.git" ] || die "materialised closure repo $repo/.git is not writable"
  repo_real="$(realpath "$repo")"
  [ "$repo_real" = "$closure_real/$dir_name" ] ||
    die "materialised closure repo $repo resolves to $repo_real, outside the package-local writable copy $closure_real"
  actual_rev="$(git -C "$repo" rev-parse HEAD 2>/dev/null)" ||
    die "cannot read HEAD of materialised closure repo $repo"
  [ "$actual_rev" = "$rev" ] ||
    die "materialised closure repo $dir_name has HEAD $actual_rev, expected manifest rev $rev"
  actual_url="$(git -C "$repo" remote get-url origin 2>/dev/null)" ||
    die "cannot read origin URL of materialised closure repo $repo"
  [ "$actual_url" = "$url" ] ||
    die "materialised closure repo $dir_name has origin $actual_url, expected manifest URL $url"
  git -C "$repo" diff --exit-code HEAD >/dev/null 2>&1 ||
    die "materialised closure repo $dir_name has local changes (git diff --exit-code HEAD failed)"
done <<<"$manifest_entries"

readonly leanin_repo="$closure_dir/leanin"
[ "$(git -C "$leanin_repo" rev-parse HEAD)" = "$leanin_rev" ] ||
  die "materialised leanin checkout HEAD is $(git -C "$leanin_repo" rev-parse HEAD), expected v0.36.0 at $leanin_rev"
[ "$(git -C "$leanin_repo" remote get-url origin)" = "https://github.com/scidonia/leanin" ] ||
  die "materialised leanin checkout origin is $(git -C "$leanin_repo" remote get-url origin), expected 'https://github.com/scidonia/leanin'"
[ -f "$leanin_repo/leanin-core/lakefile.lean" ] ||
  die "materialised leanin checkout lacks its sibling leanin-core/lakefile.lean"
[ ! -e "$closure_dir/leanin-core" ] ||
  die "top-level leanin-core checkout exists under packages/amqp-leanin/.lake/packages; expected only the sibling inside the leanin checkout"
note "materialised closure copy has all 12 manifest Git repos writable under .lake/packages with matching HEAD/origin and a clean index; leanin carries its sibling leanin-core"

override_file="$pkg_lake/package-overrides.json"
[ -f "$override_file" ] ||
  die "missing packages/amqp-leanin/.lake/package-overrides.json: the shell did not install the «leanin-core» path override"
override_dir_relative="$(
  python3 - "$override_file" "$leanin_repo/lake-manifest.json" <<'PY'
import json, sys

override_path, leanin_manifest_path = sys.argv[1:3]
override = json.load(open(override_path, encoding="utf-8"))
leanin = json.load(open(leanin_manifest_path, encoding="utf-8"))
problems = []
if override.get("schemaVersion") != "1.3.0":
    problems.append(f"schemaVersion {override.get('schemaVersion')!r}, expected '1.3.0'")
core_pins = [e for e in leanin.get("packages", []) if e.get("name") == "«leanin-core»"]
entries = override.get("packages", [])
if len(entries) != 1:
    problems.append(f"override has {len(entries)} package entries, expected 1")
else:
    entry = entries[0]
    if entry.get("name") != "«leanin-core»":
        problems.append(f"override entry name {entry.get('name')!r}, expected '«leanin-core»'")
    if entry.get("type") != "path":
        problems.append(f"override entry type {entry.get('type')!r}, expected 'path'")
    if entry.get("inherited") is not True:
        problems.append(f"override entry inherited {entry.get('inherited')!r}, expected true")
    if entry.get("dir") != ".lake/packages/leanin/leanin-core":
        problems.append(f"override entry dir {entry.get('dir')!r}, expected '.lake/packages/leanin/leanin-core'")
    if len(core_pins) != 1:
        problems.append(f"pinned leanin manifest has {len(core_pins)} «leanin-core» entries, expected 1")
    else:
        pin = core_pins[0]
        if pin.get("type") != "path":
            problems.append(f"pinned leanin «leanin-core» entry has type {pin.get('type')!r}, expected 'path'")
        if pin.get("dir") != "leanin-core":
            problems.append(f"pinned leanin «leanin-core» entry dir {pin.get('dir')!r}, expected 'leanin-core'")
        pinned_dir = f".lake/packages/leanin/{pin.get('dir')}"
        if entry.get("dir") != pinned_dir:
            problems.append(f"override dir {entry.get('dir')!r} does not match the pinned leanin sibling path {pinned_dir!r}")
        if entry.get("configFile") != pin.get("configFile"):
            problems.append(f"override configFile {entry.get('configFile')!r} does not match pinned leanin entry {pin.get('configFile')!r}")
if problems:
    print("\n".join(problems), file=sys.stderr)
    raise SystemExit(1)
print(entries[0]["dir"])
PY
)" || die "packages/amqp-leanin/.lake/package-overrides.json does not carry the inherited «leanin-core» path entry derived from the pinned LeanIn checkout"
readonly core_dir="$pkg_root/$override_dir_relative"
[ -d "$core_dir" ] ||
  die "override «leanin-core» path $core_dir does not resolve to a directory"
[ -w "$core_dir" ] ||
  die "override «leanin-core» path $core_dir is not writable"
[ -f "$core_dir/lakefile.lean" ] ||
  die "override «leanin-core» path $core_dir has no lakefile.lean"
[ -w "$core_dir/lakefile.lean" ] ||
  die "override «leanin-core» lakefile $core_dir/lakefile.lean is not writable"
core_real="$(realpath "$core_dir")"
leanin_real="$(realpath "$leanin_repo")"
case "$core_real" in
  "$leanin_real"/*) ;;
  *) die "override «leanin-core» resolves to $core_real, outside the pinned leanin checkout $leanin_real" ;;
esac
note "package-local «leanin-core» override resolves to $core_real inside the pinned leanin checkout (writable)"

[ -d "$pkg_lake/build" ] ||
  die "packages/amqp-leanin/.lake/build is missing: the shell did not provision the package build directory"
[ -w "$pkg_lake/build" ] ||
  die "packages/amqp-leanin/.lake/build is not writable"
compat_link="$root/lean/.lake/amqp-leanin/build"
[ -L "$compat_link" ] ||
  die "lean/.lake/amqp-leanin/build is not the compatibility symlink"
compat_target="$(realpath "$compat_link" 2>/dev/null || true)"
build_real="$(realpath "$pkg_lake/build")"
[ -n "$compat_target" ] && [ "$compat_target" = "$build_real" ] ||
  die "lean/.lake/amqp-leanin/build resolves to '${compat_target:-<unresolved>}', expected $build_real"
note "package build directory is writable and lean/.lake/amqp-leanin/build resolves to it"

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
