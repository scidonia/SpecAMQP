#!/usr/bin/env bash
# The aggregate gate for the specification and the LeanIn client.
#
#   nix develop -c bash scripts/gate.sh
#
# Runs the root contract suite, the endpoint evidence, the proof-integrity
# gate, and the LeanIn package build when the package exists. The root build
# and contracts stay in the compiler-only `spec` shell; the package build runs
# in the `leanin` shell because its native inputs are required. Live brokers
# are not part of this gate; their runs are recorded off-gate.
#
# `--external-only` runs the external package-route contract instead: an
# independent Lake project outside the repository requires `«amqp-leanin»` by
# its documented https URL, `packages/amqp-leanin` subdirectory and
# `amqp-leanin-v0.1.0` tag through local Git transport, then builds and runs
# the sender loopback contract in both fresh-update and consumer-manifest
# modes. It must be run inside the pinned `leanin` shell.
set -euo pipefail

readonly root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$root"

export LAKE_NO_CACHE=1

external_only=0
for arg in "$@"; do
  case "$arg" in
    --external-only) external_only=1 ;;
    *)
      printf 'gate: unknown argument: %s\n' "$arg" >&2
      exit 2
      ;;
  esac
done

printf 'gate: revision %s\n' "$(git rev-parse HEAD 2>/dev/null || printf 'working tree')"
printf 'gate: changed paths %s\n' "$(git status --porcelain 2>/dev/null | wc -l)"

run() {
  printf '\n== %s\n' "$*"
  "$@"
}

if [ "$external_only" = 1 ]; then
  ext_fail() {
    printf 'external: FAIL: %s\n' "$1" >&2
    exit 1
  }

  # Mathlib's `post_update` hook fetches precompiled files from its cache server
  # unless this switch is set. This contract runs offline, so skip that fetch;
  # LAKE_NO_CACHE=1 is already exported for the build itself.
  export MATHLIB_NO_CACHE_ON_UPDATE=1

  : "${TMPDIR:=/tmp}"
  readonly external_root="$(mktemp -d "$TMPDIR/specamqp-external.XXXXXX")"
  cleanup_external() { rm -rf "$external_root"; }
  trap cleanup_external EXIT

  closure="${SPECAMQP_LEANIN_PACKAGES:-}"
  if [ -n "$closure" ]; then
    [ -d "$closure" ] ||
      ext_fail "SPECAMQP_LEANIN_PACKAGES='$closure' is not a directory"
  fi

  # The repaired closure repositories are shallow. Lake's offline fast path
  # accepts an existing repository whose HEAD and origin already match the
  # manifest, but a fetch from a shallow local repository loops under
  # `--filter=tree:0`. Seed each external project's `.lake/packages` with
  # writable copies of the 12 pinned closure repositories so Lake takes its
  # no-fetch fast path for them; `amqp-leanin` itself is still fetched by tag
  # from the non-shallow local snapshot mirror below.
  seed_closure_packages() {
    local project="$1" dir
    [ -n "$closure" ] || return 0
    mkdir -p "$project/.lake/packages" ||
      ext_fail "cannot create $project/.lake/packages"
    for dir in \
      leanin tls specamqp mathlib plausible LeanSearchClient \
      importGraph proofwidgets aesop Qq batteries Cli; do
      [ -d "$closure/$dir" ] ||
        ext_fail "SPECAMQP_LEANIN_PACKAGES is missing repository $closure/$dir"
      rm -rf "$project/.lake/packages/$dir"
      cp -a "$closure/$dir" "$project/.lake/packages/$dir" ||
        ext_fail "cannot copy closure repository $closure/$dir into $project/.lake/packages"
      chmod -R u+w "$project/.lake/packages/$dir" ||
        ext_fail "cannot make $project/.lake/packages/$dir writable"
    done
    printf 'external: seeded 12 writable pinned closure repositories into %s/.lake/packages\n' "$project"
  }

  # The mirror's tag must point at the exact committed revision on a committed
  # branch; SPECAMQP_EXTERNAL_SNAPSHOT_REPO/REV let an isolated evidence run
  # substitute a frozen snapshot commit without touching the repository.
  snapshot_repo="${SPECAMQP_EXTERNAL_SNAPSHOT_REPO:-$root}"
  snapshot_rev="${SPECAMQP_EXTERNAL_SNAPSHOT_REV:-HEAD}"
  snapshot_commit="$(git -C "$snapshot_repo" rev-parse --verify "${snapshot_rev}^{commit}" 2>/dev/null)" ||
    ext_fail "cannot resolve snapshot revision '$snapshot_rev' in '$snapshot_repo' (set SPECAMQP_EXTERNAL_SNAPSHOT_REPO and SPECAMQP_EXTERNAL_SNAPSHOT_REV to a frozen snapshot repository)"
  if [ -z "${SPECAMQP_EXTERNAL_SNAPSHOT_REPO:-}" ] &&
     [ -n "$(git -C "$root" status --porcelain 2>/dev/null)" ]; then
    printf 'external: note: worktree is dirty; mirror tags committed HEAD %s only\n' "$snapshot_commit"
  fi
  printf 'external: snapshot commit %s from %s@%s\n' "$snapshot_commit" "$snapshot_repo" "$snapshot_rev"

  readonly external_mirror="$external_root/mirror/specamqp"
  mkdir -p "$external_root/mirror"
  git init --bare -q "$external_mirror" ||
    ext_fail "cannot create the local specamqp mirror"

  readonly external_gitconfig="$external_root/gitconfig"
  {
    printf '[safe]\n\tdirectory = *\n'
    printf '[maintenance]\n\tauto = false\n'
    printf '[gc]\n\tauto = 0\n'
    printf '[url "file://%s"]\n\tinsteadOf = https://github.com/scidonia/specamqp\n' "$external_mirror"
    if [ -n "$closure" ]; then
      for mapping in \
        "leanin https://github.com/scidonia/leanin" \
        "tls https://github.com/scidonia/sc-tls-lean" \
        "mathlib https://github.com/leanprover-community/mathlib4" \
        "plausible https://github.com/leanprover-community/plausible" \
        "LeanSearchClient https://github.com/leanprover-community/LeanSearchClient" \
        "importGraph https://github.com/leanprover-community/import-graph" \
        "proofwidgets https://github.com/leanprover-community/ProofWidgets4" \
        "aesop https://github.com/leanprover-community/aesop" \
        "Qq https://github.com/leanprover-community/quote4" \
        "batteries https://github.com/leanprover-community/batteries" \
        "Cli https://github.com/leanprover/lean4-cli"; do
        dir="${mapping%% *}"
        url="${mapping#* }"
        [ -d "$closure/$dir" ] ||
          ext_fail "SPECAMQP_LEANIN_PACKAGES is missing repository $closure/$dir"
        printf '[url "file://%s/%s"]\n\tinsteadOf = %s\n' "$closure" "$dir" "$url"
      done
    else
      # Without the pinned closure (a pre-B7 base copy), still map every pinned
      # URL to local transport so the external project can never reach the
      # network while its missing relative path dependency fails the build.
      for url in \
        "https://github.com/scidonia/leanin" \
        "https://github.com/scidonia/sc-tls-lean" \
        "https://github.com/leanprover-community/mathlib4" \
        "https://github.com/leanprover-community/plausible" \
        "https://github.com/leanprover-community/LeanSearchClient" \
        "https://github.com/leanprover-community/import-graph" \
        "https://github.com/leanprover-community/ProofWidgets4" \
        "https://github.com/leanprover-community/aesop" \
        "https://github.com/leanprover-community/quote4" \
        "https://github.com/leanprover-community/batteries" \
        "https://github.com/leanprover/lean4-cli"; do
        printf '[url "file://%s"]\n\tinsteadOf = %s\n' "$external_mirror" "$url"
      done
    fi
  } >"$external_gitconfig" || ext_fail "cannot write the external Git configuration"

  export GIT_CONFIG_GLOBAL="$external_gitconfig"
  export GIT_CONFIG_NOSYSTEM=1

  git -C "$snapshot_repo" push -q "$external_mirror" \
    "$snapshot_commit:refs/heads/b7-external-snapshot" ||
    ext_fail "cannot import snapshot commit $snapshot_commit into the local mirror"
  git -C "$external_mirror" symbolic-ref HEAD refs/heads/b7-external-snapshot ||
    ext_fail "cannot set the mirror HEAD"
  git -C "$external_mirror" update-ref refs/tags/amqp-leanin-v0.1.0 "$snapshot_commit" ||
    ext_fail "cannot tag snapshot commit in the local mirror"
  git -C "$external_mirror" cat-file -e \
    '314c92c662ae417261168dbf04cfe7fb7efc0932^{commit}' 2>/dev/null ||
    ext_fail "snapshot history does not contain the pinned specamqp commit 314c92c662ae417261168dbf04cfe7fb7efc0932; the mirror cannot serve the specamqp dependency"
  # A ref tip at the pinned revision lets Lake's exact-SHA fetch reach it.
  git -C "$external_mirror" update-ref refs/tags/pin-specamqp \
    314c92c662ae417261168dbf04cfe7fb7efc0932 ||
    ext_fail "cannot expose the pinned specamqp commit in the local mirror"
  [ "$(git -C "$external_mirror" rev-parse --verify 'refs/tags/amqp-leanin-v0.1.0^{commit}')" = "$snapshot_commit" ] ||
    ext_fail "mirror tag amqp-leanin-v0.1.0 does not resolve to snapshot commit $snapshot_commit"
  printf 'external: mirror tag amqp-leanin-v0.1.0 -> %s\n' "$snapshot_commit"

  check_external_manifest() {
    local label="$1" project="$2" manifest="$3"
    python3 - "$label" "$project" "$manifest" "$snapshot_commit" "$root" <<'PY'
import json, os, sys

label, project, manifest_path, snapshot_commit, repo_root = sys.argv[1:6]
raw = open(manifest_path, encoding="utf-8").read()
manifest = json.loads(raw)
expected = {
    "leanin": ("https://github.com/scidonia/leanin", "8fd028ee28d00368e40c2fcfad1c31258f4ef099", None),
    "tls": ("https://github.com/scidonia/sc-tls-lean", "d6496a88f9a08288b9fb418a40144095175deb86", None),
    "specamqp": ("https://github.com/scidonia/specamqp", "314c92c662ae417261168dbf04cfe7fb7efc0932", "lean"),
    "mathlib": ("https://github.com/leanprover-community/mathlib4", "56a005855ea17e0b0958f73ec801ae140b0a1679", None),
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
packages = manifest.get("packages", [])
git_entries = {}
path_entries = []
for entry in packages:
    if entry.get("type") == "git":
        git_entries[entry.get("name")] = entry
    elif entry.get("type") == "path":
        path_entries.append(entry)
    else:
        problems.append(f"unexpected package entry type {entry.get('type')!r} for {entry.get('name')!r}")
amqp = git_entries.get("«amqp-leanin»")
if amqp is None:
    problems.append("manifest has no «amqp-leanin» Git entry")
else:
    if amqp.get("url") != "https://github.com/scidonia/specamqp":
        problems.append(f"«amqp-leanin» url {amqp.get('url')!r}, expected 'https://github.com/scidonia/specamqp'")
    if amqp.get("subDir") != "packages/amqp-leanin":
        problems.append(f"«amqp-leanin» subDir {amqp.get('subDir')!r}, expected 'packages/amqp-leanin'")
    if amqp.get("rev") != snapshot_commit:
        problems.append(f"«amqp-leanin» rev {amqp.get('rev')!r}, expected snapshot commit {snapshot_commit!r}")
    if amqp.get("inputRev") != "amqp-leanin-v0.1.0":
        problems.append(f"«amqp-leanin» inputRev {amqp.get('inputRev')!r}, expected 'amqp-leanin-v0.1.0'")
for name, (url, rev, subdir) in expected.items():
    entry = git_entries.get(name)
    if entry is None:
        problems.append(f"missing pinned closure Git entry {name!r}")
        continue
    if entry.get("url") != url:
        problems.append(f"closure entry {name!r} url {entry.get('url')!r}, expected {url!r}")
    if entry.get("rev") != rev:
        problems.append(f"closure entry {name!r} rev {entry.get('rev')!r}, expected {rev!r}")
    if entry.get("subDir") != subdir:
        problems.append(f"closure entry {name!r} subDir {entry.get('subDir')!r}, expected {subdir!r}")
extra_git = sorted(set(git_entries) - set(expected) - {"«amqp-leanin»"})
if extra_git:
    problems.append(f"unexpected Git entries: {', '.join(map(str, extra_git))}")
if len(git_entries) != 13:
    problems.append(f"{len(git_entries)} Git entries, expected 13 (amqp-leanin + 12 pinned closure entries)")
if len(path_entries) != 1:
    problems.append(f"{len(path_entries)} path entries, expected only the inherited «leanin-core» entry")
else:
    entry = path_entries[0]
    if entry.get("name") != "«leanin-core»":
        problems.append(f"path entry name {entry.get('name')!r}, expected '«leanin-core»'")
    if entry.get("inherited") is not True:
        problems.append(f"path entry inherited {entry.get('inherited')!r}, expected true")
    if entry.get("dir") != ".lake/packages/leanin/leanin-core":
        problems.append(f"path entry dir {entry.get('dir')!r}, expected '.lake/packages/leanin/leanin-core'")
    resolved = os.path.realpath(os.path.join(project, str(entry.get("dir", ""))))
    leanin_root = os.path.realpath(os.path.join(project, ".lake", "packages", "leanin"))
    if not os.path.isdir(resolved):
        problems.append(f"«leanin-core» path entry {entry.get('dir')!r} does not resolve to a directory")
    if not os.path.isfile(os.path.join(resolved, "lakefile.lean")):
        problems.append(f"«leanin-core» path entry {resolved} has no lakefile.lean")
    if not (resolved == leanin_root or resolved.startswith(leanin_root + os.sep)):
        problems.append(f"«leanin-core» dir resolves to {resolved}, outside the materialised leanin checkout {leanin_root}")
    for needle in ("lean/.lake", "../../lean"):
        if needle in str(entry.get("dir", "")):
            problems.append(f"«leanin-core» path entry dir {entry.get('dir')!r} names a repository-relative path")
for needle in (os.path.join(os.path.realpath(repo_root), "lean", ".lake"), "../../lean/.lake"):
    if needle in raw:
        problems.append(f"manifest contains a repository path {needle!r}")
if problems:
    for problem in problems:
        print(f"{label}: {problem}", file=sys.stderr)
    raise SystemExit(1)
print(f"external: {label}: manifest records «amqp-leanin» git {amqp.get('inputRev')} -> {amqp.get('rev')}, "
      f"12 pinned closure Git entries, and inherited «leanin-core» path dir {path_entries[0].get('dir')}")
PY
  }

  run_sender_scenario() {
    local label="$1" package_root="$2" id="$3"
    local output="$external_root/$label-$id.out"
    local status=0
    printf '\nexternal: %s: %s\n' "$label" "$id"
    (
      cd "$package_root/tests/sender" || exit 2
      case "$id" in
        SE1)
          env -u LD_LIBRARY_PATH \
            AMQP_LEANIN_POLICY_NAME=B6-SYNTHETIC \
            AMQP_LEANIN_POLICY_KEY=B6-SYNTHETIC-KEY \
            "$package_root/.lake/build/bin/amqp-leanin-sender-contract" "$id"
          ;;
        *)
          env -u LD_LIBRARY_PATH -u AMQP_LEANIN_POLICY_NAME -u AMQP_LEANIN_POLICY_KEY \
            "$package_root/.lake/build/bin/amqp-leanin-sender-contract" "$id"
          ;;
      esac
    ) >"$output" 2>&1 || status=$?
    cat "$output"
    if [ "$status" -ne 0 ]; then
      ext_fail "$label: $id exited $status"
    fi
    if ! grep -qx "$id: pass" "$output"; then
      ext_fail "$label: $id exited 0 without '$id: pass'"
    fi
    printf 'external: %s: %s: pass\n' "$label" "$id"
  }

  readonly mode1="$external_root/mode1"
  mkdir -p "$mode1"
  cat >"$mode1/lakefile.lean" <<'LAKEFILE'
import Lake
open Lake DSL

package «external-probe» where
  fixedToolchain := true

require «amqp-leanin» from git "https://github.com/scidonia/specamqp" @ "amqp-leanin-v0.1.0" / "packages/amqp-leanin"

@[default_target] lean_lib ExternalProbe
LAKEFILE
  cat >"$mode1/ExternalProbe.lean" <<'LEAN'
import AmqpLeanIn

def externalProbe : String := "amqp-leanin"
LEAN
  cat >"$mode1/lean-toolchain" <<'TOOLCHAIN'
leanprover/lean4:v4.35.0
TOOLCHAIN
  git -C "$mode1" init -q
  git -C "$mode1" add lakefile.lean ExternalProbe.lean lean-toolchain
  git -C "$mode1" -c user.name="SpecAMQP external probe" \
    -c user.email="external@specamqp.invalid" \
    commit -q -m "external amqp-leanin consumer"
  seed_closure_packages "$mode1"

  printf '\nexternal: mode 1 (fresh project: lake update + lake build + SE1-SE3)\n'
  ( cd "$mode1" && LAKE_NO_CACHE=1 lake update ) ||
    ext_fail "mode 1: lake update failed for the independent external project"
  check_external_manifest "mode 1" "$mode1" "$mode1/lake-manifest.json" ||
    ext_fail "mode 1: root manifest does not satisfy the external route contract"
  git -C "$mode1" add lake-manifest.json
  git -C "$mode1" -c user.name="SpecAMQP external probe" \
    -c user.email="external@specamqp.invalid" \
    commit -q -m "external amqp-leanin consumer manifest"
  ( cd "$mode1" && LAKE_NO_CACHE=1 lake build ) ||
    ext_fail "mode 1: lake build failed"
  ( cd "$mode1" && LAKE_NO_CACHE=1 lake build amqp-leanin-sender-contract ) ||
    ext_fail "mode 1: building amqp-leanin-sender-contract failed"
  readonly mode1_package="$mode1/.lake/packages/amqp-leanin/packages/amqp-leanin"
  [ -x "$mode1_package/.lake/build/bin/amqp-leanin-sender-contract" ] ||
    ext_fail "mode 1: amqp-leanin-sender-contract is missing under $mode1_package/.lake/build/bin"
  for id in SE1 SE2 SE3; do
    run_sender_scenario mode1 "$mode1_package" "$id"
  done

  readonly mode2="$external_root/mode2"
  git -c user.name="SpecAMQP external probe" \
    -c user.email="external@specamqp.invalid" \
    clone -q "$mode1" "$mode2" ||
    ext_fail "mode 2: cannot create the clean clone with the consumer's committed manifest"
  [ ! -d "$mode2/.lake" ] ||
    ext_fail "mode 2: clean clone unexpectedly carries .lake"
  sha256_file() {
    python3 -c 'import hashlib, sys; print(hashlib.sha256(open(sys.argv[1], "rb").read()).hexdigest())' "$1"
  }
  mode1_manifest_hash="$(sha256_file "$mode1/lake-manifest.json")" ||
    ext_fail "mode 2: cannot hash the consumer manifest"
  mode2_manifest_before="$(sha256_file "$mode2/lake-manifest.json")" ||
    ext_fail "mode 2: cannot hash the clone manifest"
  [ "$mode1_manifest_hash" = "$mode2_manifest_before" ] ||
    ext_fail "mode 2: clean clone does not carry the consumer's committed manifest"
  seed_closure_packages "$mode2"

  printf '\nexternal: mode 2 (clean clone with committed manifest: lake build only, no lake update)\n'
  ( cd "$mode2" && LAKE_NO_CACHE=1 lake build ) ||
    ext_fail "mode 2: lake build failed"
  ( cd "$mode2" && LAKE_NO_CACHE=1 lake build amqp-leanin-sender-contract ) ||
    ext_fail "mode 2: building amqp-leanin-sender-contract failed"
  mode2_manifest_after="$(sha256_file "$mode2/lake-manifest.json")" ||
    ext_fail "mode 2: cannot hash the built manifest"
  [ "$mode2_manifest_before" = "$mode2_manifest_after" ] ||
    ext_fail "mode 2: lake build rewrote the committed consumer manifest"
  [ -z "$(git -C "$mode2" status --porcelain -- lake-manifest.json 2>/dev/null)" ] ||
    ext_fail "mode 2: committed consumer manifest differs from the clone's committed bytes"
  check_external_manifest "mode 2" "$mode2" "$mode2/lake-manifest.json" ||
    ext_fail "mode 2: root manifest does not satisfy the external route contract"
  readonly mode2_package="$mode2/.lake/packages/amqp-leanin/packages/amqp-leanin"
  [ -x "$mode2_package/.lake/build/bin/amqp-leanin-sender-contract" ] ||
    ext_fail "mode 2: amqp-leanin-sender-contract is missing under $mode2_package/.lake/build/bin"
  [ -f "$mode2/.lake/packages/leanin/leanin-core/lakefile.lean" ] ||
    ext_fail "mode 2: «leanin-core» did not resolve inside the materialised leanin checkout"
  for id in SE1 SE2 SE3; do
    run_sender_scenario mode2 "$mode2_package" "$id"
  done

  printf '\nexternal: PASS\n'
  exit 0
fi

( cd lean && run lake build )

for contract in \
  tests/contracts/s0_sources_ledger.sh \
  tests/contracts/s0_tables_fidelity.sh \
  tests/contracts/s0_lean_environment.sh \
  tests/contracts/s0_vector_citations.sh \
  tests/contracts/s0_generator_fidelity.sh \
  tests/contracts/s1_proof_integrity.sh \
  tests/contracts/s1_ref_vectors.sh \
  tests/contracts/s1_differential.sh \
  tests/contracts/value_boundaries.sh \
  tests/contracts/value_class_agreement.sh \
  tests/contracts/s2_frame_vectors.sh \
  tests/contracts/s3_exchanges.sh \
  tests/contracts/s4_flow.sh \
  tests/contracts/s5_messages.sh \
  tests/contracts/s6_transactions.sh \
  tests/contracts/s7_sasl.sh \
  tests/contracts/r1_transport_shell.sh \
  tests/contracts/r2_endpoint_shell.sh \
  tests/contracts/r4_wire_differential.sh
do
  case "$contract" in
    tests/contracts/r2_endpoint_shell.sh)
      # r1's loopback servers outlive the r1 contract and occupy 47300-51300;
      # scanning a pid-derived base there reports a false port collision.
      SPECAMQP_ENDPOINT_PORT_BASE=52000 SPECAMQP_ENDPOINT_PORT_ATTEMPTS=80 \
        run bash "$contract"
      ;;
    *)
      run bash "$contract"
      ;;
  esac
done

# The client applications are root build outputs, not gate scripts; run their
# entry points so the documented client evidence is reproducible. The peer is
# the specification's own machine - no socket, no live broker.
(
  cd lean
 for test in Client/Test/Message.lean Client/Test/Connection.lean \
 Client/Test/RabbitMQ.lean Client/Test/ServiceBus.lean \
 Client/Test/Transfer.lean Client/Test/Session.lean \
 Client/Test/Settlement.lean; do
    if [ -f "$test" ]; then
      run lake env lean --run "$test"
    fi
  done
)

if [ -f packages/amqp-leanin/lakefile.lean ]; then
  run nix --extra-experimental-features "nix-command flakes" develop \
    --offline --no-update-lock-file .#leanin --command \
    bash -euc '
      cd packages/amqp-leanin
      LAKE_NO_CACHE=1 lake build
      LAKE_NO_CACHE=1 lake build \
        amqp-leanin-echo \
        amqp-leanin-channel-contract \
        amqp-leanin-client-contract \
        amqp-leanin-auth-contract \
        amqp-leanin-supervisor-contract \
        amqp-leanin-service-contract \
        amqp-leanin-addressing-contract \
        amqp-leanin-message-contract \
        amqp-leanin-disposition-contract \
        amqp-leanin-sender-contract \
        amqp-leanin-publish-contract
      for target in \
        amqp-leanin-echo \
        amqp-leanin-channel-contract \
        amqp-leanin-client-contract \
        amqp-leanin-auth-contract \
        amqp-leanin-supervisor-contract \
        amqp-leanin-service-contract \
        amqp-leanin-addressing-contract \
        amqp-leanin-message-contract \
        amqp-leanin-disposition-contract \
        amqp-leanin-sender-contract \
        amqp-leanin-publish-contract; do
        if ! test -x "$PWD/.lake/build/bin/$target"; then
          printf "gate: missing package target binary: %s\n" "$PWD/.lake/build/bin/$target" >&2
          exit 1
        fi
      done
      if ! test -f "$PWD/.lake/build/lib/lean/AmqpLeanIn.olean"; then
        printf "gate: default package library was not built: missing %s\n" "$PWD/.lake/build/lib/lean/AmqpLeanIn.olean" >&2
        exit 1
      fi
    '
else
  printf '\n== packages/amqp-leanin: not present yet; skipped\n'
fi

printf '\ngate: PASS\n'
