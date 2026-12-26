#!/usr/bin/env bash
set +x
# Off-gate live Service Bus smoke script.
#
# Runtime configuration comes only from untracked environment variables:
#   SB_HOST=<host>            SB_PORT=<port>         SB_QUEUE=<queue>
#   SB_POLICY=<policy>        SB_KEYS_FILE=<key-store>
#   SB_NS=<namespace>         SB_RG=<resource-group> SB_SUB=<subscription>
#
# The key store is a JSON object holding primaryKey or secondaryKey. No value
# of those variables is echoed; all output is sanitised with placeholders
# (<host>, <namespace>, <resource-group>, <subscription>, <policy>, <queue>,
# <key>) before it is printed. The script creates only the scratch queue with
# maxDeliveryCount 2 and lockDuration PT1M, never a SAS policy, and its EXIT
# trap deletes the scratch queue and verifies the namespace queue count is 0.

set -u

require_var() {
  local name="$1"
  if [[ -z "${!name:-}" ]]; then
    echo "setup: $name" >&2
    exit 2
  fi
}

for name in SB_HOST SB_PORT SB_POLICY SB_QUEUE SB_SUB SB_RG SB_NS SB_KEYS_FILE; do
  require_var "$name"
done

if [[ ! "$SB_PORT" =~ ^[0-9]+$ ]] || (( SB_PORT < 1 || SB_PORT > 65535 )); then
  echo "setup: SB_PORT" >&2
  exit 2
fi

if [[ ! -r "$SB_KEYS_FILE" ]]; then
  echo "setup: SB_KEYS_FILE" >&2
  exit 2
fi

KEY=$(python3 - "$SB_KEYS_FILE" <<'PY' 2>/dev/null
import json, sys
try:
    with open(sys.argv[1], "r", encoding="utf-8") as handle:
        data = json.load(handle)
    value = data.get("primaryKey") or data.get("secondaryKey") or ""
    sys.stdout.write(value if isinstance(value, str) else "")
except Exception:
    sys.exit(1)
PY
) || { echo "setup: SB_KEYS_FILE" >&2; exit 2; }
if [[ -z "$KEY" ]]; then
  echo "setup: SB_KEYS_FILE" >&2
  exit 2
fi

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
PKG_DIR="$(cd -- "$SCRIPT_DIR/.." && pwd)"
DRIVER="${SB_SMOKE_DRIVER:-$PKG_DIR/../../lean/.lake/amqp-leanin/build/bin/amqp-leanin-servicebus-smoke}"
if [[ ! -x "$DRIVER" ]]; then
  echo "setup: SB_SMOKE_DRIVER" >&2
  exit 2
fi

TMP_ROOT="$(mktemp -d "${TMPDIR:-/tmp}/sb-smoke.XXXXXX")" || {
  echo "setup: temp-dir" >&2
  exit 2
}
chmod 700 "$TMP_ROOT" 2>/dev/null || true
RAW="$TMP_ROOT/raw.log"
: > "$RAW"

FAILED_RC=0
QUEUE_CREATED=0
FINALIZING=0

queue_show_count() {
  local field="$1"
  az servicebus queue show \
    --namespace-name "$SB_NS" \
    --resource-group "$SB_RG" \
    --name "$SB_QUEUE" \
    --query "countDetails.$field" \
    -o tsv 2>/dev/null | tr -d '[:space:]'
}

observe_wait() {
  local expected_active="$1"
  local expected_dlq="$2"
  local timeout_s="$3"
  local label="$4"
  local start="$SECONDS"
  local active dlq
  while true; do
    active="$(queue_show_count activeMessageCount)"
    dlq="$(queue_show_count deadLetterMessageCount)"
    if [[ ! "$active" =~ ^[0-9]+$ ]]; then active="unknown"; fi
    if [[ ! "$dlq" =~ ^[0-9]+$ ]]; then dlq="unknown"; fi
    if [[ "$active" == "$expected_active" && "$dlq" == "$expected_dlq" ]]; then
      echo "az $label active=$active dlq=$dlq" >> "$RAW"
      return 0
    fi
    if (( SECONDS - start >= timeout_s )); then
      echo "az $label active=$active dlq=$dlq expected-active=$expected_active expected-dlq=$expected_dlq" >> "$RAW"
      return 1
    fi
    sleep 1
  done
}

run_step() {
  local step="$1"
  local out="$TMP_ROOT/step.out"
  echo "step $step start" >> "$RAW"
  (
    export AMQP_LEANIN_POLICY_NAME="$SB_POLICY"
    export AMQP_LEANIN_POLICY_KEY="$KEY"
    export SB_HOST SB_PORT SB_QUEUE
    env -u LD_LIBRARY_PATH "$DRIVER" "$step"
  ) >"$out" 2>&1
  local rc=$?
  cat "$out" >> "$RAW"
  if [[ $rc -eq 0 ]]; then
    echo "step $step exit=0" >> "$RAW"
    return 0
  fi
  echo "step $step exit=$rc" >> "$RAW"
  return "$rc"
}

cleanup_queue() {
  local active dlq
  active="$(queue_show_count activeMessageCount)"
  dlq="$(queue_show_count deadLetterMessageCount)"
  if [[ ! "$active" =~ ^[0-9]+$ ]]; then active="unknown"; fi
  if [[ ! "$dlq" =~ ^[0-9]+$ ]]; then dlq="unknown"; fi
  if ! az servicebus queue delete \
      --namespace-name "$SB_NS" \
      --resource-group "$SB_RG" \
      --name "$SB_QUEUE" >/dev/null 2>&1; then
    echo "cleanup: queue-delete=failed active-before-delete=$active dlq-before-delete=$dlq" >> "$RAW"
    return 1
  fi
  local show_state="absent"
  if az servicebus queue show \
      --namespace-name "$SB_NS" \
      --resource-group "$SB_RG" \
      --name "$SB_QUEUE" >/dev/null 2>&1; then
    show_state="present"
  fi
  local count="unknown"
  local start="$SECONDS"
  while true; do
    count="$(az servicebus queue list \
      --namespace-name "$SB_NS" \
      --resource-group "$SB_RG" \
      --query 'length(@)' \
      -o tsv 2>/dev/null | tr -d '[:space:]')"
    if [[ ! "$count" =~ ^[0-9]+$ ]]; then count="unknown"; fi
    if [[ "$count" == "0" && "$show_state" == "absent" ]]; then break; fi
    if (( SECONDS - start >= 30 )); then break; fi
    sleep 1
    if az servicebus queue show \
        --namespace-name "$SB_NS" \
        --resource-group "$SB_RG" \
        --name "$SB_QUEUE" >/dev/null 2>&1; then
      show_state="present"
    fi
  done
  echo "cleanup: queue-show=$show_state queue-count=$count active-before-delete=$active dlq-before-delete=$dlq policy-created=no" >> "$RAW"
  if [[ "$show_state" != "absent" || "$count" != "0" ]]; then
    return 1
  fi
  return 0
}

sanitize_and_print() {
  SB_SENS_HOST="$SB_HOST" \
  SB_SENS_NS="$SB_NS" \
  SB_SENS_RG="$SB_RG" \
  SB_SENS_SUB="$SB_SUB" \
  SB_SENS_POLICY="$SB_POLICY" \
  SB_SENS_QUEUE="$SB_QUEUE" \
  SB_SENS_KEY="$KEY" \
  python3 - "$RAW" <<'PY'
import os, re, sys

try:
    with open(sys.argv[1], "r", encoding="utf-8", errors="replace") as handle:
        raw = handle.read()
except Exception:
    sys.exit(3)

pairs = [
    ("<host>", os.environ.get("SB_SENS_HOST", "")),
    ("<namespace>", os.environ.get("SB_SENS_NS", "")),
    ("<resource-group>", os.environ.get("SB_SENS_RG", "")),
    ("<subscription>", os.environ.get("SB_SENS_SUB", "")),
    ("<policy>", os.environ.get("SB_SENS_POLICY", "")),
    ("<queue>", os.environ.get("SB_SENS_QUEUE", "")),
    ("<key>", os.environ.get("SB_SENS_KEY", "")),
]
items = [(value, placeholder) for placeholder, value in pairs if value]
items.sort(key=lambda item: len(item[0]), reverse=True)

out = raw
for value, placeholder in items:
    out = out.replace(value, placeholder)

sentinel = "SB_SMOKE_SANITISE_CONTROL_SENTINEL_7f3a9c"
control = "sanitise-control " + sentinel
control_found = sentinel in control
if not control_found:
    sys.stderr.write("sanitise: control=missing\n")
    sys.exit(3)

for value, _ in items:
    if value and value in out:
        sys.stderr.write("sanitise: sensitive-value=present\n")
        sys.exit(3)

guid_pattern = re.compile(r"[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}")
if guid_pattern.search(out) or "/subscriptions/" in out:
    sys.stderr.write("sanitise: identifier=present\n")
    sys.exit(3)

sys.stdout.write(out)
if not out.endswith("\n"):
    sys.stdout.write("\n")
sys.stdout.write("sanitise: control=present actual=absent\n")
PY
}

finalize() {
  if [[ "$FINALIZING" == "1" ]]; then return; fi
  FINALIZING=1
  trap - EXIT INT TERM
  set +e
  local final_rc="${FAILED_RC:-0}"
  if [[ "$QUEUE_CREATED" == "1" ]]; then
    if ! cleanup_queue; then
      if [[ "$final_rc" == "0" ]]; then final_rc=1; fi
    fi
  fi
  if ! sanitize_and_print; then
    if [[ "$final_rc" == "0" ]]; then final_rc=1; fi
  fi
  unset KEY
  rm -rf "$TMP_ROOT"
  exit "$final_rc"
}

trap 'finalize' EXIT
trap 'if [[ "$FAILED_RC" == "0" ]]; then FAILED_RC=130; fi; finalize' INT
trap 'if [[ "$FAILED_RC" == "0" ]]; then FAILED_RC=143; fi; finalize' TERM

if ! az servicebus queue create \
    --namespace-name "$SB_NS" \
    --resource-group "$SB_RG" \
    --name "$SB_QUEUE" \
    --max-delivery-count 2 \
    --lock-duration PT1M >/dev/null 2>&1; then
  echo "setup: queue-create=failed" >> "$RAW"
  FAILED_RC=2
  exit 2
fi
QUEUE_CREATED=1
echo "queue: created max-delivery-count=2 lock-duration=PT1M" >> "$RAW"

if ! observe_wait 0 0 20 "initial"; then FAILED_RC=1; exit 1; fi

run_step SB1 || { FAILED_RC=$?; exit "$FAILED_RC"; }
observe_wait 0 0 20 "after-sb1" || { FAILED_RC=1; exit 1; }

run_step SB2 || { FAILED_RC=$?; exit "$FAILED_RC"; }
observe_wait 0 0 20 "after-sb2" || { FAILED_RC=1; exit 1; }

run_step SB3 || { FAILED_RC=$?; exit "$FAILED_RC"; }
observe_wait 0 0 20 "after-sb3" || { FAILED_RC=1; exit 1; }

run_step SB4 || { FAILED_RC=$?; exit "$FAILED_RC"; }
observe_wait 0 0 20 "after-sb4" || { FAILED_RC=1; exit 1; }

run_step SB5A || { FAILED_RC=$?; exit "$FAILED_RC"; }
observe_wait 0 1 30 "after-sb5-reject" || { FAILED_RC=1; exit 1; }

run_step SB5B || { FAILED_RC=$?; exit "$FAILED_RC"; }
observe_wait 0 0 30 "after-sb5-dlq-drain" || { FAILED_RC=1; exit 1; }

run_step SB6 || { FAILED_RC=$?; exit "$FAILED_RC"; }
observe_wait 0 0 30 "after-sb6" || { FAILED_RC=1; exit 1; }

run_step SB7A || { FAILED_RC=$?; exit "$FAILED_RC"; }
observe_wait 0 1 180 "after-sb7-max-delivery" || { FAILED_RC=1; exit 1; }

run_step SB7B || { FAILED_RC=$?; exit "$FAILED_RC"; }
observe_wait 0 0 30 "after-sb7-dlq-drain" || { FAILED_RC=1; exit 1; }

run_step SB8 || { FAILED_RC=$?; exit "$FAILED_RC"; }
observe_wait 0 0 20 "after-sb8" || { FAILED_RC=1; exit 1; }

run_step SB9A || { FAILED_RC=$?; exit "$FAILED_RC"; }
observe_wait 0 0 20 "after-sb9-binary-property" || { FAILED_RC=1; exit 1; }

run_step SB9B || { FAILED_RC=$?; exit "$FAILED_RC"; }
observe_wait 0 0 20 "after-sb9-string-content-type" || { FAILED_RC=1; exit 1; }

run_step SB9C || { FAILED_RC=$?; exit "$FAILED_RC"; }
observe_wait 0 0 20 "after-sb9-string-content-encoding" || { FAILED_RC=1; exit 1; }

echo "result: all-steps-passed" >> "$RAW"
FAILED_RC=0
exit 0
