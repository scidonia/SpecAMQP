#!/usr/bin/env bash
# Off-gate live RabbitMQ smoke for the generic AMQP 1.0 client mechanism.
#
# Starts a scratch RabbitMQ 4.3.1 from the pinned nixpkgs input, wires a loopback
# TLS listener over the repository's channel fixtures, declares a scratch
# vhost/queue/dead-letter topology, runs the Lean driver scenarios RMQ1-RMQ5 and
# the independent Python observer RMQ6-RMQ7, scans the transcript for the
# generated credential and its Basic authorization header, and atomically
# installs the sanitised transcript. On every exit path the scratch broker node
# is stopped and the scratch directory removed. Exit status 0 means all
# scenarios and observations passed, 1 means an assertion failed, and 2 means a
# setup failure.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../.." && pwd)"
PKG_DIR="$REPO_ROOT/packages/amqp-leanin"
TESTS_DIR="$PKG_DIR/tests/rabbitmq"
OBSERVER="$TESTS_DIR/observer.py"
FIXTURES="$PKG_DIR/tests/channel/fixtures"
DRIVER_BIN="${RABBITMQ_SMOKE_BIN:-$REPO_ROOT/lean/.lake/amqp-leanin/build/bin/amqp-leanin-rabbitmq-smoke}"
TRANSCRIPT="${RABBITMQ_SMOKE_TRANSCRIPT:-$TESTS_DIR/rabbitmq-live-transcript.txt}"

SMOKE_USER="smoke-user"
VHOST="smoke-vh"
QUEUE="smoke-q"
DLX="smoke-dlx"
DLQ="smoke-dlq"
REJECT_CONDITION="synthetic:rabbitmq-reject"
REJECT_DESCRIPTION="synthetic rabbitmq rejection description"
EXPECTED_VERSION="${RABBITMQ_SMOKE_EXPECTED_VERSION:-4.3.1}"

setup_fail() {
  printf 'SETUP: %s\n' "$*" >&2
  exit 2
}

require_file() {
  [ -f "$1" ] || setup_fail "missing required file: $1"
}

command -v rabbitmq-server >/dev/null 2>&1 || setup_fail "rabbitmq-server is not on PATH; run in the rabbitmq-smoke shell"
command -v rabbitmqctl >/dev/null 2>&1 || setup_fail "rabbitmqctl is not on PATH; run in the rabbitmq-smoke shell"
command -v python3 >/dev/null 2>&1 || setup_fail "python3 is not on PATH"
[ -x "$DRIVER_BIN" ] || setup_fail "smoke driver binary not found or not executable: $DRIVER_BIN"
require_file "$OBSERVER"
require_file "$FIXTURES/trusted-ca.pem"
require_file "$FIXTURES/trusted-leaf.pem"
require_file "$FIXTURES/trusted-leaf-key.pem"

SCRATCH="$(mktemp -d "${TMPDIR:-/tmp}/rabbitmq-smoke.XXXXXX")"
chmod 700 "$SCRATCH"
mkdir -p "$SCRATCH/home" "$SCRATCH/base/mnesia" "$SCRATCH/base/log"
STAGING="$SCRATCH/transcript.staging"
: >"$STAGING"
STOPPED=0
CLEANUP_OK=0
SCRATCH_REMOVED=0
TMP_TRANSCRIPT=""

NODE="rabbit_smoke_${$}@localhost"

read -r AMQP_PORT TLS_PORT MGMT_PORT < <(python3 - <<'PY'
import socket
sockets = []
ports = []
for _ in range(3):
    sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    sock.bind(("127.0.0.1", 0))
    ports.append(sock.getsockname()[1])
    sockets.append(sock)
for sock in sockets:
    sock.close()
print(*ports)
PY
)
[ -n "${AMQP_PORT:-}" ] && [ -n "${TLS_PORT:-}" ] && [ -n "${MGMT_PORT:-}" ] \
  || setup_fail "could not allocate loopback ports"

PASSWORD="$(python3 -c 'import secrets; print(secrets.token_urlsafe(24))')"
[ -n "$PASSWORD" ] || setup_fail "could not generate the scratch credential"
COOKIE="$(python3 -c 'import secrets; print(secrets.token_hex(16))')"
printf '%s\n' "$COOKIE" >"$SCRATCH/cookie"
chmod 600 "$SCRATCH/cookie"

export HOME="$SCRATCH/home"
export RABBITMQ_NODENAME="$NODE"
export RABBITMQ_ERLANG_COOKIE="$COOKIE"
export RABBITMQ_MNESIA_BASE="$SCRATCH/base/mnesia"
export RABBITMQ_LOG_BASE="$SCRATCH/base/log"
export RABBITMQ_CONFIG_FILE="$SCRATCH/base/rabbitmq"
export RABBITMQ_ENABLED_PLUGINS_FILE="$SCRATCH/base/enabled_plugins"
export RABBITMQ_PID_FILE="$SCRATCH/base/rabbitmq.pid"

cat >"$SCRATCH/base/rabbitmq.conf" <<EOF
listeners.tcp.1 = 127.0.0.1:${AMQP_PORT}
listeners.ssl.1 = 127.0.0.1:${TLS_PORT}
ssl_options.cacertfile = ${FIXTURES}/trusted-ca.pem
ssl_options.certfile = ${FIXTURES}/trusted-leaf.pem
ssl_options.keyfile = ${FIXTURES}/trusted-leaf-key.pem
ssl_options.verify = verify_none
ssl_options.fail_if_no_peer_cert = false
management.tcp.ip = 127.0.0.1
management.tcp.port = ${MGMT_PORT}
loopback_users.guest = false
EOF

printf '[rabbitmq_management,rabbitmq_amqp1_0].\n' >"$RABBITMQ_ENABLED_PLUGINS_FILE"

record() {
  printf '%s\n' "$*" | tee -a "$STAGING"
}

stop_node() {
  if [ "$STOPPED" -eq 1 ]; then
    return 0
  fi
  STOPPED=1
  timeout 20 rabbitmqctl -n "$NODE" stop >/dev/null 2>&1 || true
  local deadline=$((SECONDS + 30))
  while (( SECONDS < deadline )); do
    local reachable=0
    if timeout 3 rabbitmqctl -n "$NODE" status >/dev/null 2>&1; then
      reachable=1
    fi
    local ports_closed=0
    if python3 - "$AMQP_PORT" "$TLS_PORT" "$MGMT_PORT" <<'PY'
import socket, sys
closed = True
for port_text in sys.argv[1:]:
    sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    sock.settimeout(0.2)
    try:
        sock.connect(("127.0.0.1", int(port_text)))
        closed = False
    except OSError:
        pass
    finally:
        sock.close()
sys.exit(0 if closed else 1)
PY
    then
      ports_closed=1
    fi
    if [ "$reachable" -eq 0 ] && [ "$ports_closed" -eq 1 ]; then
      CLEANUP_OK=1
      return 0
    fi
    sleep 0.25
  done
  CLEANUP_OK=0
  return 1
}

cleanup_trap() {
  local status=$?
  trap - EXIT INT TERM
  if [ "$STOPPED" -eq 0 ]; then
    stop_node || true
  fi
  if [ -n "${TMP_TRANSCRIPT:-}" ] && [ -e "$TMP_TRANSCRIPT" ]; then
    rm -f "$TMP_TRANSCRIPT" 2>/dev/null || true
  fi
  if [ "$SCRATCH_REMOVED" -eq 0 ] && [ -n "${SCRATCH:-}" ] && [ -d "$SCRATCH" ]; then
    rm -rf "$SCRATCH" 2>/dev/null || true
    SCRATCH_REMOVED=1
  fi
  exit "$status"
}
trap cleanup_trap EXIT INT TERM

# --- Management HTTP helpers (credentials from the environment only) -------

mgmt_wait_and_declare() {
  RABBITMQ_SMOKE_USER="$SMOKE_USER" RABBITMQ_SMOKE_PASSWORD="$PASSWORD" \
    python3 - "$MGMT_PORT" "$VHOST" "$QUEUE" "$DLX" "$DLQ" <<'PY'
import base64
import json
import os
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

port, vhost, queue, dlx, dlq = sys.argv[1:6]
user = os.environ["RABBITMQ_SMOKE_USER"]
password = os.environ["RABBITMQ_SMOKE_PASSWORD"]
token = base64.b64encode(f"{user}:{password}".encode("utf-8")).decode("ascii")
base = f"http://127.0.0.1:{port}"

def request(method, path, body=None, accept=(200, 201, 204), allow_missing=False):
    data = None if body is None else json.dumps(body).encode("utf-8")
    headers = {"Authorization": f"Basic {token}"}
    if data is not None:
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(base + path, data=data, headers=headers, method=method)
    with urllib.request.urlopen(req, timeout=5) as response:
        if response.status not in accept:
            raise RuntimeError(f"HTTP {response.status} for {method} {path}")
        return response.status

deadline = time.monotonic() + 60.0
ready = False
while time.monotonic() < deadline:
    try:
        request("GET", "/api/overview")
        ready = True
        break
    except Exception:
        time.sleep(0.25)
if not ready:
    print("SETUP: management API did not become ready", file=sys.stderr)
    sys.exit(2)

qv = urllib.parse.quote(vhost, safe="")
q = urllib.parse.quote(queue, safe="")
d = urllib.parse.quote(dlx, safe="")
dl = urllib.parse.quote(dlq, safe="")
root = urllib.parse.quote("/", safe="")

try:
    request("PUT", f"/api/exchanges/{qv}/{d}",
            {"type": "direct", "durable": True, "auto_delete": False, "internal": False})
    request("PUT", f"/api/queues/{qv}/{q}",
            {"durable": True, "auto_delete": False,
             "arguments": {"x-dead-letter-exchange": dlx,
                           "x-dead-letter-routing-key": "smoke.dlq"}})
    request("PUT", f"/api/queues/{qv}/{dl}",
            {"durable": True, "auto_delete": False})
    request("POST", f"/api/bindings/{qv}/e/{d}/q/{dl}",
            {"routing_key": "smoke.dlq", "arguments": {}})
    request("PUT", f"/api/queues/{root}/{q}",
            {"durable": True, "auto_delete": False})
except Exception as exc:
    print(f"SETUP: topology declaration failed: {type(exc).__name__}", file=sys.stderr)
    sys.exit(2)
PY
}

mgmt_purge() {
  local vhost="$1" queue="$2"
  RABBITMQ_SMOKE_USER="$SMOKE_USER" RABBITMQ_SMOKE_PASSWORD="$PASSWORD" \
    python3 - "$MGMT_PORT" "$vhost" "$queue" <<'PY'
import base64
import os
import sys
import urllib.parse
import urllib.request

port, vhost, queue = sys.argv[1:4]
user = os.environ["RABBITMQ_SMOKE_USER"]
password = os.environ["RABBITMQ_SMOKE_PASSWORD"]
token = base64.b64encode(f"{user}:{password}".encode("utf-8")).decode("ascii")
url = (f"http://127.0.0.1:{port}/api/queues/"
       f"{urllib.parse.quote(vhost, safe='')}/{urllib.parse.quote(queue, safe='')}/contents")
req = urllib.request.Request(url, headers={"Authorization": f"Basic {token}"}, method="DELETE")
try:
    with urllib.request.urlopen(req, timeout=5) as response:
        if response.status not in (200, 204):
            raise RuntimeError("unexpected status")
except Exception as exc:
    print(f"SETUP: queue purge failed: {type(exc).__name__}", file=sys.stderr)
    sys.exit(2)
PY
}

run_driver() {
  local id="$1"
  local out rc
  set +e
  out="$(timeout 120 env -u LD_LIBRARY_PATH \
    AMQP_LEANIN_POLICY_NAME="$SMOKE_USER" \
    AMQP_LEANIN_POLICY_KEY="$PASSWORD" \
    RABBITMQ_SMOKE_PORT="$TLS_PORT" \
    RABBITMQ_SMOKE_CA="$FIXTURES/trusted-ca.pem" \
    RABBITMQ_SMOKE_VHOST="$VHOST" \
    RABBITMQ_SMOKE_QUEUE="$QUEUE" \
    RABBITMQ_SMOKE_DLQ="$DLQ" \
    "$DRIVER_BIN" "$id" 2>&1)"
  rc=$?
  set -e
  if [ -n "$out" ]; then
    printf '%s\n' "$out" | tee -a "$STAGING"
  fi
  if [ "$rc" -ne 0 ]; then
    if [ "$rc" -eq 124 ]; then
      setup_fail "$id driver timed out"
    fi
    exit "$rc"
  fi
}

run_observer() {
  local label="$1"
  shift
  local out rc
  set +e
  out="$(timeout 120 env -u LD_LIBRARY_PATH \
    RABBITMQ_SMOKE_USER="$SMOKE_USER" \
    RABBITMQ_SMOKE_PASSWORD="$PASSWORD" \
    python3 "$OBSERVER" "$@" --label "$label" 2>&1)"
  rc=$?
  set -e
  if [ -n "$out" ]; then
    printf '%s\n' "$out" | tee -a "$STAGING"
  fi
  if [ "$rc" -ne 0 ]; then
    if [ "$rc" -eq 124 ]; then
      setup_fail "$label observer timed out"
    fi
    exit "$rc"
  fi
}

# --- Sanitisation scanner with a same-detector positive control ------------

make_positive_control() {
  local b64
  b64="$(RABBITMQ_SMOKE_PASSWORD="$PASSWORD" python3 - "$SMOKE_USER" <<'PY'
import base64, os, sys
user = sys.argv[1]
password = os.environ["RABBITMQ_SMOKE_PASSWORD"]
print(base64.b64encode(f"{user}:{password}".encode("utf-8")).decode("ascii"))
PY
)"
  {
    printf 'password=%s\n' "$PASSWORD"
    printf 'Authorization: Basic %s\n' "$b64"
  } >"$SCRATCH/positive-control.txt"
  chmod 600 "$SCRATCH/positive-control.txt"
}

scan_transcript() {
  local mode="$1" file="$2"
  RABBITMQ_SMOKE_USER="$SMOKE_USER" RABBITMQ_SMOKE_PASSWORD="$PASSWORD" \
    python3 - "$mode" "$file" "$SCRATCH/positive-control.txt" <<'PY'
import base64
import os
import sys

mode, path, control_path = sys.argv[1:4]
user = os.environ["RABBITMQ_SMOKE_USER"]
password = os.environ["RABBITMQ_SMOKE_PASSWORD"]
if not password:
    print("SETUP: sanitisation scan credential is empty", file=sys.stderr)
    sys.exit(2)
b64 = base64.b64encode(f"{user}:{password}".encode("utf-8")).decode("ascii")
tokens = [password, b64, "Authorization: Basic "]

def hits_in(text):
    return [text.count(token) for token in tokens if token]

if mode == "check":
    try:
        with open(control_path, "r", encoding="utf-8") as handle:
            control = handle.read()
    except OSError:
        print("SETUP: positive-control file is unreadable", file=sys.stderr)
        sys.exit(2)
    control_hits = hits_in(control)
    if len(control_hits) != 3 or any(count < 1 for count in control_hits):
        print("SETUP: positive control did not match the detector", file=sys.stderr)
        sys.exit(2)

try:
    with open(path, "r", encoding="utf-8") as handle:
        text = handle.read()
except OSError:
    print("SETUP: transcript staging file is unreadable", file=sys.stderr)
    sys.exit(2)
hits = hits_in(text)
if any(count != 0 for count in hits):
    print("ASSERT: sanitisation scan found credential or authorization text", file=sys.stderr)
    sys.exit(1)
if mode == "check":
    print("RMQ6: sanitisation positive-control=matched credential-matches=0 authorization-matches=0")
PY
}

# --- Start the scratch broker ----------------------------------------------

if ! rabbitmq-server -detached >"$SCRATCH/base/start.out" 2>&1; then
  setup_fail "rabbitmq-server -detached failed"
fi

deadline=$((SECONDS + 90))
started=0
while (( SECONDS < deadline )); do
  if timeout 5 rabbitmqctl -n "$NODE" await_startup >/dev/null 2>&1; then
    started=1
    break
  fi
  sleep 0.5
done
[ "$started" -eq 1 ] || setup_fail "broker did not start within the readiness bound"

VERSION="$(timeout 15 rabbitmqctl -n "$NODE" version 2>/dev/null | tr -d '[:space:]' || true)"
[ "$VERSION" = "$EXPECTED_VERSION" ] \
  || setup_fail "broker version is '${VERSION}', expected ${EXPECTED_VERSION}"

timeout 15 rabbitmqctl -n "$NODE" add_user "$SMOKE_USER" "$PASSWORD" >/dev/null 2>&1 \
  || setup_fail "could not create the scratch user"
timeout 15 rabbitmqctl -n "$NODE" set_user_tags "$SMOKE_USER" administrator >/dev/null 2>&1 \
  || setup_fail "could not tag the scratch user"
timeout 15 rabbitmqctl -n "$NODE" add_vhost "$VHOST" >/dev/null 2>&1 \
  || setup_fail "could not create the scratch vhost"
timeout 15 rabbitmqctl -n "$NODE" set_permissions -p "$VHOST" "$SMOKE_USER" '.*' '.*' '.*' >/dev/null 2>&1 \
  || setup_fail "could not set scratch vhost permissions"
timeout 15 rabbitmqctl -n "$NODE" set_permissions -p / "$SMOKE_USER" '.*' '.*' '.*' >/dev/null 2>&1 \
  || setup_fail "could not set default vhost permissions"
mgmt_wait_and_declare

record "broker: rabbitmq-version=${VERSION}"
record "broker: tls-listener=127.0.0.1:${TLS_PORT} private-vhost=${VHOST} queue=${QUEUE} dead-letter-exchange=${DLX} dead-letter-queue=${DLQ} decoy-vhost=/ decoy-queue=${QUEUE}"

# --- RMQ1: vhost, /queues addressing, fidelity, send outcome, accept --------

mgmt_purge "$VHOST" "$QUEUE"
mgmt_purge "$VHOST" "$DLQ"
run_driver RMQ1
run_observer RMQ1 state --mgmt-port "$MGMT_PORT" --vhost "$VHOST" --queue "$QUEUE" \
  --decoy-vhost / --decoy-queue "$QUEUE"

# --- RMQ2: release redelivery counters, then accept -------------------------

mgmt_purge "$VHOST" "$QUEUE"
run_driver RMQ2
run_observer RMQ2 state --mgmt-port "$MGMT_PORT" --vhost "$VHOST" --queue "$QUEUE" \
  --decoy-vhost / --decoy-queue "$QUEUE"

# --- RMQ3: reject with error into DLQ; driver checks then releases DLQ -------

mgmt_purge "$VHOST" "$QUEUE"
run_driver RMQ3

# --- RMQ4: close with unsettled delivery, reconnect redelivery --------------

mgmt_purge "$VHOST" "$QUEUE"
run_driver RMQ4
run_observer RMQ4 state --mgmt-port "$MGMT_PORT" --vhost "$VHOST" --queue "$QUEUE" \
  --decoy-vhost / --decoy-queue "$QUEUE"

# --- RMQ5: send outcome, receiver drain, drain ledger and closed sends ------

mgmt_purge "$VHOST" "$QUEUE"
run_driver RMQ5
run_observer RMQ5 state --mgmt-port "$MGMT_PORT" --vhost "$VHOST" --queue "$QUEUE" \
  --decoy-vhost / --decoy-queue "$QUEUE"

# --- RMQ6: independent DLQ observation, state, and sanitisation scan ---------

run_observer RMQ6 dlq --tls-port "$TLS_PORT" --ca "$FIXTURES/trusted-ca.pem" \
  --vhost "$VHOST" --dlq "$DLQ" --queue "$QUEUE" \
  --condition "$REJECT_CONDITION" --description "$REJECT_DESCRIPTION"
run_observer RMQ6 state --mgmt-port "$MGMT_PORT" --vhost "$VHOST" --queue "$QUEUE" \
  --dlq "$DLQ" --decoy-vhost / --decoy-queue "$QUEUE"
make_positive_control
scan_output="$(scan_transcript check "$STAGING")"
record "$scan_output"
record "RMQ6: pass"

# --- RMQ7: independent receiver settle-mode-second refusal probe -------------

run_observer RMQ7 settle-second --tls-port "$TLS_PORT" --ca "$FIXTURES/trusted-ca.pem" \
  --vhost "$VHOST" --queue "$QUEUE"
record "RMQ7: pass"

# --- Cleanup, final scan, atomic transcript install --------------------------

if ! stop_node; then
  setup_fail "scratch broker node did not stop within the cleanup bound"
fi
mkdir -p "$(dirname "$TRANSCRIPT")"
TMP_TRANSCRIPT="$(mktemp "$(dirname "$TRANSCRIPT")/.rabbitmq-live-transcript.XXXXXX")"
cp "$STAGING" "$TMP_TRANSCRIPT"
rm -rf "$SCRATCH"
SCRATCH_REMOVED=1
printf 'cleanup: broker-stopped=true scratch-removed=true\n' >>"$TMP_TRANSCRIPT"
if ! scan_transcript final "$TMP_TRANSCRIPT"; then
  rm -f "$TMP_TRANSCRIPT"
  TMP_TRANSCRIPT=""
  exit 1
fi
mv "$TMP_TRANSCRIPT" "$TRANSCRIPT"
TMP_TRANSCRIPT=""
exit 0
