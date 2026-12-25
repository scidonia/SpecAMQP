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
set -euo pipefail

readonly root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$root"

export LAKE_NO_CACHE=1

printf 'gate: revision %s\n' "$(git rev-parse HEAD 2>/dev/null || printf 'working tree')"
printf 'gate: changed paths %s\n' "$(git status --porcelain 2>/dev/null | wc -l)"

run() {
  printf '\n== %s\n' "$*"
  "$@"
}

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
    bash -euc 'cd packages/amqp-leanin && LAKE_NO_CACHE=1 lake build'
else
  printf '\n== packages/amqp-leanin: not present yet; skipped\n'
fi

printf '\ngate: PASS\n'
