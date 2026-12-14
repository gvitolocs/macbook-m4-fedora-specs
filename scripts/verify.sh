#!/usr/bin/env bash
set -euo pipefail

SPEC_NAME="${1:?usage: verify.sh <SpecName> <tlaplusplus-bin>}"
TLA_BIN="${2:?usage: verify.sh <SpecName> <tlaplusplus-bin>}"

MODULE="specs/${SPEC_NAME}.tla"
FIXED_CFG="specs/${SPEC_NAME}.cfg"
BUGGY_CFG="specs/${SPEC_NAME}_Buggy.cfg"

echo "=== Runner Resources ==="
free -h || true
nproc || true

echo ""
echo "=== [1/2] Verifying FIXED spec: ${SPEC_NAME} (${FIXED_CFG}) ==="
FIXED_LOG="$(mktemp)"
set +e
"${TLA_BIN}" run-tla \
  --module "${MODULE}" \
  --config "${FIXED_CFG}" \
  --allow-deadlock \
  --skip-system-checks \
  --queue-memory-ceiling-pct 80 \
  >"${FIXED_LOG}" 2>&1
FIXED_RC=$?
set -e
cat "${FIXED_LOG}"

if grep -qE '^violation=true' "${FIXED_LOG}" || [[ ${FIXED_RC} -ne 0 ]]; then
  echo "FAIL: Fixed spec ${SPEC_NAME} reported a violation or error (rc=${FIXED_RC})!" >&2
  exit 1
fi
if ! grep -qE '^violation=false' "${FIXED_LOG}"; then
  echo "FAIL: Fixed spec ${SPEC_NAME} did not emit violation=false!" >&2
  exit 1
fi

grep -Eq "^[0-9,]+ states generated, [1-9][0-9,]* distinct states found, 0 states left on queue" "$FIXED_LOG" || { echo "Incomplete state exploration" >&2; exit 1; }

FIXED_STATES="$(grep -E '^[0-9,]+ states generated' "${FIXED_LOG}" | tail -1 || echo 'unknown')"

echo ""
echo "=== [2/2] Verifying BUGGY counterexample spec: ${SPEC_NAME} (${BUGGY_CFG}) ==="
BUGGY_LOG="$(mktemp)"
set +e
"${TLA_BIN}" run-tla \
  --module "${MODULE}" \
  --config "${BUGGY_CFG}" \
  --allow-deadlock \
  --skip-system-checks \
  --queue-memory-ceiling-pct 80 \
  >"${BUGGY_LOG}" 2>&1
BUGGY_RC=$?
set -e
cat "${BUGGY_LOG}"

if ! grep -qE '^violation=true' "${BUGGY_LOG}"; then
  echo "FAIL: Buggy spec ${SPEC_NAME}_Buggy was expected to trigger violation=true (proving invariants catch the bug), but did not!" >&2
  exit 1
fi

if [[ "$SPEC_NAME" == PointerDirection ]] && ! grep -Fq "invariant 'OneFingerDirection' violated" "$BUGGY_LOG"; then
  echo "Missing installed cursor regression" >&2
  exit 1
fi

BUGGY_VIOL="$(grep -E '^violation=true' "${BUGGY_LOG}" | head -1 || echo 'violation=true')"

if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]]; then
  {
    echo "### ${SPEC_NAME}"
    echo "- **Fixed model (\`${FIXED_CFG}\`):** PASS (\`violation=false\`) — ${FIXED_STATES}"
    echo "- **Buggy counterexample (\`${BUGGY_CFG}\`):** PASS (bug caught: \`${BUGGY_VIOL}\`)"
  } >> "${GITHUB_STEP_SUMMARY}"
fi

rm -f "${FIXED_LOG}" "${BUGGY_LOG}"
echo ""
echo "ALL CHECKS PASSED FOR ${SPEC_NAME}"
