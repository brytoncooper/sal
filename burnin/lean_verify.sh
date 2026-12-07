#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
PROOFS_DIR="${REPO_ROOT}/proofs"
OUT="${OUT:-${REPO_ROOT}/burnin-out}"
STATUS_FILE="${OUT}/lean_status.txt"
START_EPOCH="${SECONDS}"

if [[ -d "${HOME}/.elan/bin" ]]; then
  export PATH="${HOME}/.elan/bin:${PATH}"
fi

mkdir -p "${OUT}"
emit_lean_status() {
  local elapsed=$((SECONDS - START_EPOCH))
  printf '[lean +%ss] %s\n' "${elapsed}" "$1" | tee -a "${STATUS_FILE}"
}
: > "${STATUS_FILE}"

command -v lake >/dev/null 2>&1 || { emit_lean_status "ERROR: lake not found in PATH"; exit 1; }
emit_lean_status "START $(lean --version | head -n 1)"

# Zero sorry / admit / custom axiom gate across all Lean proof files (ignoring line comments).
BAD_PROOFS="${OUT}/lean_forbidden_hits.txt"
: > "${BAD_PROOFS}"
while IFS= read -r -d '' lfile; do
  awk '{
    line = $0
    sub(/--.*/, "", line)
    if (line ~ /(^|[^A-Za-z0-9_])(sorry|admit)([^A-Za-z0-9_]|$)/ || line ~ /^[[:space:]]*(private[[:space:]]+|local[[:space:]]+)?axiom[[:space:]]+/) {
      printf "%s:%d:%s\n", FILENAME, FNR, $0
    }
  }' "${lfile}" >> "${BAD_PROOFS}"
done < <(find "${PROOFS_DIR}" -name '*.lean' -print0 | sort -z)

if [[ -s "${BAD_PROOFS}" ]]; then
  emit_lean_status "GATE_FAIL forbidden sorry/admit/axiom detected (see ${BAD_PROOFS})"
  cat "${BAD_PROOFS}" >&2
  exit 1
fi
emit_lean_status "GATE_OK zero sorry/admit/custom axioms"

cd "${PROOFS_DIR}"
emit_lean_status "BUILD running lake clean && lake build"
if ! (lake clean && lake build) >"${OUT}/lean_build.log" 2>&1; then
  emit_lean_status "BUILD_FAIL lake build failed (see ${OUT}/lean_build.log)"
  tail -n 40 "${OUT}/lean_build.log" >&2
  exit 1
fi
emit_lean_status "BUILD_OK lake build passed"

emit_lean_status "ORACLE running lake exe sal-oracle"
if ! lake exe sal-oracle >"${OUT}/lean_oracle.log" 2>&1; then
  emit_lean_status "ORACLE_FAIL sal-oracle exited non-zero"
  cat "${OUT}/lean_oracle.log" >&2
  exit 1
fi
if ! grep -q 'SUMMARY .* failed=0 ' "${OUT}/lean_oracle.log"; then
  emit_lean_status "ORACLE_FAIL missing failed=0 summary"
  cat "${OUT}/lean_oracle.log" >&2
  exit 1
fi

SUMMARY_LINE="$(grep 'SUMMARY ' "${OUT}/lean_oracle.log" | tail -n 1)"
emit_lean_status "ORACLE_OK ${SUMMARY_LINE}"
emit_lean_status "DONE status=PASS"
