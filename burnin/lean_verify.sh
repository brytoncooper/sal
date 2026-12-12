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

# Zero sorry / admit / custom axiom / kernel-bypass gate over Lean files (ignoring line comments).
lean_forbidden_scan() {
  awk '{
    line = $0
    sub(/--.*/, "", line)
    if (line ~ /(^|[^A-Za-z0-9_])(sorry|admit|skipKernelTC)([^A-Za-z0-9_]|$)/ || line ~ /^[[:space:]]*(private[[:space:]]+|local[[:space:]]+)?axiom[[:space:]]+/) {
      printf "%s:%d:%s\n", FILENAME, FNR, $0
    }
  }' "$@"
}
BAD_PROOFS="${OUT}/lean_forbidden_hits.txt"
: > "${BAD_PROOFS}"
while IFS= read -r -d '' lfile; do
  lean_forbidden_scan "${lfile}" >> "${BAD_PROOFS}"
done < <(find "${PROOFS_DIR}" -name '*.lean' -print0 | sort -z)

if [[ -s "${BAD_PROOFS}" ]]; then
  emit_lean_status "GATE_FAIL forbidden sorry/admit/axiom/skipKernelTC detected (see ${BAD_PROOFS})"
  cat "${BAD_PROOFS}" >&2
  exit 1
fi
emit_lean_status "GATE_OK zero sorry/admit/custom axioms/skipKernelTC"

cd "${PROOFS_DIR}"
emit_lean_status "BUILD running lake clean && lake build"
if ! (lake clean && lake build) >"${OUT}/lean_build.log" 2>&1; then
  emit_lean_status "BUILD_FAIL lake build failed (see ${OUT}/lean_build.log)"
  tail -n 40 "${OUT}/lean_build.log" >&2
  exit 1
fi
emit_lean_status "BUILD_OK lake build passed"

# Real kernel-level axiom gate: walk every declaration in the SAL modules and reject any axiom
# outside {propext, Classical.choice, Quot.sound} (sorryAx, Lean.ofReduceBool, and the native
# axioms that native_decide / bv_decide add, which the text grep above cannot see).
emit_lean_status "AXIOMS running lake exe sal-axiom-audit"
if ! lake exe sal-axiom-audit >"${OUT}/lean_axiom_audit.log" 2>&1 \
  || ! grep -q '^AXIOM_AUDIT PASS .* violations=0$' "${OUT}/lean_axiom_audit.log"; then
  emit_lean_status "AXIOMS_FAIL non-standard axiom dependency (see ${OUT}/lean_axiom_audit.log)"
  cat "${OUT}/lean_axiom_audit.log" >&2
  exit 1
fi
emit_lean_status "AXIOMS_OK $(grep '^AXIOM_AUDIT ' "${OUT}/lean_axiom_audit.log" | tail -n 1)"

# Negative self-check: the audit must reject each planted probe (compiled outside the SAL tree).
PROBE_DIR="${OUT}/axiom_probe"
rm -rf "${PROBE_DIR}"
mkdir -p "${PROBE_DIR}/SALAxiomProbe"
write_axiom_probe() {
  printf '%s\nnamespace SALAxiomProbe\n%s\nend SALAxiomProbe\n' "$2" "$3" >"${PROBE_DIR}/SALAxiomProbe/$1.lean"
}
write_axiom_probe NativeDecide '' 'theorem probe : 2 ^ 10 = 1024 := by native_decide'
write_axiom_probe BvDecide 'import Std.Tactic.BVDecide' \
  'theorem probe (x y : BitVec 8) : (x * y) * 3 = (y * 3) * x := by bv_decide'
write_axiom_probe Sorry '' 'theorem probe : 1 = 2 := by sorry'
write_axiom_probe CustomAxiom '' 'axiom probe : False'
PROBE_LEAN_PATH="${PROBE_DIR}:$(lake env printenv LEAN_PATH)"
for probe in NativeDecide BvDecide Sorry CustomAxiom; do
  log="${PROBE_DIR}/${probe}.log"
  if ! lake env lean --root="${PROBE_DIR}" -o "${PROBE_DIR}/SALAxiomProbe/${probe}.olean" \
    "${PROBE_DIR}/SALAxiomProbe/${probe}.lean" >"${log}" 2>&1; then
    emit_lean_status "AXIOMS_PROBE_FAIL probe ${probe} did not compile (see ${log})"
    cat "${log}" >&2
    exit 1
  fi
  if LEAN_PATH="${PROBE_LEAN_PATH}" lake exe sal-axiom-audit "SALAxiomProbe.${probe}" >>"${log}" 2>&1 \
    || ! grep -q '^AXIOM_AUDIT FAIL ' "${log}" || ! grep -q '^VIOLATION SALAxiomProbe.probe ' "${log}"; then
    emit_lean_status "AXIOMS_PROBE_FAIL sal-axiom-audit accepted planted ${probe} (see ${log})"
    cat "${log}" >&2
    exit 1
  fi
done
emit_lean_status "AXIOMS_PROBE_OK native_decide, bv_decide, sorry and axiom probes rejected"
# Kernel re-check of every SAL .olean (and its negative skipKernelTC probe).
source "${REPO_ROOT}/burnin/lean_kernel_check.sh"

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
