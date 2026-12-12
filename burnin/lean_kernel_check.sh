#!/usr/bin/env bash
# Sourced by lean_verify.sh from proofs/ after `lake build` (uses OUT, emit_lean_status and
# lean_forbidden_scan). `#print axioms` and sal-axiom-audit trust the elaborated environment:
# `set_option debug.skipKernelTC true` (or a meta `addDecl`) can add an ill-typed proof of `False`
# that depends on zero axioms. leanchecker replays every declaration through the Lean kernel, so
# such environment hacking is rejected. Lean 4.36 `leanchecker SAL` replays modules in parallel
# and segfaults on this tree, so one aggregator module imports every SAL source module and is
# replayed sequentially with `--fresh` (a full kernel replay of Init, Std and all of SAL). The
# `lean_exe` roots each define `main` and cannot be imported together: each is replayed alone.
LEANCHECKER="$(lake env which leanchecker)"
LAKE_LEAN_PATH="$(lake env printenv LEAN_PATH)"
KDIR="${OUT}/kernel_check"
rm -rf "${KDIR}"
mkdir -p "${KDIR}/SALKernelProbe"
find SAL SAL.lean -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort >"${KDIR}/modules.txt"
{ grep -lE '^(unsafe |private |public )*def main' -r SAL SAL.lean || true; } | sed 's/\.lean$//; s#/#.#g' | sort >"${KDIR}/mains.txt"
comm -23 "${KDIR}/modules.txt" "${KDIR}/mains.txt" | sed 's/^/import /' >"${KDIR}/SALKernelAll.lean"
KMODS="$(wc -l <"${KDIR}/modules.txt" | tr -d ' ')"
emit_lean_status "KERNEL running leanchecker --fresh over ${KMODS} SAL modules"
KERNEL_BAD=""
if ! lake env lean --root="${KDIR}" -o "${KDIR}/SALKernelAll.olean" "${KDIR}/SALKernelAll.lean" \
  >"${OUT}/lean_kernel_check.log" 2>&1 \
  || ! LEAN_PATH="${KDIR}:${LAKE_LEAN_PATH}" "${LEANCHECKER}" --fresh SALKernelAll \
  >>"${OUT}/lean_kernel_check.log" 2>&1; then
  KERNEL_BAD=1
fi
while read -r kmain; do
  LEAN_PATH="${LAKE_LEAN_PATH}" "${LEANCHECKER}" "${kmain}" >>"${OUT}/lean_kernel_check.log" 2>&1 || KERNEL_BAD=1
done <"${KDIR}/mains.txt"
if [[ -n "${KERNEL_BAD:-}" ]]; then
  emit_lean_status "KERNEL_FAIL leanchecker rejected the SAL environment (see ${OUT}/lean_kernel_check.log)"
  tail -n 40 "${OUT}/lean_kernel_check.log" >&2
  exit 1
fi
emit_lean_status "KERNEL_OK leanchecker --fresh replayed all ${KMODS} SAL modules"

# Negative self-check: a skipKernelTC proof of `False` (zero axioms) must be rejected by both the
# forbidden-token gate and leanchecker.
KPROBE="${KDIR}/SALKernelProbe/SkipKernelTC.lean"
KLOG="${KDIR}/SkipKernelTC.log"
cat >"${KPROBE}" <<'LEAN'
import Lean
open Lean in
set_option debug.skipKernelTC true in
run_meta addDecl (.thmDecl { name := `SALKernelProbe.probe, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })
theorem SALKernelProbe.falseProof : False := SALKernelProbe.probe
#print axioms SALKernelProbe.falseProof
LEAN
if ! lake env lean --root="${KDIR}" -o "${KDIR}/SALKernelProbe/SkipKernelTC.olean" "${KPROBE}" >"${KLOG}" 2>&1; then
  emit_lean_status "KERNEL_PROBE_FAIL skipKernelTC probe did not compile (see ${KLOG})"
  cat "${KLOG}" >&2
  exit 1
fi
if [[ -z "$(lean_forbidden_scan "${KPROBE}")" ]]; then
  emit_lean_status "KERNEL_PROBE_FAIL forbidden-token gate accepted skipKernelTC"
  exit 1
fi
if LEAN_PATH="${KDIR}:${LAKE_LEAN_PATH}" "${LEANCHECKER}" SALKernelProbe.SkipKernelTC >>"${KLOG}" 2>&1 \
  || ! grep -q "(kernel) declaration type mismatch, 'SALKernelProbe.probe'" "${KLOG}"; then
  emit_lean_status "KERNEL_PROBE_FAIL leanchecker accepted the skipKernelTC proof of False (see ${KLOG})"
  cat "${KLOG}" >&2
  exit 1
fi
emit_lean_status "KERNEL_PROBE_OK skipKernelTC proof of False rejected by the token gate and leanchecker"
