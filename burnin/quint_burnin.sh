#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
MODELS_DIR="${REPO_ROOT}/models"
OUT="${OUT:-${REPO_ROOT}/burnin-out}"
SHARDS="${SHARDS:-$(nproc 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null || echo 4)}"
MAX_SAMPLES="${MAX_SAMPLES:-50000}"
MAX_STEPS="${MAX_STEPS:-40}"
APALACHE_STEPS="${APALACHE_STEPS:-12}"
STATUS_FILE="${OUT}/quint_status.txt"
export NO_COLOR=1

mkdir -p "${OUT}/quint"
log_status() { printf '%s %s\n' "$(date -u +%H:%M:%SZ)" "$1" | tee -a "${STATUS_FILE}"; }
: > "${STATUS_FILE}"

command -v quint >/dev/null 2>&1 || { log_status "ERROR: quint not found in PATH"; exit 1; }
log_status "START quint=$(quint --version) shards=${SHARDS} samples_per_shard=${MAX_SAMPLES} steps=${MAX_STEPS}"

cd "${MODELS_DIR}"
for qfile in ./*.qnt; do
  quint typecheck "${qfile}" >"${OUT}/quint/tc_${qfile#./}.log" 2>&1
done
log_status "TYPECHECK ok (all models)"

check_bug() {
  local file="$1" seed="$2"
  shift 2
  local out
  if out=$(quint run "${file}" --invariant=InvAll --max-samples=500 --max-steps=40 \
      --seed="${seed}" --n-threads=1 --hide=before --invariants "$@" 2>&1); then
    log_status "FAIL planted bug ${file} passed unexpectedly"
    printf '%s\n' "${out}" > "${OUT}/quint/bug_${file}.log"
    return 1
  fi
  printf '%s\n' "${out}" > "${OUT}/quint/bug_${file}.log"
  grep -q '^error: Invariant violated$' <<< "${out}"
  for inv in "$@"; do
    grep -q "❌ ${inv}$" <<< "${out}"
  done
}

check_bug sal_allocator_budget_bug.qnt 0x22 InvZeroLeaksAtTopLevel InvExactRefcounts
check_bug sal_allocator_alias_bug.qnt 0x22 InvNoAliasedEdit
check_bug sal_capability_sandbox_bug.qnt 0x22 InvLinearTokenNoReplay
check_bug sal_hotswap_bug.qnt 0x22 InvNoCodeUseAfterFree
check_bug sal_hotswap_rollback_bug.qnt 0x22 InvStagedRollbackClean
check_bug sal_hotswap_pin_bug.qnt 0x22 InvEpochPinsExact
check_bug sal_dst_interleaving_bug.qnt 0x22 InvNoDuplicateExecution
check_bug sal_compiler_scheduler_stale_bug.qnt 0x22 InvNoStalePublishedArtifact
check_bug sal_compiler_scheduler_cycle_bug.qnt 0x22 InvCycleSafeNoDeadlock
check_bug sal_compiler_dupwork_bug.qnt 0x22 InvZeroDuplicateWorkOnCacheHit
log_status "NEGATIVE_BUGS ok (10/10 planted bugs caught)"

MODELS=(
  sal_allocator_budget.qnt
  sal_capability_sandbox.qnt
  sal_hotswap.qnt
  sal_dst_interleaving.qnt
  sal_compiler_scheduler.qnt
)

FAILURES=0
for model in "${MODELS[@]}"; do
  PIDS=()
  for ((s = 0; s < SHARDS; s++)); do
    seed="$(printf '0x%x' $((0x5a1000 + s * 7919)))"
    log_file="${OUT}/quint/${model%.qnt}_s${s}.log"
    quint run "${model}" --invariant=InvAll --max-samples="${MAX_SAMPLES}" \
      --max-steps="${MAX_STEPS}" --seed="${seed}" --n-threads=1 --verbosity=1 \
      >"${log_file}" 2>&1 &
    PIDS+=("$!")
  done
  model_fail=0
  for pid in "${PIDS[@]}"; do
    if ! wait "${pid}"; then
      model_fail=$((model_fail + 1))
    fi
  done
  if [[ "${model_fail}" -ne 0 ]]; then
    log_status "MODEL_FAIL ${model} failed_shards=${model_fail}/${SHARDS}"
    FAILURES=$((FAILURES + model_fail))
  else
    log_status "MODEL_OK ${model} shards=${SHARDS} total_samples=$((SHARDS * MAX_SAMPLES))"
  fi
done

has_apalache=0
if command -v apalache-mc >/dev/null 2>&1 || [[ -n "${APALACHE_HOME:-}" ]]; then
  has_apalache=1
elif compgen -G "${HOME}/.quint/apalache-dist-*/bin/apalache-mc" >/dev/null 2>&1; then
  has_apalache=1
fi

if [[ "${has_apalache}" -eq 1 ]]; then
  for model in "${MODELS[@]}"; do
    if quint verify "${model}" --invariant=InvAll --max-steps="${APALACHE_STEPS}" \
        >"${OUT}/quint/apalache_${model%.qnt}.log" 2>&1; then
      log_status "APALACHE_OK ${model} steps=${APALACHE_STEPS}"
    else
      log_status "APALACHE_FAIL ${model} (see ${OUT}/quint/apalache_${model%.qnt}.log)"
      FAILURES=$((FAILURES + 1))
    fi
  done
else
  log_status "APALACHE skipped (apalache-mc not installed)"
fi

if [[ "${FAILURES}" -ne 0 ]]; then
  log_status "DONE status=FAILED failures=${FAILURES}"
  exit 1
fi
log_status "DONE status=PASS models=5 planted_bugs=10 shards=${SHARDS}"
