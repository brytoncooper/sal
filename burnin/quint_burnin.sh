#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
MODELS_DIR="${REPO_ROOT}/models"
OUT="${OUT:-${REPO_ROOT}/burnin-out}"
DEFAULT_CPUS="$(nproc 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null || echo 4)"
if [[ "${DEFAULT_CPUS}" -gt 16 ]]; then DEFAULT_CPUS=16; fi
SHARDS="${SHARDS:-${DEFAULT_CPUS}}"
MAX_SAMPLES="${MAX_SAMPLES:-10000}"
MAX_STEPS="${MAX_STEPS:-40}"
RUN_APALACHE="${RUN_APALACHE:-1}"
APALACHE_STEPS="${APALACHE_STEPS:-6}"
APALACHE_TIMEOUT="${APALACHE_TIMEOUT:-360}"
APALACHE_JOBS="${APALACHE_JOBS:-7}"
APALACHE_BASE_PORT="${APALACHE_BASE_PORT:-$((18820 + ($$ % 500) * 10))}"
STATUS_FILE="${OUT}/quint_status.txt"
export NO_COLOR=1

if [[ -d "${HOME}/.local/jdk-21/bin" ]]; then
  export PATH="${HOME}/.local/jdk-21/bin:${PATH}"
fi

mkdir -p "${OUT}/quint"
log_status() { printf '%s %s\n' "$(date -u +%H:%M:%SZ)" "$1" | tee -a "${STATUS_FILE}"; }
: > "${STATUS_FILE}"

command -v quint >/dev/null 2>&1 || { log_status "ERROR: quint not found in PATH"; exit 1; }
log_status "START quint=$(quint --version) shards=${SHARDS} samples_per_shard=${MAX_SAMPLES} steps=${MAX_STEPS} run_apalache=${RUN_APALACHE} apalache_steps=${APALACHE_STEPS} apalache_jobs=${APALACHE_JOBS}"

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

has_apalache_runtime() {
  if command -v java >/dev/null 2>&1 || command -v apalache-mc >/dev/null 2>&1 || [[ -n "${APALACHE_HOME:-}" ]]; then
    return 0
  fi
  compgen -G "${HOME}/.quint/apalache-dist-*/apalache/bin/apalache-mc" >/dev/null 2>&1 && return 0
  compgen -G "${HOME}/.quint/apalache-dist-*/bin/apalache-mc" >/dev/null 2>&1 && return 0
  return 1
}

run_one_apalache() {
  local model="$1" port="$2" work_dir="$3" log_file="$4" steps="${APALACHE_STEPS}"
  case "${model}" in
    sal_allocator_budget.qnt) steps="${APALACHE_STEPS_ALLOC:-5}" ;;
    sal_compiler_scheduler.qnt) steps="${APALACHE_STEPS_SCHED:-4}" ;;
  esac
  mkdir -p "${work_dir}"
  local rc=0
  if command -v timeout >/dev/null 2>&1; then
    (cd "${work_dir}" && timeout --kill-after=15 "${APALACHE_TIMEOUT}" \
      quint verify "${MODELS_DIR}/${model}" --invariant=InvAll --max-steps="${steps}" \
      --server-endpoint="localhost:${port}") >"${log_file}" 2>&1 || rc="$?"
  else
    (cd "${work_dir}" && \
      quint verify "${MODELS_DIR}/${model}" --invariant=InvAll --max-steps="${steps}" \
      --server-endpoint="localhost:${port}") >"${log_file}" 2>&1 || rc="$?"
  fi
  pkill -f "apalache\.jar server --port=${port}$" 2>/dev/null || true
  return "${rc}"
}

run_apalache_checks() {
  if [[ "${RUN_APALACHE}" != "1" ]]; then
    log_status "APALACHE skipped (RUN_APALACHE=${RUN_APALACHE})"
    return 0
  fi
  if ! has_apalache_runtime; then
    log_status "APALACHE skipped (java/apalache-mc not installed)"
    return 0
  fi
  local max_jobs="${APALACHE_JOBS}"
  if [[ "${max_jobs}" -lt 1 ]]; then max_jobs=1; fi
  local total="${#MODELS[@]}"
  local idx=0 batch_start batch_end model port work_dir log_file rc
  local pids=() batch_models=() batch_logs=() batch_works=()
  while [[ "${idx}" -lt "${total}" ]]; do
    pids=()
    batch_models=()
    batch_logs=()
    batch_works=()
    batch_start="${idx}"
    batch_end=$((idx + max_jobs))
    if [[ "${batch_end}" -gt "${total}" ]]; then batch_end="${total}"; fi
    for ((j = batch_start; j < batch_end; j++)); do
      model="${MODELS[$j]}"
      port=$((APALACHE_BASE_PORT + j))
      work_dir="${OUT}/quint/apalache_work_${j}_${model%.qnt}"
      log_file="${OUT}/quint/apalache_${model%.qnt}.log"
      rm -rf "${work_dir}"
      run_one_apalache "${model}" "${port}" "${work_dir}" "${log_file}" &
      pids+=("$!")
      batch_models+=("${model}")
      batch_logs+=("${log_file}")
      batch_works+=("${work_dir}")
    done
    for ((k = 0; k < ${#pids[@]}; k++)); do
      rc=0
      wait "${pids[$k]}" || rc="$?"
      rm -rf "${batch_works[$k]}"
      model="${batch_models[$k]}"
      log_file="${batch_logs[$k]}"
      if [[ "${rc}" -eq 0 ]]; then
        log_status "APALACHE_OK ${model} steps=${APALACHE_STEPS}"
      elif [[ "${rc}" -eq 124 ]]; then
        log_status "APALACHE_TIMEOUT ${model} timeout=${APALACHE_TIMEOUT}s (see ${log_file})"
        FAILURES=$((FAILURES + 1))
      else
        log_status "APALACHE_FAIL ${model} rc=${rc} (see ${log_file})"
        FAILURES=$((FAILURES + 1))
      fi
    done
    idx="${batch_end}"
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
check_bug sal_decimal_scope_bug.qnt 0x22 InvNoUseAfterFree InvEditParamPreserved
check_bug sal_gpu_shader_bug.qnt 0x22 InvNoOutOfBoundsAccess
log_status "NEGATIVE_BUGS ok (12/12 planted bugs caught)"

MODELS=(
  sal_allocator_budget.qnt
  sal_capability_sandbox.qnt
  sal_hotswap.qnt
  sal_dst_interleaving.qnt
  sal_compiler_scheduler.qnt
  sal_decimal_scope.qnt
  sal_gpu_shader.qnt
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

run_apalache_checks

if [[ "${FAILURES}" -ne 0 ]]; then
  log_status "DONE status=FAILED failures=${FAILURES}"
  exit 1
fi
log_status "DONE status=PASS models=${#MODELS[@]} planted_bugs=12 shards=${SHARDS}"
