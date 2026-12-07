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
APALACHE_BASE_PORT="${APALACHE_BASE_PORT:-$((18820 + ($$ % 500) * 64))}"
export NO_COLOR=1

if [[ -d "${HOME}/.local/jdk-21/bin" ]]; then
  export PATH="${HOME}/.local/jdk-21/bin:${PATH}"
fi

mkdir -p "${OUT}/quint"
OUT="$(cd -- "${OUT}" && pwd)"
STATUS_FILE="${OUT}/quint_status.txt"
log_status() { printf '%s %s\n' "$(date -u +%H:%M:%SZ)" "$1" | tee -a "${STATUS_FILE}"; }
: > "${STATUS_FILE}"

command -v quint >/dev/null 2>&1 || { log_status "ERROR: quint not found in PATH"; exit 1; }
log_status "START quint=$(quint --version) shards=${SHARDS} samples_per_shard=${MAX_SAMPLES} steps=${MAX_STEPS} run_apalache=${RUN_APALACHE} apalache_steps=${APALACHE_STEPS} apalache_jobs=${APALACHE_JOBS}"

cd "${MODELS_DIR}"
for qfile in ./*.qnt ./bmc/*.qnt; do
  name="${qfile#./}"
  quint typecheck "${qfile}" >"${OUT}/quint/tc_${name//\//_}.log" 2>&1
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

apalache_depth() {
  case "$1" in
    sal_allocator_budget.qnt) printf '%s\n' "${APALACHE_STEPS_ALLOC:-5}" ;;
    sal_compiler_scheduler.qnt) printf '%s\n' "${APALACHE_STEPS_SCHED:-4}" ;;
    *) printf '%s\n' "${APALACHE_STEPS}" ;;
  esac
}

# The finite encodings cover the default depths. Use the full models for deeper checks.
apalache_model_dir() {
  case "$1:$2" in
    sal_allocator_budget.qnt:[1-5]|sal_compiler_scheduler.qnt:[1-4])
      printf '%s\n' "${MODELS_DIR}/bmc" ;;
    *) printf '%s\n' "${MODELS_DIR}" ;;
  esac
}

apalache_invariants() {
  local source
  case "$1" in
    sal_allocator_budget.qnt) source=sal_allocator_invariants.qnt ;;
    sal_capability_sandbox.qnt) source=sal_capability_invariants.qnt ;;
    sal_hotswap.qnt) source=sal_hotswap_invariants.qnt ;;
    sal_dst_interleaving.qnt) source=sal_dst_invariants.qnt ;;
    sal_compiler_scheduler.qnt) source=sal_compiler_invariants.qnt ;;
    *) source="$1" ;;
  esac
  awk '/^[[:space:]]*val Inv[A-Za-z0-9_]+[[:space:]]*=/ && $2 != "InvAll" { print $2 }' \
    "$(apalache_model_dir "$1" "$2")/${source}"
}

apalache_job_limit() {
  # The default Apalache heap is 4 GiB. Leave another GiB per job for
  # native Z3, JVM overhead and the Quint process.
  local available=0 group limit used remaining cap
  if [[ -r /proc/meminfo ]]; then
    available="$(awk '/^MemAvailable:/ { print $2 * 1024 }' OFMT=%.0f /proc/meminfo)"
    group="$(awk -F: '$1 == "0" { print $3 }' /proc/self/cgroup)"
    # Account for limits on the current cgroup or any of its ancestors.
    while [[ -n "${group}" ]]; do
      local dir="/sys/fs/cgroup${group%/}"
      if [[ -r "${dir}/memory.max" && -r "${dir}/memory.current" ]]; then
        read -r limit < "${dir}/memory.max"
        read -r used < "${dir}/memory.current"
        if [[ "${limit}" != max ]]; then
          remaining=$((limit - used))
          if (( remaining < available )); then available="${remaining}"; fi
        fi
      fi
      group="${group%/*}"
    done
  elif command -v sysctl >/dev/null 2>&1; then
    available="$(sysctl -n hw.memsize 2>/dev/null || echo 0)"
    available=$((available / 2))
  fi
  cap=$((available / (5 * 1024 * 1024 * 1024)))
  if (( cap > DEFAULT_CPUS )); then cap="${DEFAULT_CPUS}"; fi
  if (( cap > APALACHE_JOBS )); then cap="${APALACHE_JOBS}"; fi
  if (( cap < 1 )); then cap=1; fi
  printf '%s\n' "${cap}"
}

run_one_apalache() {
  local model="$1" invariant="$2" port="$3" steps="$4"
  local name="${model%.qnt}_${invariant}"
  local log_file="${OUT}/quint/apalache_${name}.log" work_dir
  work_dir="$(mktemp -d "${OUT}/quint/apalache_${name}.XXXXXXXX")" || return 1
  local rc=0 started="${SECONDS}"
  local verify_cmd=(quint verify "$(apalache_model_dir "${model}" "${steps}")/${model}" --invariant="${invariant}"
    --max-steps="${steps}" --server-endpoint="localhost:${port}")
  if command -v timeout >/dev/null 2>&1; then
    verify_cmd=(timeout --kill-after=15 "${APALACHE_TIMEOUT}" "${verify_cmd[@]}")
  fi
  (cd "${work_dir}" && TMPDIR="${PWD}" "${verify_cmd[@]}") >"${log_file}" 2>&1 || rc="$?"
  rm -rf "${work_dir}"
  local detail="${model} ${invariant} steps=${steps} elapsed=$((SECONDS - started))s"
  case "${rc}" in
    0) log_status "APALACHE_OK ${detail}" ;;
    124|137) log_status "APALACHE_TIMEOUT ${detail} timeout=${APALACHE_TIMEOUT}s (see ${log_file})" ;;
    *) log_status "APALACHE_FAIL ${detail} rc=${rc} (see ${log_file})" ;;
  esac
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
  local max_jobs model invariant steps names i worker pid
  local task_models=() task_invariants=() task_depths=() pids=()
  for model in "${MODELS[@]}"; do
    steps="$(apalache_depth "${model}")"
    names="$(apalache_invariants "${model}" "${steps}")"
    if [[ -z "${names}" ]]; then
      log_status "APALACHE_FAIL ${model} no named invariants found"
      FAILURES=$((FAILURES + 1))
      continue
    fi
    while IFS= read -r invariant; do
      task_models+=("${model}")
      task_invariants+=("${invariant}")
      task_depths+=("${steps}")
    done <<< "${names}"
  done
  local total="${#task_models[@]}"
  max_jobs="$(apalache_job_limit)"
  if (( max_jobs > total )); then max_jobs="${total}"; fi
  if (( APALACHE_BASE_PORT < 1 || APALACHE_BASE_PORT + total - 1 > 65535 )); then
    log_status "APALACHE_FAIL port range out of bounds (base=${APALACHE_BASE_PORT} tasks=${total})"
    FAILURES=$((FAILURES + 1))
    return 0
  fi
  log_status "APALACHE_START tasks=${total} jobs=${max_jobs}"
  # Give each worker a stride through the queue so a slow check does not
  # delay the next job on every other worker.
  for ((worker = 0; worker < max_jobs; worker++)); do
    (
      failed=0
      for ((i = worker; i < total; i += max_jobs)); do
        run_one_apalache "${task_models[i]}" "${task_invariants[i]}" \
          "$((APALACHE_BASE_PORT + i))" "${task_depths[i]}" || failed=$((failed + 1))
      done
      exit "${failed}"
    ) &
    pids+=("$!")
  done
  for pid in "${pids[@]}"; do
    wait "${pid}" || FAILURES=$((FAILURES + $?))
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
