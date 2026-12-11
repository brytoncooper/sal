#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
OUT="${OUT:-${REPO_ROOT}/burnin-out}"
SANITIZER_TIMEOUT="${SANITIZER_TIMEOUT:-600}"
SANITIZER_THREADS="${SANITIZER_THREADS:-4}"
SAN_TARGET_BASE="${CARGO_TARGET_DIR:-${REPO_ROOT}/target}/sanitizers"
STATUS_FILE="${OUT}/sanitizer_status.txt"
START_EPOCH="${SECONDS}"

mkdir -p "${OUT}/sanitizers"
emit_san_status() {
  local elapsed=$((SECONDS - START_EPOCH))
  printf '[san +%ss] %s\n' "${elapsed}" "$1" | tee -a "${STATUS_FILE}"
}
: > "${STATUS_FILE}"

if ! command -v rustup >/dev/null 2>&1 || ! command -v cargo >/dev/null 2>&1; then
  emit_san_status "SKIP rustup/cargo not found in PATH"
  exit 0
fi

if ! rustup toolchain list 2>/dev/null | grep -q '^nightly'; then
  emit_san_status "SKIP no nightly toolchain installed (install with: rustup toolchain install nightly --component rust-src)"
  exit 0
fi

HOST_TRIPLE="$(rustc +nightly -vV 2>/dev/null | awk '/^host:/ {print $2}')"
if [[ "${HOST_TRIPLE}" != "x86_64-unknown-linux-gnu" ]]; then
  emit_san_status "SKIP unsupported sanitizer host=${HOST_TRIPLE:-unknown} (requires x86_64-unknown-linux-gnu)"
  exit 0
fi

HAS_RUST_SRC=0
if rustup component list --toolchain nightly --installed 2>/dev/null | grep -q '^rust-src'; then
  HAS_RUST_SRC=1
fi

emit_san_status "START host=${HOST_TRIPLE} rustc=$(rustc +nightly --version) rust_src=${HAS_RUST_SRC}"
cd "${REPO_ROOT}"

FAILURES=0
PASSED=0

run_san_suite() {
  local san="$1" label="$2" target_dir="$3"
  shift 3
  local log_file="${OUT}/sanitizers/${san}_${label}.log"
  local rc=0
  local -a extra_build_flags=()
  if [[ "${san}" == "tsan" && "${HAS_RUST_SRC}" -eq 1 ]]; then
    extra_build_flags=(-Z build-std)
  fi
  emit_san_status "RUN ${san} ${label}"
  if [[ "${san}" == "asan" ]]; then
    if command -v timeout >/dev/null 2>&1; then
      CARGO_TARGET_DIR="${target_dir}" \
      RUSTFLAGS="-Z sanitizer=address" \
      ASAN_OPTIONS="detect_leaks=0:halt_on_error=1" \
        timeout --kill-after=15 "${SANITIZER_TIMEOUT}" \
        cargo +nightly test --target "${HOST_TRIPLE}" "$@" -- --test-threads="${SANITIZER_THREADS}" \
        >"${log_file}" 2>&1 || rc="$?"
    else
      CARGO_TARGET_DIR="${target_dir}" \
      RUSTFLAGS="-Z sanitizer=address" \
      ASAN_OPTIONS="detect_leaks=0:halt_on_error=1" \
        cargo +nightly test --target "${HOST_TRIPLE}" "$@" -- --test-threads="${SANITIZER_THREADS}" \
        >"${log_file}" 2>&1 || rc="$?"
    fi
  else
    if command -v timeout >/dev/null 2>&1; then
      CARGO_TARGET_DIR="${target_dir}" \
      RUSTFLAGS="-Z sanitizer=thread" \
      TSAN_OPTIONS="halt_on_error=1:second_deadlock_stack=1" \
        timeout --kill-after=15 "${SANITIZER_TIMEOUT}" \
        cargo +nightly test "${extra_build_flags[@]}" --target "${HOST_TRIPLE}" "$@" -- --test-threads="${SANITIZER_THREADS}" \
        >"${log_file}" 2>&1 || rc="$?"
    else
      CARGO_TARGET_DIR="${target_dir}" \
      RUSTFLAGS="-Z sanitizer=thread" \
      TSAN_OPTIONS="halt_on_error=1:second_deadlock_stack=1" \
        cargo +nightly test "${extra_build_flags[@]}" --target "${HOST_TRIPLE}" "$@" -- --test-threads="${SANITIZER_THREADS}" \
        >"${log_file}" 2>&1 || rc="$?"
    fi
  fi
  if [[ "${rc}" -eq 0 ]]; then
    emit_san_status "PASS ${san} ${label}"
    PASSED=$((PASSED + 1))
  elif [[ "${rc}" -eq 124 ]]; then
    emit_san_status "TIMEOUT ${san} ${label} timeout=${SANITIZER_TIMEOUT}s (see ${log_file})"
    FAILURES=$((FAILURES + 1))
  else
    emit_san_status "FAIL ${san} ${label} rc=${rc} (see ${log_file})"
    FAILURES=$((FAILURES + 1))
  fi
}

# AddressSanitizer suites (sal-core, sal-sace, sal-mir, targeted sal-native runtime/WASM, sal-emit
# emitter, and sal-codegen cross-backend JIT/hardening tests).
run_san_suite asan sal-core "${SAN_TARGET_BASE}/asan" -p sal-core --lib --tests
run_san_suite asan sal-sace "${SAN_TARGET_BASE}/asan" -p sal-sace --lib --tests
run_san_suite asan sal-mir "${SAN_TARGET_BASE}/asan" -p sal-mir --lib
run_san_suite asan sal-native "${SAN_TARGET_BASE}/asan" -p sal-native \
  --lib --test runtime_rt --test pool_cow_exec --test wasm_exec
run_san_suite asan sal-emit "${SAN_TARGET_BASE}/asan" -p sal-emit --lib --test emit_hardening
run_san_suite asan sal-codegen "${SAN_TARGET_BASE}/asan" -p sal-codegen \
  --test native_exec --test backend_hardening

# ThreadSanitizer suites (sal-core, sal-sace, sal-mir, targeted sal-native runtime, sal-emit
# emitter, and sal-codegen cross-backend hardening tests).
run_san_suite tsan sal-core "${SAN_TARGET_BASE}/tsan" -p sal-core --lib --tests
run_san_suite tsan sal-sace "${SAN_TARGET_BASE}/tsan" -p sal-sace --lib --tests
run_san_suite tsan sal-mir "${SAN_TARGET_BASE}/tsan" -p sal-mir --lib
run_san_suite tsan sal-native "${SAN_TARGET_BASE}/tsan" -p sal-native --lib --test runtime_rt
run_san_suite tsan sal-emit "${SAN_TARGET_BASE}/tsan" -p sal-emit --lib --test emit_hardening
run_san_suite tsan sal-codegen "${SAN_TARGET_BASE}/tsan" -p sal-codegen --test backend_hardening

if [[ "${FAILURES}" -ne 0 ]]; then
  emit_san_status "DONE status=FAILED passed=${PASSED} failures=${FAILURES}"
  exit 1
fi
emit_san_status "DONE status=PASS passed=${PASSED} failures=0"
