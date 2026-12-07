#!/usr/bin/env bash
# Helper installers and libFuzzer runner sourced by burnin/run_bigbox.sh.

install_swift() {
  [[ "${INSTALL_SWIFT}" == "1" ]] || return 0
  command -v swiftc >/dev/null 2>&1 && return 0
  if command -v apt-get >/dev/null 2>&1; then
    ${SUDO} apt-get update -qq || true
    ${SUDO} env DEBIAN_FRONTEND=noninteractive apt-get install -y -qq \
      libcurl4 libpython3.12 libxml2 libz3-4 || true
  fi
  local ver="${SWIFT_VERSION:-6.1.3}"
  local url="https://download.swift.org/swift-${ver}-release/ubuntu2404/swift-${ver}-RELEASE/swift-${ver}-RELEASE-ubuntu24.04.tar.gz"
  local tmptgz="${TMPDIR:-/tmp}/swift-${ver}-ubuntu24.04.tar.gz"
  echo "[bigbox] installing Swift ${ver} from ${url} into ${HOME}/.local/swift"
  if curl -fsSL "${url}" -o "${tmptgz}" \
    && rm -rf "${HOME}/.local/swift" \
    && mkdir -p "${HOME}/.local/swift" "${HOME}/.local/bin" \
    && tar -xzf "${tmptgz}" --strip-components=1 -C "${HOME}/.local/swift" \
    && ln -sf "${HOME}/.local/swift/usr/bin/swift" "${HOME}/.local/bin/swift" \
    && ln -sf "${HOME}/.local/swift/usr/bin/swiftc" "${HOME}/.local/bin/swiftc"; then
    echo "[bigbox] swiftc installed: $(swiftc --version 2>&1 | head -n 1 || true)"
  else
    echo "[bigbox] warning: Swift ${ver} install failed (continuing fail-soft)"
  fi
  rm -f "${tmptgz}"
}

install_matiec() {
  local lib_dest="${HOME}/.local/share/matiec/lib"
  if [[ -f "${lib_dest}/ieclib.txt" ]]; then
    export MATIEC_INCLUDE_PATH="${lib_dest}"
  fi
  [[ "${INSTALL_ST}" == "1" ]] || return 0
  if command -v iec2c >/dev/null 2>&1 && [[ -f "${lib_dest}/ieclib.txt" ]]; then
    export MATIEC_INCLUDE_PATH="${lib_dest}"
    return 0
  fi
  if command -v apt-get >/dev/null 2>&1; then
    ${SUDO} apt-get update -qq || true
    ${SUDO} env DEBIAN_FRONTEND=noninteractive apt-get install -y -qq autoconf automake flex bison || true
  fi
  local build_dir="${TMPDIR:-/tmp}/matiec-build-$$"
  echo "[bigbox] building matiec (iec2c + ieclib.txt) into ${HOME}/.local"
  rm -rf "${build_dir}"
  mkdir -p "${HOME}/.local/bin" "${lib_dest}"
  if git clone --depth 1 https://github.com/beremiz/matiec.git "${build_dir}" \
    && (cd "${build_dir}" && autoreconf -i && ./configure --prefix="${HOME}/.local" \
      && make -j"$(nproc 2>/dev/null || echo 4)" && make install) \
    && cp -r "${build_dir}/lib/." "${lib_dest}/"; then
    export MATIEC_INCLUDE_PATH="${lib_dest}"
    echo "[bigbox] iec2c installed at $(command -v iec2c || echo "${HOME}/.local/bin/iec2c") (MATIEC_INCLUDE_PATH=${MATIEC_INCLUDE_PATH})"
  else
    echo "[bigbox] warning: matiec (iec2c) build failed (continuing fail-soft)"
  fi
  rm -rf "${build_dir}"
}

install_wgsl_exec() {
  [[ "${INSTALL_WGSL_EXEC:-1}" == "1" ]] || return 0
  if [[ ! -f /usr/share/vulkan/icd.d/lvp_icd.x86_64.json ]] && command -v apt-get >/dev/null 2>&1; then
    echo "[bigbox] installing mesa-vulkan-drivers (LavaPipe software Vulkan ICD)"
    ${SUDO} apt-get update -qq || true
    ${SUDO} env DEBIAN_FRONTEND=noninteractive apt-get install -y -qq mesa-vulkan-drivers || true
  fi
  local runner_manifest="${REPO_ROOT}/tools/wgsl-runner/Cargo.toml"
  if [[ -f "${runner_manifest}" ]] && command -v cargo >/dev/null 2>&1; then
    echo "[bigbox] building sal-wgsl-runner from ${runner_manifest}"
    if cargo build --release --manifest-path "${runner_manifest}"; then
      local built=""
      if [[ -x "${CARGO_TARGET_DIR:-}/release/sal-wgsl-runner" ]]; then
        built="${CARGO_TARGET_DIR}/release/sal-wgsl-runner"
      elif [[ -x "${REPO_ROOT}/tools/wgsl-runner/target/release/sal-wgsl-runner" ]]; then
        built="${REPO_ROOT}/tools/wgsl-runner/target/release/sal-wgsl-runner"
      fi
      if [[ -n "${built}" ]]; then
        mkdir -p "${HOME}/.local/bin"
        cp -f "${built}" "${HOME}/.local/bin/sal-wgsl-runner"
        chmod +x "${HOME}/.local/bin/sal-wgsl-runner"
        echo "[bigbox] sal-wgsl-runner installed at ${HOME}/.local/bin/sal-wgsl-runner"
      fi
    else
      echo "[bigbox] warning: sal-wgsl-runner build failed (continuing fail-soft)"
    fi
  fi
}

install_nightly_and_fuzz() {
  if [[ "${RUN_SANITIZERS:-1}" == "1" || "${RUN_LIBFUZZER:-1}" == "1" ]] && command -v rustup >/dev/null 2>&1; then
    if ! rustup toolchain list 2>/dev/null | grep -q '^nightly' \
      || ! rustup component list --toolchain nightly --installed 2>/dev/null | grep -q '^rust-src'; then
      echo "[bigbox] installing Rust nightly + rust-src for sanitizers/libFuzzer"
      rustup toolchain install nightly --profile minimal --component rust-src || true
    fi
  fi
  if [[ "${RUN_LIBFUZZER:-1}" == "1" ]] && command -v cargo >/dev/null 2>&1 && ! command -v cargo-fuzz >/dev/null 2>&1; then
    echo "[bigbox] installing cargo-fuzz"
    cargo install --locked cargo-fuzz || true
  fi
}

run_libfuzzer_suite() {
  local status_file="${OUT}/libfuzzer_status.txt"
  local fuzz_secs="${FUZZ_SECS:-30}"
  local fuzz_target_dir="${CARGO_TARGET_DIR:-${REPO_ROOT}/target}/fuzz"
  local targets=(fuzz_parse_check fuzz_wasm_encode fuzz_emit_all)
  mkdir -p "${OUT}/fuzz"
  : > "${status_file}"
  log_fuzz() { printf '%s %s\n' "$(date -u +%H:%M:%SZ)" "$1" | tee -a "${status_file}"; }

  if [[ ! -f "${REPO_ROOT}/fuzz/Cargo.toml" ]]; then
    log_fuzz "SKIP fuzz/Cargo.toml not present"
    return 0
  fi
  if ! command -v cargo-fuzz >/dev/null 2>&1 || ! rustup toolchain list 2>/dev/null | grep -q '^nightly'; then
    log_fuzz "SKIP cargo-fuzz or Rust nightly unavailable"
    return 0
  fi

  log_fuzz "START targets=${#targets[@]} secs=${fuzz_secs}"
  cd "${REPO_ROOT}"
  if ! CARGO_TARGET_DIR="${fuzz_target_dir}" cargo +nightly fuzz build >"${OUT}/fuzz/build.log" 2>&1; then
    log_fuzz "BUILD_FAIL cargo +nightly fuzz build failed (see ${OUT}/fuzz/build.log)"
    return 1
  fi
  log_fuzz "BUILD_OK all 3 fuzz targets compiled"

  local pids=() t corpus_dir art_dir log_file rc fails=0
  for t in "${targets[@]}"; do
    corpus_dir="${OUT}/fuzz/corpus_${t}"
    art_dir="${OUT}/fuzz/artifacts_${t}"
    log_file="${OUT}/fuzz/${t}.log"
    mkdir -p "${corpus_dir}" "${art_dir}"
    if command -v timeout >/dev/null 2>&1; then
      CARGO_TARGET_DIR="${fuzz_target_dir}" timeout --kill-after=15 "$((fuzz_secs + 120))" \
        cargo +nightly fuzz run "${t}" "${corpus_dir}" -- \
        -max_total_time="${fuzz_secs}" -artifact_prefix="${art_dir}/" \
        >"${log_file}" 2>&1 &
    else
      CARGO_TARGET_DIR="${fuzz_target_dir}" \
        cargo +nightly fuzz run "${t}" "${corpus_dir}" -- \
        -max_total_time="${fuzz_secs}" -artifact_prefix="${art_dir}/" \
        >"${log_file}" 2>&1 &
    fi
    pids+=("$!")
  done

  for ((i = 0; i < ${#targets[@]}; i++)); do
    t="${targets[$i]}"
    log_file="${OUT}/fuzz/${t}.log"
    rc=0
    wait "${pids[$i]}" || rc="$?"
    if [[ "${rc}" -eq 0 ]]; then
      log_fuzz "FUZZ_OK ${t} secs=${fuzz_secs}"
    else
      log_fuzz "FUZZ_FAIL ${t} rc=${rc} (see ${log_file})"
      fails=$((fails + 1))
    fi
  done

  if [[ "${fails}" -ne 0 ]]; then
    log_fuzz "DONE status=FAILED failures=${fails}"
    return 1
  fi
  log_fuzz "DONE status=PASS targets=${#targets[@]} secs=${fuzz_secs}"
}
