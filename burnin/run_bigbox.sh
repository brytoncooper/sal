#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
DURATION="${DURATION:-600}"
THREADS="${THREADS:-$(nproc 2>/dev/null || echo 16)}"
SACE_SYMBOLS="${SACE_SYMBOLS:-50000}"
QUINT_SAMPLES="${QUINT_SAMPLES:-10000}"
QUINT_SHARDS="${QUINT_SHARDS:-16}"
QUINT_VERSION="${QUINT_VERSION:-0.35.0}"
KOTLIN_VERSION="${KOTLIN_VERSION:-2.1.20}"
INSTALL_DEPS="${INSTALL_DEPS:-1}"
INSTALL_APALACHE="${INSTALL_APALACHE:-1}"
INSTALL_SWIFT="${INSTALL_SWIFT:-1}"
INSTALL_KOTLIN="${INSTALL_KOTLIN:-1}"
INSTALL_ST="${INSTALL_ST:-1}"
OUT="${OUT:-${REPO_ROOT}/burnin-results}"
TARBALL="${TARBALL:-${REPO_ROOT}/burnin-results.tar.gz}"

SUDO=""
if [[ "$(id -u)" -ne 0 ]] && command -v sudo >/dev/null 2>&1; then SUDO="sudo"; fi

setup_nvme() {
  local mp="/mnt/nvme" disks name dtype model dev kids holders mounts fstype
  if ! mountpoint -q "${mp}" 2>/dev/null && command -v lsblk >/dev/null 2>&1; then
    if disks="$(lsblk -dn -o NAME,TYPE,MODEL 2>/dev/null)"; then
      while read -r name dtype model; do
        [[ -n "${name}" && "${name}" =~ ^[A-Za-z0-9._-]+$ ]] || continue
        [[ "${dtype}" == "disk" && "${model}" == *"Amazon EC2 NVMe Instance Storage"* ]] || continue
        dev="/dev/${name}"
        kids="$(lsblk -ln "${dev}" 2>/dev/null)" && [[ -n "${kids}" ]] && [[ "$(printf '%s\n' "${kids}" | wc -l | tr -d '[:space:]')" -eq 1 ]] || continue
        [[ -d "/sys/block/${name}/holders" ]] && holders="$(ls -A "/sys/block/${name}/holders" 2>/dev/null)" && [[ -z "${holders}" ]] || continue
        mounts="$(lsblk -lno MOUNTPOINT "${dev}" 2>/dev/null)" && [[ -z "${mounts//[[:space:]]/}" ]] || continue
        fstype="$(lsblk -dn -o FSTYPE "${dev}" 2>/dev/null)" || continue
        fstype="${fstype//[[:space:]]/}"
        if [[ -z "${fstype}" ]]; then
          echo "[bigbox] formatting unformatted instance NVMe ${dev} at ${mp}"
          if ${SUDO} mkdir -p "${mp}" && ${SUDO} mkfs.ext4 -q "${dev}" \
            && ${SUDO} mount -o noatime,nodiratime "${dev}" "${mp}" \
            && ${SUDO} chown -R "$(id -u):$(id -g)" "${mp}"; then break; fi
        elif [[ "${fstype}" == "ext4" ]]; then
          echo "[bigbox] mounting existing ext4 instance NVMe ${dev} at ${mp}"
          if ${SUDO} mkdir -p "${mp}" && ${SUDO} mount -o noatime,nodiratime "${dev}" "${mp}" \
            && ${SUDO} chown -R "$(id -u):$(id -g)" "${mp}"; then break; fi
        fi
      done <<< "${disks}"
    fi
  fi
  if mountpoint -q "${mp}" 2>/dev/null && [[ -w "${mp}" ]]; then
    mkdir -p "${mp}/tmp" "${mp}/target"
    export TMPDIR="${mp}/tmp" CARGO_TARGET_DIR="${mp}/target"
    echo "[bigbox] using NVMe scratch: TMPDIR=${TMPDIR} CARGO_TARGET_DIR=${CARGO_TARGET_DIR}"
  else
    export TMPDIR="${TMPDIR:-/tmp}"
    mkdir -p "${TMPDIR}"
    echo "[bigbox] no safe instance NVMe found; falling back to TMPDIR=${TMPDIR}"
  fi
}
ensure_java() {
  command -v java >/dev/null 2>&1 && return 0
  if command -v apt-get >/dev/null 2>&1; then
    echo "[bigbox] installing openjdk-21-jre-headless"
    ${SUDO} apt-get update -qq || true
    ${SUDO} DEBIAN_FRONTEND=noninteractive apt-get install -y -qq openjdk-21-jre-headless || true
  fi
}

bootstrap_apalache() {
  [[ "${INSTALL_APALACHE}" == "1" ]] || return 0
  ensure_java
  if command -v apalache-mc >/dev/null 2>&1 || [[ -n "${APALACHE_HOME:-}" ]] \
    || compgen -G "${HOME}/.quint/apalache-dist-*/bin/apalache-mc" >/dev/null 2>&1; then
    echo "[bigbox] apalache-mc already present"
    return 0
  fi
  if ! command -v quint >/dev/null 2>&1 || ! command -v java >/dev/null 2>&1; then
    echo "[bigbox] warning: skipping apalache bootstrap (quint or java missing)"
    return 0
  fi
  local probe="${TMPDIR:-/tmp}/sal_apalache_probe_$$.qnt"
  printf 'module sal_apalache_probe_%s {\n  var x: int\n  action init = { x'\'' = 0 }\n  action step = { x'\'' = x }\n  val Inv = x == 0\n}\n' "$$" > "${probe}"
  echo "[bigbox] bootstrapping Apalache via 1-step quint verify probe"
  local rc=0
  if command -v timeout >/dev/null 2>&1; then
    timeout --kill-after=15 180 quint verify "${probe}" --invariant=Inv --max-steps=1 >/dev/null 2>&1 || rc="$?"
  else
    quint verify "${probe}" --invariant=Inv --max-steps=1 >/dev/null 2>&1 || rc="$?"
  fi
  rm -f "${probe}"
  if [[ "${rc}" -eq 0 ]] || compgen -G "${HOME}/.quint/apalache-dist-*/bin/apalache-mc" >/dev/null 2>&1; then
    echo "[bigbox] Apalache bootstrap complete"
  else
    echo "[bigbox] warning: Apalache bootstrap failed (rc=${rc}); continuing fail-soft"
  fi
}

install_kotlin() {
  [[ "${INSTALL_KOTLIN}" == "1" ]] || return 0
  ensure_java
  command -v kotlinc >/dev/null 2>&1 && return 0
  if ! command -v unzip >/dev/null 2>&1 && command -v apt-get >/dev/null 2>&1; then
    ${SUDO} apt-get update -qq || true
    ${SUDO} DEBIAN_FRONTEND=noninteractive apt-get install -y -qq unzip || true
  fi
  local url="https://github.com/JetBrains/kotlin/releases/download/v${KOTLIN_VERSION}/kotlin-compiler-${KOTLIN_VERSION}.zip"
  local tmpzip="${TMPDIR:-/tmp}/kotlin-compiler-${KOTLIN_VERSION}.zip"
  echo "[bigbox] installing kotlinc ${KOTLIN_VERSION} into ${HOME}/.local/kotlin"
  if curl -fsSL "${url}" -o "${tmpzip}" \
    && rm -rf "${HOME}/.local/kotlin" \
    && mkdir -p "${HOME}/.local/kotlin" "${HOME}/.local/bin" \
    && unzip -q "${tmpzip}" -d "${HOME}/.local/kotlin" \
    && ln -sf "${HOME}/.local/kotlin/kotlinc/bin/kotlinc" "${HOME}/.local/bin/kotlinc"; then
    echo "[bigbox] kotlinc installed: $(kotlinc -version 2>&1 || true)"
  else
    echo "[bigbox] warning: kotlinc install failed (continuing fail-soft)"
  fi
  rm -f "${tmpzip}"
}

install_swift() {
  [[ "${INSTALL_SWIFT}" == "1" ]] || return 0
  export PATH="${HOME}/.local/share/swiftly/bin:${PATH}"
  command -v swiftc >/dev/null 2>&1 && return 0
  if ! command -v swiftly >/dev/null 2>&1; then
    echo "[bigbox] installing swiftly for swiftc"
    curl -fsSL https://download.swift.org/swiftly/linux/swiftly-install.sh \
      | bash -s -- -y --quiet-shell-followup || true
    export PATH="${HOME}/.local/share/swiftly/bin:${PATH}"
  fi
  if command -v swiftly >/dev/null 2>&1 && ! command -v swiftc >/dev/null 2>&1; then
    echo "[bigbox] installing latest Swift toolchain via swiftly"
    swiftly install latest --use || swiftly install latest || true
    export PATH="${HOME}/.local/share/swiftly/bin:${PATH}"
  fi
}

install_matiec() {
  [[ "${INSTALL_ST}" == "1" ]] || return 0
  command -v iec2c >/dev/null 2>&1 && return 0
  if command -v apt-get >/dev/null 2>&1; then
    ${SUDO} apt-get update -qq || true
    ${SUDO} DEBIAN_FRONTEND=noninteractive apt-get install -y -qq autoconf automake flex bison || true
  fi
  local build_dir="${TMPDIR:-/tmp}/matiec-build-$$"
  echo "[bigbox] building matiec (iec2c) into ${HOME}/.local"
  rm -rf "${build_dir}"
  mkdir -p "${HOME}/.local/bin"
  if git clone --depth 1 https://github.com/beremiz/matiec.git "${build_dir}" \
    && (cd "${build_dir}" && autoreconf -i && ./configure --prefix="${HOME}/.local" \
      && make -j"$(nproc 2>/dev/null || echo 4)" && make install); then
    echo "[bigbox] iec2c installed at $(command -v iec2c || echo "${HOME}/.local/bin/iec2c")"
  else
    echo "[bigbox] warning: matiec (iec2c) build failed (continuing fail-soft)"
  fi
  rm -rf "${build_dir}"
}

install_toolchains() {
  [[ "${INSTALL_DEPS}" == "1" ]] || return 0
  if command -v apt-get >/dev/null 2>&1 && { ! command -v cc >/dev/null 2>&1 || ! command -v curl >/dev/null 2>&1 || ! command -v unzip >/dev/null 2>&1; }; then
    ${SUDO} apt-get update -qq
    ${SUDO} DEBIAN_FRONTEND=noninteractive apt-get install -y -qq build-essential curl git pkg-config ca-certificates unzip
  fi
  export PATH="${HOME}/.local/bin:${HOME}/.local/share/swiftly/bin:${HOME}/.cargo/bin:${HOME}/.elan/bin:${PATH}"
  if ! command -v cargo >/dev/null 2>&1; then
    curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y --default-toolchain stable
    export PATH="${HOME}/.cargo/bin:${PATH}"
  fi
  if ! command -v lake >/dev/null 2>&1; then
    curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --no-modify-path
    export PATH="${HOME}/.elan/bin:${PATH}"
  fi
  if ! command -v node >/dev/null 2>&1 && command -v apt-get >/dev/null 2>&1; then
    curl -fsSL https://deb.nodesource.com/setup_22.x | ${SUDO} -E bash -
    ${SUDO} apt-get install -y -qq nodejs
  fi
  if ! command -v quint >/dev/null 2>&1 && command -v npm >/dev/null 2>&1; then
    ${SUDO} npm install -g "@informalsystems/quint@${QUINT_VERSION}"
  fi
  if ! command -v naga >/dev/null 2>&1 && command -v cargo >/dev/null 2>&1; then
    echo "[bigbox] installing naga-cli (WGSL validator)"
    cargo install --locked naga-cli || true
  fi
  bootstrap_apalache
  install_kotlin
  install_swift
  install_matiec
}

print_toolchain_matrix() {
  local st_cc st_node st_rustc st_swiftc st_kotlinc st_iec2c st_naga st_lake st_quint st_apalache
  st_cc="$(command -v cc >/dev/null 2>&1 && echo '[ACTIVE]' || echo '[MISSING]')"
  st_node="$(command -v node >/dev/null 2>&1 && echo '[ACTIVE]' || echo '[MISSING]')"
  st_rustc="$(command -v rustc >/dev/null 2>&1 && echo '[ACTIVE]' || echo '[MISSING]')"
  st_swiftc="$(command -v swiftc >/dev/null 2>&1 && echo '[ACTIVE]' || echo '[MISSING]')"
  st_kotlinc="$(command -v kotlinc >/dev/null 2>&1 && echo '[ACTIVE]' || echo '[MISSING]')"
  st_iec2c="$(command -v iec2c >/dev/null 2>&1 && echo '[ACTIVE]' || echo '[MISSING]')"
  st_naga="$(command -v naga >/dev/null 2>&1 && echo '[ACTIVE]' || echo '[MISSING]')"
  st_lake="$(command -v lake >/dev/null 2>&1 && echo '[ACTIVE]' || echo '[MISSING]')"
  st_quint="$(command -v quint >/dev/null 2>&1 && echo '[ACTIVE]' || echo '[MISSING]')"
  if command -v java >/dev/null 2>&1 && { command -v apalache-mc >/dev/null 2>&1 || [[ -n "${APALACHE_HOME:-}" ]] || compgen -G "${HOME}/.quint/apalache-dist-*/bin/apalache-mc" >/dev/null 2>&1 || command -v quint >/dev/null 2>&1; }; then
    st_apalache='[ACTIVE]'
  else
    st_apalache='[MISSING]'
  fi
  {
    printf '=== SAL 10-Target & Formal Verification Toolchain Matrix ===\n'
    printf '  %-16s %s\n' 'JIT (Cranelift)' '[ACTIVE]'
    printf '  %-16s %s\n' 'AOT/cc' "${st_cc}"
    printf '  %-16s %s\n' 'WASM/node' "${st_node}"
    printf '  %-16s %s\n' 'C11/cc' "${st_cc}"
    printf '  %-16s %s\n' 'Rust/rustc' "${st_rustc}"
    printf '  %-16s %s\n' 'JS/node' "${st_node}"
    printf '  %-16s %s\n' 'Swift/swiftc' "${st_swiftc}"
    printf '  %-16s %s\n' 'Kotlin/kotlinc' "${st_kotlinc}"
    printf '  %-16s %s\n' 'PLC ST/iec2c' "${st_iec2c}"
    printf '  %-16s %s\n' 'WGSL/naga' "${st_naga}"
    printf '  %-16s %s\n' 'Lean/lake' "${st_lake}"
    printf '  %-16s %s\n' 'Quint/quint' "${st_quint}"
    printf '  %-16s %s\n' 'Apalache/java' "${st_apalache}"
    printf '============================================================\n'
  } | tee "${OUT}/toolchain_matrix.txt"
}

mkdir -p "${OUT}"
setup_nvme
install_toolchains
export PATH="${HOME}/.local/bin:${HOME}/.local/share/swiftly/bin:${HOME}/.cargo/bin:${HOME}/.elan/bin:${PATH}"
cd "${REPO_ROOT}"
cargo build --release -p sal-burnin
print_toolchain_matrix

LEAN_PID="" QUINT_PID=""
if command -v lake >/dev/null 2>&1; then
  OUT="${OUT}" bash "${REPO_ROOT}/burnin/lean_verify.sh" >"${OUT}/lean_runner.log" 2>&1 &
  LEAN_PID="$!"
fi
if command -v quint >/dev/null 2>&1; then
  EFF_QUINT_SHARDS="${THREADS}"
  if [[ "${EFF_QUINT_SHARDS}" -gt "${QUINT_SHARDS}" ]]; then EFF_QUINT_SHARDS="${QUINT_SHARDS}"; fi
  OUT="${OUT}" SHARDS="${EFF_QUINT_SHARDS}" MAX_SAMPLES="${QUINT_SAMPLES}" \
    RUN_APALACHE="${RUN_APALACHE:-${INSTALL_APALACHE}}" \
    bash "${REPO_ROOT}/burnin/quint_burnin.sh" >"${OUT}/quint_runner.log" 2>&1 &
  QUINT_PID="$!"
fi

BIN="${CARGO_TARGET_DIR:-${REPO_ROOT}/target}/release/sal-burnin"
BURNIN_RC=0
if command -v timeout >/dev/null 2>&1; then
  timeout --kill-after=30 "$((DURATION + 300))" "${BIN}" --mode all --duration "${DURATION}" \
    --threads "${THREADS}" --sace-symbols "${SACE_SYMBOLS}" --out "${OUT}" || BURNIN_RC="$?"
else
  "${BIN}" --mode all --duration "${DURATION}" --threads "${THREADS}" \
    --sace-symbols "${SACE_SYMBOLS}" --out "${OUT}" || BURNIN_RC="$?"
fi

LEAN_RC=0 QUINT_RC=0
if [[ -n "${LEAN_PID}" ]]; then wait "${LEAN_PID}" || LEAN_RC="$?"; fi
if [[ -n "${QUINT_PID}" ]]; then wait "${QUINT_PID}" || QUINT_RC="$?"; fi
tar -czf "${TARBALL}" -C "$(dirname -- "${OUT}")" "$(basename -- "${OUT}")"
echo "[bigbox] DONE burnin_rc=${BURNIN_RC} lean_rc=${LEAN_RC} quint_rc=${QUINT_RC} archive=${TARBALL}"
[[ "${BURNIN_RC}" -eq 0 && "${LEAN_RC}" -eq 0 && "${QUINT_RC}" -eq 0 ]]
