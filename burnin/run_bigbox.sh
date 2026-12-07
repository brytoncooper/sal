#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
DURATION="${DURATION:-600}"
THREADS="${THREADS:-$(nproc 2>/dev/null || echo 16)}"
SACE_SYMBOLS="${SACE_SYMBOLS:-50000}"
QUINT_SAMPLES="${QUINT_SAMPLES:-50000}"
QUINT_VERSION="${QUINT_VERSION:-0.25.0}"
INSTALL_DEPS="${INSTALL_DEPS:-1}"
INSTALL_APALACHE="${INSTALL_APALACHE:-0}"
OUT="${OUT:-${REPO_ROOT}/burnin-results}"
TARBALL="${TARBALL:-${REPO_ROOT}/burnin-results.tar.gz}"

SUDO=""
if [[ "$(id -u)" -ne 0 ]] && command -v sudo >/dev/null 2>&1; then SUDO="sudo"; fi

setup_nvme() {
  local mp="/mnt/nvme" name dtype model dev kids holders mounts fstype
  if ! mountpoint -q "${mp}" 2>/dev/null && command -v lsblk >/dev/null 2>&1; then
    while read -r name dtype model; do
      [[ "${dtype}" == "disk" && "${model}" == *"Amazon EC2 NVMe Instance Storage"* ]] || continue
      dev="/dev/${name}"
      kids="$(lsblk -ln "${dev}" 2>/dev/null)" && [[ "$(printf '%s\n' "${kids}" | wc -l | tr -d '[:space:]')" -eq 1 ]] || continue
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
    done < <(lsblk -dn -o NAME,TYPE,MODEL 2>/dev/null || true)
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

install_toolchains() {
  [[ "${INSTALL_DEPS}" == "1" ]] || return 0
  if command -v apt-get >/dev/null 2>&1 && { ! command -v cc >/dev/null 2>&1 || ! command -v curl >/dev/null 2>&1; }; then
    ${SUDO} apt-get update -qq
    ${SUDO} DEBIAN_FRONTEND=noninteractive apt-get install -y -qq build-essential curl git pkg-config ca-certificates
  fi
  export PATH="${HOME}/.cargo/bin:${HOME}/.elan/bin:${PATH}"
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
  if [[ "${INSTALL_APALACHE}" == "1" ]] && ! command -v java >/dev/null 2>&1 && command -v apt-get >/dev/null 2>&1; then
    ${SUDO} apt-get install -y -qq openjdk-21-jre-headless
  fi
  if [[ "${INSTALL_SWIFT:-0}" == "1" ]] && ! command -v swift >/dev/null 2>&1; then
    curl -fsSL https://download.swift.org/swiftly/linux/swiftly-install.sh | bash -s -- -y --quiet-shell-followup || true
  fi
}

mkdir -p "${OUT}"
setup_nvme
install_toolchains
export PATH="${HOME}/.cargo/bin:${HOME}/.elan/bin:${PATH}"
cd "${REPO_ROOT}"
cargo build --release -p sal-burnin

LEAN_PID="" QUINT_PID=""
if command -v lake >/dev/null 2>&1; then
  OUT="${OUT}" bash "${REPO_ROOT}/burnin/lean_verify.sh" >"${OUT}/lean_runner.log" 2>&1 &
  LEAN_PID="$!"
fi
if command -v quint >/dev/null 2>&1; then
  OUT="${OUT}" SHARDS="${THREADS}" MAX_SAMPLES="${QUINT_SAMPLES}" \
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
