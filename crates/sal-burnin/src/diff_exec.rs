//! External execution helpers for WASM 1.0 (Node), compilers, and AOT native binaries (`cc` + `libsal_rt.a`).

use sal_codegen::aot::{build_runtime_staticlib, link_c_harness, link_c_harness_with_libs};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::io::{Read, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Output, Stdio};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

pub const SUBPROCESS_TIMEOUT: Duration = Duration::from_secs(15);

static SCRATCH_SEQ: AtomicU64 = AtomicU64::new(0);
static HAS_NODE: OnceLock<bool> = OnceLock::new();
static HAS_CC: OnceLock<bool> = OnceLock::new();
static HAS_RUSTC: OnceLock<bool> = OnceLock::new();
static HAS_SWIFTC: OnceLock<bool> = OnceLock::new();

#[derive(Debug, Clone)]
pub struct AotVerifyError {
    pub sig: &'static str,
    pub detail: String,
}

fn aot_err(sig: &'static str, detail: impl Into<String>) -> AotVerifyError {
    AotVerifyError { sig, detail: detail.into() }
}

pub(crate) struct TempDirGuard(pub(crate) PathBuf);

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub(crate) fn new_scratch_dir(tag: &str) -> Result<TempDirGuard, String> {
    let seq = SCRATCH_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("sal_burnin_{tag}_{}_{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).map_err(|e| format!("create temp dir `{}`: {e}", dir.display()))?;
    Ok(TempDirGuard(dir))
}

fn read_pipe<R: Read>(pipe: Option<R>) -> Vec<u8> {
    let mut buf = Vec::new();
    if let Some(mut r) = pipe {
        let _ = r.read_to_end(&mut buf);
    }
    buf
}

pub fn wait_with_timeout(mut child: Child, timeout: Duration, label: &str) -> Result<Output, String> {
    let (stdout_pipe, stderr_pipe) = (child.stdout.take(), child.stderr.take());
    let out_reader = thread::spawn(move || read_pipe(stdout_pipe));
    let err_reader = thread::spawn(move || read_pipe(stderr_pipe));
    let start = Instant::now();
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) if start.elapsed() < timeout => thread::sleep(Duration::from_millis(5)),
            Ok(None) => {
                let _ = (child.kill(), child.wait());
                return Err(format!("{label} timed out after {}ms", timeout.as_millis()));
            }
            Err(e) => {
                let _ = (child.kill(), child.wait());
                return Err(format!("wait {label}: {e}"));
            }
        }
    };
    Ok(Output {
        status,
        stdout: out_reader.join().unwrap_or_default(),
        stderr: err_reader.join().unwrap_or_default(),
    })
}

pub(crate) fn run_cmd_with_timeout(
    cmd: &mut Command,
    stdin_bytes: Option<&[u8]>,
    timeout: Duration,
    label: &str,
) -> Result<Output, String> {
    cmd.stdout(Stdio::piped()).stderr(Stdio::piped());
    cmd.stdin(if stdin_bytes.is_some() { Stdio::piped() } else { Stdio::null() });
    let mut child = cmd.spawn().map_err(|e| format!("spawn {label}: {e}"))?;
    if let Some(bytes) = stdin_bytes
        && let Some(mut stdin) = child.stdin.take()
    {
        stdin.write_all(bytes).map_err(|e| format!("write {label} stdin: {e}"))?;
    }
    wait_with_timeout(child, timeout, label)
}

fn probe_tool(cmd: &str, arg: &str) -> bool {
    let mut c = Command::new(cmd);
    c.arg(arg);
    run_cmd_with_timeout(&mut c, None, Duration::from_secs(5), cmd).is_ok_and(|o| o.status.success())
}

#[must_use]
pub fn node_available() -> bool { *HAS_NODE.get_or_init(|| probe_tool("node", "--version")) }

#[must_use]
pub fn cc_available() -> bool { *HAS_CC.get_or_init(|| probe_tool("cc", "--version")) }

#[must_use]
pub fn rustc_available() -> bool { *HAS_RUSTC.get_or_init(|| probe_tool("rustc", "--version")) }

#[must_use]
pub fn swiftc_available() -> bool { *HAS_SWIFTC.get_or_init(|| probe_tool("swiftc", "--version")) }

/// Lazily built, auto-cleaned per-worker `libsal_rt.a` cache for fast AOT `Decimal128` linking.
pub struct AotRtCache {
    _dir: Option<TempDirGuard>,
    archive: Option<PathBuf>,
    flags: Vec<String>,
}

impl AotRtCache {
    #[must_use]
    pub const fn new() -> Self { Self { _dir: None, archive: None, flags: Vec::new() } }
}

impl Default for AotRtCache {
    fn default() -> Self { Self::new() }
}

fn ensure_rt_archive(rt_cache: &mut AotRtCache) -> Result<(&Path, &[String]), AotVerifyError> {
    if rt_cache.archive.is_none() {
        let dir = new_scratch_dir("aot_rt").map_err(|e| aot_err("aot_rt_scratch_fail", e))?;
        let archive = dir.0.join("libsal_rt.a");
        let flags = build_runtime_staticlib(&archive)
            .map_err(|e| aot_err("aot_rt_build_fail", format!("build AOT runtime staticlib: {e}")))?;
        rt_cache._dir = Some(dir);
        rt_cache.archive = Some(archive);
        rt_cache.flags = flags;
    }
    let Some(rt_lib) = rt_cache.archive.as_deref() else {
        return Err(aot_err("aot_rt_build_fail", "AOT runtime archive unavailable"));
    };
    Ok((rt_lib, &rt_cache.flags))
}

fn spawn_node_script(script: &str, stdin_payload: &str) -> Result<String, String> {
    let mut cmd = Command::new("node");
    cmd.arg("-e").arg(script);
    let out = run_cmd_with_timeout(&mut cmd, Some(stdin_payload.as_bytes()), SUBPROCESS_TIMEOUT, "node")?;
    if !out.status.success() {
        return Err(format!("node exited {}: {}", out.status, String::from_utf8_lossy(&out.stderr).trim()));
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

fn encode_wasm_batch(modules: &[(&str, &str, &[u8])]) -> Result<String, String> {
    let mut buf = String::new();
    for (name, fn_name, bytes) in modules {
        if !bytes.starts_with(b"\0asm\x01\0\0\0") {
            return Err(format!("{name}: invalid WASM 1.0 magic header"));
        }
        let _ = write!(buf, "{name}:{fn_name}:");
        for byte in *bytes {
            let _ = write!(buf, "{byte:02x}");
        }
        buf.push('\n');
    }
    Ok(buf)
}

/// Execute a batch of WASM 1.0 modules exporting `() -> i64` via Node (`None` = trap).
pub fn run_wasm_i64_batch(modules: &[(&str, &str, &[u8])]) -> Result<BTreeMap<String, Option<i64>>, String> {
    let payload = encode_wasm_batch(modules)?;
    let script = "\
const fs = require('fs');\n\
const lines = fs.readFileSync(0, 'utf8').trim().split('\\n').filter(Boolean);\n\
(async () => {\n\
  const out = [];\n\
  for (const line of lines) {\n\
    const [name, fnName, hex] = line.split(':');\n\
    const { instance } = await WebAssembly.instantiate(Uint8Array.from(Buffer.from(hex, 'hex')), {});\n\
    try { out.push(name + '=ok:' + instance.exports[fnName]().toString()); }\n\
    catch (e) { if (e instanceof WebAssembly.RuntimeError) out.push(name + '=trap'); else throw e; }\n\
  }\n\
  process.stdout.write(out.join('\\n') + '\\n');\n\
})().catch((err) => { console.error(err); process.exit(1); });\n";
    let stdout = spawn_node_script(script, &payload)?;
    let mut results = BTreeMap::new();
    for line in stdout.lines() {
        let Some((name, val)) = line.split_once('=') else { continue };
        let parsed = if let Some(num) = val.strip_prefix("ok:") {
            Some(num.parse::<i64>().map_err(|e| format!("{name}: parse i64 `{num}`: {e}"))?)
        } else if val == "trap" {
            None
        } else {
            return Err(format!("{name}: unexpected WASM result `{val}`"));
        };
        results.insert(name.to_string(), parsed);
    }
    Ok(results)
}

/// Execute a batch of WASM 1.0 modules exporting `() -> f64`, returning exact IEEE-754 bit patterns.
pub fn run_wasm_f64_batch(modules: &[(&str, &str, &[u8])]) -> Result<BTreeMap<String, Option<u64>>, String> {
    let payload = encode_wasm_batch(modules)?;
    let script = "\
const fs = require('fs');\n\
const lines = fs.readFileSync(0, 'utf8').trim().split('\\n').filter(Boolean);\n\
const f64 = new Float64Array(1); const u64 = new BigUint64Array(f64.buffer);\n\
(async () => {\n\
  const out = [];\n\
  for (const line of lines) {\n\
    const [name, fnName, hex] = line.split(':');\n\
    const { instance } = await WebAssembly.instantiate(Uint8Array.from(Buffer.from(hex, 'hex')), {});\n\
    try { f64[0] = Number(instance.exports[fnName]()); out.push(name + '=ok:' + u64[0].toString()); }\n\
    catch (e) { if (e instanceof WebAssembly.RuntimeError) out.push(name + '=trap'); else throw e; }\n\
  }\n\
  process.stdout.write(out.join('\\n') + '\\n');\n\
})().catch((err) => { console.error(err); process.exit(1); });\n";
    let stdout = spawn_node_script(script, &payload)?;
    let mut results = BTreeMap::new();
    for line in stdout.lines() {
        let Some((name, val)) = line.split_once('=') else { continue };
        let parsed = if let Some(bits) = val.strip_prefix("ok:") {
            Some(bits.parse::<u64>().map_err(|e| format!("{name}: parse f64 bits `{bits}`: {e}"))?)
        } else if val == "trap" {
            None
        } else {
            return Err(format!("{name}: unexpected WASM float result `{val}`"));
        };
        results.insert(name.to_string(), parsed);
    }
    Ok(results)
}

fn check_aot_prerequisites(obj_bytes: &[u8]) -> Result<(), AotVerifyError> {
    if obj_bytes.len() < 16 {
        return Err(aot_err("aot_bad_obj_header", format!("AOT object too small: {} bytes", obj_bytes.len())));
    }
    if cfg!(target_os = "linux") && &obj_bytes[..4] != b"\x7fELF" {
        return Err(aot_err("aot_bad_obj_header", "AOT object missing ELF magic"));
    }
    if cfg!(target_os = "macos") && obj_bytes[..4] != [0xcf, 0xfa, 0xed, 0xfe] {
        return Err(aot_err("aot_bad_obj_header", "AOT object missing 64-bit Mach-O magic"));
    }
    if !cc_available() {
        return Err(aot_err("aot_missing_cc", "C compiler `cc` not found on PATH; cannot link or execute AOT native binary"));
    }
    Ok(())
}

fn exec_aot_stdout(exe_path: &Path, label: &str) -> Result<String, AotVerifyError> {
    let mut cmd = Command::new(exe_path);
    let out = run_cmd_with_timeout(&mut cmd, None, SUBPROCESS_TIMEOUT, label).map_err(|e| {
        let sig = if e.contains("timed out") { "aot_exec_timeout" } else { "aot_exec_fail" };
        aot_err(sig, e)
    })?;
    if !out.status.success() {
        return Err(aot_err(
            "aot_exec_nonzero",
            format!("{label} exited {}: {}", out.status, String::from_utf8_lossy(&out.stderr).trim()),
        ));
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

/// Link and execute an AOT object exporting `entry() -> i64`; fails honestly if `cc` is absent.
pub fn verify_aot_i64_binary(obj_bytes: &[u8], expected: i64, tag: &str) -> Result<(), AotVerifyError> {
    check_aot_prerequisites(obj_bytes)?;
    let tmp = new_scratch_dir(tag).map_err(|e| aot_err("aot_scratch_fail", e))?;
    let (obj_path, exe_path) = (tmp.0.join("mod.o"), tmp.0.join("runner"));
    fs::write(&obj_path, obj_bytes).map_err(|e| aot_err("aot_write_fail", format!("write aot object: {e}")))?;
    let c_main = "#include <stdint.h>\n#include <stdio.h>\nextern int64_t entry(void);\nint main(void) { printf(\"%lld\", (long long)entry()); return 0; }\n";
    link_c_harness(&obj_path, c_main, &exe_path).map_err(|e| aot_err("aot_link_fail", format!("link AOT harness: {e}")))?;
    let got_str = exec_aot_stdout(&exe_path, "aot_binary")?;
    let got = got_str.trim().parse::<i64>().map_err(|e| aot_err("aot_stdout_parse", format!("parse AOT stdout `{got_str}`: {e}")))?;
    if got != expected {
        return Err(aot_err("aot_output_mismatch", format!("AOT output mismatch: got {got}, expected {expected}")));
    }
    Ok(())
}

/// Link and execute an AOT object exporting `entry() -> i64` against `libsal_rt.a`, verifying zero leaks.
pub fn verify_aot_i64_with_rt_binary(
    obj_bytes: &[u8],
    expected: i64,
    rt_cache: &mut AotRtCache,
    tag: &str,
) -> Result<(), AotVerifyError> {
    check_aot_prerequisites(obj_bytes)?;
    let (rt_lib, flags) = ensure_rt_archive(rt_cache)?;
    let tmp = new_scratch_dir(tag).map_err(|e| aot_err("aot_scratch_fail", e))?;
    let (obj_path, exe_path) = (tmp.0.join("mod.o"), tmp.0.join("runner"));
    fs::write(&obj_path, obj_bytes).map_err(|e| aot_err("aot_write_fail", format!("write rt aot object: {e}")))?;
    let c_main = "#include <stdint.h>\n#include <stdio.h>\nextern int64_t entry(void); extern int64_t sal_rt_live_allocations(void);\nint main(void) { printf(\"%lld %lld\", (long long)entry(), (long long)sal_rt_live_allocations()); return 0; }\n";
    link_c_harness_with_libs(&obj_path, &[rt_lib], flags, c_main, &exe_path)
        .map_err(|e| aot_err("aot_link_fail", format!("link AOT rt harness: {e}")))?;
    let text = exec_aot_stdout(&exe_path, "aot_rt_binary")?;
    let nums: Vec<i64> = text.split_whitespace()
        .map(|tok| tok.parse::<i64>().map_err(|e| aot_err("aot_stdout_parse", format!("parse `{tok}`: {e}"))))
        .collect::<Result<Vec<_>, _>>()?;
    if nums.len() != 2 {
        return Err(aot_err("aot_stdout_parse", format!("AOT rt stdout malformed: `{text}`")));
    }
    if nums[0] != expected {
        return Err(aot_err("aot_output_mismatch", format!("AOT rt output mismatch: got {}, expected {expected}", nums[0])));
    }
    if nums[1] != 0 {
        return Err(aot_err("aot_runtime_leak", format!("AOT rt leaked {} allocations", nums[1])));
    }
    Ok(())
}

/// Link and execute a `DecimalCase` AOT object with `libsal_rt.a`, verifying parity and zero leaks.
pub fn verify_aot_decimal_binary(
    obj_bytes: &[u8],
    expected_m: i64,
    expected_s: i64,
    expected_lt: i64,
    rt_cache: &mut AotRtCache,
    tag: &str,
) -> Result<(), AotVerifyError> {
    check_aot_prerequisites(obj_bytes)?;
    let (rt_lib, flags) = ensure_rt_archive(rt_cache)?;
    let tmp = new_scratch_dir(tag).map_err(|e| aot_err("aot_scratch_fail", e))?;
    let (obj_path, exe_path) = (tmp.0.join("mod.o"), tmp.0.join("runner"));
    fs::write(&obj_path, obj_bytes).map_err(|e| aot_err("aot_write_fail", format!("write decimal aot object: {e}")))?;
    let c_main = "#include <stdint.h>\n#include <stdio.h>\nextern int64_t evalMantissa(void); extern int64_t evalScale(void); extern int64_t evalEq(void); extern int64_t evalLt(void); extern int64_t sal_rt_live_allocations(void);\nint main(void) { printf(\"%lld %lld %lld %lld %lld\", (long long)evalMantissa(), (long long)evalScale(), (long long)evalEq(), (long long)evalLt(), (long long)sal_rt_live_allocations()); return 0; }\n";
    link_c_harness_with_libs(&obj_path, &[rt_lib], flags, c_main, &exe_path)
        .map_err(|e| aot_err("aot_decimal_link_fail", format!("link AOT decimal harness: {e}")))?;
    let text = exec_aot_stdout(&exe_path, "aot_decimal_binary")?;
    let nums: Vec<i64> = text.split_whitespace()
        .map(|tok| tok.parse::<i64>().map_err(|e| aot_err("aot_decimal_stdout_parse", format!("parse `{tok}`: {e}"))))
        .collect::<Result<Vec<_>, _>>()?;
    if nums.len() != 5 {
        return Err(aot_err("aot_decimal_stdout_parse", format!("AOT decimal stdout malformed: `{text}`")));
    }
    if nums[0] != expected_m || nums[1] != expected_s || nums[2] != 1 || nums[3] != expected_lt {
        return Err(aot_err("aot_decimal_mismatch", format!(
            "AOT decimal mismatch: expected ({expected_m}, {expected_s}, 1, {expected_lt}), got ({}, {}, {}, {})",
            nums[0], nums[1], nums[2], nums[3]
        )));
    }
    if nums[4] != 0 {
        return Err(aot_err("aot_decimal_leak", format!("AOT decimal leaked {} allocations", nums[4])));
    }
    Ok(())
}
