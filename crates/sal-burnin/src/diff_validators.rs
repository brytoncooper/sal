//! Target toolchain validator runners (`C11`, `Rust`, `Swift`, `Kotlin`, `ST`, `WGSL`).

use crate::diff_exec::{StToolKind, cc_available, new_scratch_dir, run_cmd_with_timeout};
use crate::telemetry::{TargetCounter, Telemetry, TelemetrySink, record_target_exec};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Duration;

pub(crate) struct NativeSpec<'a> {
    pub(crate) file_name: &'a str,
    pub(crate) compiler: &'a Path,
    pub(crate) flags: &'a [&'a str],
    pub(crate) lang: &'a str,
    pub(crate) sig_prefix: &'a str,
    pub(crate) timeout: Duration,
}

fn stderr_or_stdout(out: &Output) -> String {
    let err = String::from_utf8_lossy(&out.stderr);
    let trimmed = err.trim();
    if !trimmed.is_empty() { return trimmed.to_string(); }
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

pub(crate) fn compile_and_run_native(
    full_src: &str, expected: i64, tag: &str, spec: &NativeSpec<'_>,
) -> Result<(), (String, String)> {
    let (sig_prefix, lang) = (spec.sig_prefix, spec.lang);
    let tmp = new_scratch_dir(tag).map_err(|e| (format!("{sig_prefix}_io"), e))?;
    let (src_path, exe_path) = (tmp.0.join(spec.file_name), tmp.0.join("emitted_bin"));
    fs::write(&src_path, full_src.as_bytes()).map_err(|e| (format!("{sig_prefix}_io"), format!("write {lang} file: {e}")))?;
    let mut cmd = Command::new(spec.compiler);
    cmd.args(spec.flags).arg(&src_path).arg("-o").arg(&exe_path);
    let label = spec.compiler.to_string_lossy();
    let compile = run_cmd_with_timeout(&mut cmd, None, spec.timeout, &label).map_err(|e| {
        let k = if e.contains("timed out") { "compile_timeout" } else { "compile_spawn" };
        (format!("{sig_prefix}_{k}"), e)
    })?;
    if !compile.status.success() {
        return Err((format!("{sig_prefix}_compile"), format!("{label} failed on emitted {lang}: {}", stderr_or_stdout(&compile))));
    }
    let mut run_cmd = Command::new(&exe_path);
    let run = run_cmd_with_timeout(&mut run_cmd, None, spec.timeout, lang).map_err(|e| {
        let k = if e.contains("timed out") { "run_timeout" } else { "run_spawn" };
        (format!("{sig_prefix}_{k}"), e)
    })?;
    if !run.status.success() {
        return Err((format!("{sig_prefix}_run"), format!("emitted {lang} exited {}: {}", run.status, stderr_or_stdout(&run))));
    }
    let text = String::from_utf8_lossy(&run.stdout);
    let got = text.trim().parse::<i64>().map_err(|e| (format!("{sig_prefix}_parse_out"), format!("parse {lang} stdout `{text}`: {e}")))?;
    if got != expected {
        return Err((format!("{sig_prefix}_value_mismatch"), format!("{lang} mismatch: got {got}, expected {expected}")));
    }
    Ok(())
}

pub(crate) fn compile_and_run_swift_exec(
    emitted_swift: &str, expected: i64, swiftc_bin: &Path, timeout: Duration, tag: &str, sink: TelemetrySink<'_>,
) -> Result<(), (String, String)> {
    let full_sw = format!("{emitted_swift}\nprint(entry())\n");
    let spec = NativeSpec {
        file_name: "emitted.swift", compiler: swiftc_bin, flags: &[], lang: "Swift", sig_prefix: "emit_swift", timeout,
    };
    compile_and_run_native(&full_sw, expected, tag, &spec)?;
    record_target_exec(TargetCounter::Swift, 1, sink);
    Ok(())
}

/// Compile and execute emitted Swift with an explicit `swiftc` binary and optional isolated telemetry.
pub fn compile_and_run_swift_with_tool(
    emitted_swift: &str, expected: i64, swiftc_bin: &Path, timeout: Duration, tag: &str, telemetry: Option<&Telemetry>,
) -> Result<(), (String, String)> {
    let sink = telemetry.map_or(TelemetrySink::None, TelemetrySink::Direct);
    compile_and_run_swift_exec(emitted_swift, expected, swiftc_bin, timeout, tag, sink)
}

pub(crate) fn validate_wgsl_exec(
    wgsl_code: &str, naga_bin: &Path, timeout: Duration, tag: &str, sink: TelemetrySink<'_>,
) -> Result<(), (String, String)> {
    let tmp = new_scratch_dir(tag).map_err(|e| ("emit_wgsl_io".to_string(), e))?;
    let wgsl_path = tmp.0.join("shader.wgsl");
    fs::write(&wgsl_path, wgsl_code.as_bytes()).map_err(|e| ("emit_wgsl_io".to_string(), format!("write WGSL file: {e}")))?;
    let mut cmd = Command::new(naga_bin);
    cmd.arg(&wgsl_path);
    let out = run_cmd_with_timeout(&mut cmd, None, timeout, "naga").map_err(|e| {
        let sig = if e.contains("timed out") { "emit_wgsl_naga_timeout" } else { "emit_wgsl_naga_spawn" };
        (sig.to_string(), e)
    })?;
    if !out.status.success() {
        return Err(("emit_wgsl_naga_invalid".to_string(), format!("naga rejected emitted WGSL: {}", stderr_or_stdout(&out))));
    }
    record_target_exec(TargetCounter::WgslNaga, 1, sink);
    Ok(())
}

/// Validate emitted WGSL with an explicit `naga` binary and optional isolated telemetry.
pub fn validate_wgsl_with_tool(
    wgsl_code: &str, naga_bin: &Path, timeout: Duration, tag: &str, telemetry: Option<&Telemetry>,
) -> Result<(), (String, String)> {
    let sink = telemetry.map_or(TelemetrySink::None, TelemetrySink::Direct);
    validate_wgsl_exec(wgsl_code, naga_bin, timeout, tag, sink)
}

fn parse_wgsl_runner_output(stdout: &str) -> Option<(i32, i32)> {
    let (mut result, mut fault) = (None, None);
    for tok in stdout.split_whitespace() {
        if let Some(v) = tok.strip_prefix("RESULT=") {
            result = v.parse::<i32>().ok();
        } else if let Some(v) = tok.strip_prefix("FAULT=") {
            fault = v.parse::<i32>().ok();
        }
    }
    Some((result?, fault?))
}

pub(crate) fn execute_wgsl_exec(
    wgsl_code: &str,
    entry: Option<&str>,
    expected: Option<i32>,
    runner_bin: &Path,
    timeout: Duration,
    tag: &str,
    sink: TelemetrySink<'_>,
) -> Result<(), (String, String)> {
    let tmp = new_scratch_dir(tag).map_err(|e| ("emit_wgsl_io".to_string(), e))?;
    let wgsl_path = tmp.0.join("shader.wgsl");
    fs::write(&wgsl_path, wgsl_code.as_bytes())
        .map_err(|e| ("emit_wgsl_io".to_string(), format!("write WGSL file: {e}")))?;
    let mut cmd = Command::new(runner_bin);
    cmd.arg(&wgsl_path);
    if let Some(ep) = entry { cmd.arg("--entry").arg(ep); }
    if let Some(exp) = expected { cmd.arg("--expect-i32").arg(exp.to_string()); }
    let out = run_cmd_with_timeout(&mut cmd, None, timeout, "sal-wgsl-runner").map_err(|e| {
        let sig = if e.contains("timed out") { "emit_wgsl_exec_timeout" } else { "emit_wgsl_exec_fail" };
        (sig.to_string(), e)
    })?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let parsed = parse_wgsl_runner_output(&stdout);
    if let Some((got, fault)) = parsed {
        if fault != 0 {
            return Err(("emit_wgsl_exec_fail".to_string(), format!("WGSL faulted (FAULT={fault}, RESULT={got}): {}", stderr_or_stdout(&out))));
        }
        if expected.is_some_and(|exp| got != exp) {
            let exp = expected.unwrap_or(0);
            return Err(("emit_wgsl_exec_mismatch".to_string(), format!("WGSL mismatch: got {got}, expected {exp}")));
        }
    }
    if !out.status.success() {
        let msg = stderr_or_stdout(&out);
        let sig = if msg.to_ascii_lowercase().contains("mismatch") { "emit_wgsl_exec_mismatch" } else { "emit_wgsl_exec_fail" };
        return Err((sig.to_string(), format!("sal-wgsl-runner failed on emitted WGSL: {msg}")));
    }
    if parsed.is_none() {
        return Err(("emit_wgsl_exec_fail".to_string(), format!("malformed sal-wgsl-runner stdout `{}`", stdout.trim())));
    }
    record_target_exec(TargetCounter::WgslExec, 1, sink);
    Ok(())
}

/// Execute emitted WGSL on GPU/LavaPipe via an explicit `sal-wgsl-runner` binary and optional telemetry.
pub fn execute_wgsl_with_tool(
    wgsl_code: &str,
    entry: Option<&str>,
    expected: Option<i32>,
    runner_bin: &Path,
    timeout: Duration,
    tag: &str,
    telemetry: Option<&Telemetry>,
) -> Result<(), (String, String)> {
    let sink = telemetry.map_or(TelemetrySink::None, TelemetrySink::Direct);
    execute_wgsl_exec(wgsl_code, entry, expected, runner_bin, timeout, tag, sink)
}

pub(crate) fn compile_and_run_kotlin_exec(
    kt_code: &str,
    expected: i64,
    kotlinc_bin: &Path,
    java_bin: &Path,
    timeout: Duration,
    tag: &str,
    sink: TelemetrySink<'_>,
) -> Result<(), (String, String)> {
    let tmp = new_scratch_dir(tag).map_err(|e| ("emit_kotlin_io".to_string(), e))?;
    let src_path = tmp.0.join("emitted.kt");
    let jar_path = tmp.0.join("emitted.jar");
    let full_kt = format!("{kt_code}\nfun main() {{\n    println(entry())\n}}\n");
    fs::write(&src_path, full_kt.as_bytes())
        .map_err(|e| ("emit_kotlin_io".to_string(), format!("write Kotlin file: {e}")))?;

    let mut compile_cmd = Command::new(kotlinc_bin);
    compile_cmd.arg(&src_path).arg("-include-runtime").arg("-d").arg(&jar_path);
    let compile = run_cmd_with_timeout(&mut compile_cmd, None, timeout, "kotlinc").map_err(|e| {
        let k = if e.contains("timed out") { "compile_timeout" } else { "compile_spawn" };
        (format!("emit_kotlin_{k}"), e)
    })?;
    if !compile.status.success() {
        return Err(("emit_kotlin_compile".to_string(), format!("kotlinc failed on emitted Kotlin: {}", stderr_or_stdout(&compile))));
    }
    let mut run_cmd = Command::new(java_bin);
    run_cmd.arg("-jar").arg(&jar_path);
    let run = run_cmd_with_timeout(&mut run_cmd, None, timeout, "java").map_err(|e| {
        let k = if e.contains("timed out") { "run_timeout" } else { "run_spawn" };
        (format!("emit_kotlin_{k}"), e)
    })?;
    if !run.status.success() {
        return Err(("emit_kotlin_run".to_string(), format!("emitted Kotlin exited {}: {}", run.status, stderr_or_stdout(&run))));
    }
    let text = String::from_utf8_lossy(&run.stdout);
    let got = text
        .trim()
        .parse::<i64>()
        .map_err(|e| ("emit_kotlin_parse_out".to_string(), format!("parse Kotlin stdout `{text}`: {e}")))?;
    if got != expected {
        return Err(("emit_kotlin_value_mismatch".to_string(), format!("Kotlin mismatch: got {got}, expected {expected}")));
    }
    record_target_exec(TargetCounter::Kotlin, 1, sink);
    Ok(())
}

/// Compile and execute emitted Kotlin with explicit `kotlinc`/`java` binaries and optional isolated telemetry.
pub fn compile_and_run_kotlin_with_tools(
    kt_code: &str,
    expected: i64,
    kotlinc_bin: &Path,
    java_bin: &Path,
    timeout: Duration,
    tag: &str,
    telemetry: Option<&Telemetry>,
) -> Result<(), (String, String)> {
    let sink = telemetry.map_or(TelemetrySink::None, TelemetrySink::Direct);
    compile_and_run_kotlin_exec(kt_code, expected, kotlinc_bin, java_bin, timeout, tag, sink)
}

fn find_matiec_lib_dir(bin: &Path) -> Option<PathBuf> {
    if let Ok(raw) = std::env::var("MATIEC_INCLUDE_PATH") {
        let p = PathBuf::from(raw.trim());
        if !raw.trim().is_empty() && p.is_dir() {
            if p.join("ieclib.txt").is_file() { return Some(p); }
            if p.parent().is_some_and(|par| par.join("ieclib.txt").is_file()) {
                return p.parent().map(Path::to_path_buf);
            }
            return Some(p);
        }
    }
    let mut cands = Vec::new();
    if let Some(dir) = bin.parent() {
        cands.push(dir.join("lib"));
        if let Some(root) = dir.parent() {
            cands.push(root.join("lib/matiec"));
            cands.push(root.join("share/matiec/lib"));
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        cands.push(PathBuf::from(home).join(".local/share/matiec/lib"));
    }
    cands.push(PathBuf::from("/usr/share/matiec/lib"));
    cands.push(PathBuf::from("/usr/local/share/matiec/lib"));
    cands.into_iter().find(|d| d.join("ieclib.txt").is_file())
}

fn find_matiec_c_inc_dir(lib_dir: Option<&Path>) -> Option<PathBuf> {
    let mut cands = Vec::new();
    if let Some(d) = lib_dir {
        cands.push(d.join("C"));
        cands.push(d.to_path_buf());
    }
    if let Ok(raw) = std::env::var("MATIEC_INCLUDE_PATH") {
        let trimmed = raw.trim();
        if !trimmed.is_empty() {
            let p = PathBuf::from(trimmed);
            cands.push(p.join("C"));
            cands.push(p);
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        let base = PathBuf::from(home).join(".local/share/matiec/lib");
        cands.push(base.join("C"));
        cands.push(base);
    }
    cands.push(PathBuf::from("/usr/share/matiec/lib/C"));
    cands.push(PathBuf::from("/usr/local/share/matiec/lib/C"));
    cands.into_iter().find(|d| d.join("iec_std_lib.h").is_file())
}

fn compile_and_run_st_c(
    out_dir: &Path,
    c_inc_dir: &Path,
    expected: i64,
    timeout: Duration,
    sink: TelemetrySink<'_>,
) -> Result<(), (String, String)> {
    let (pous_c, pous_h) = (out_dir.join("POUS.c"), out_dir.join("POUS.h"));
    if !pous_c.is_file() || !pous_h.is_file() {
        return Ok(());
    }
    let pous_c_src = fs::read_to_string(&pous_c).unwrap_or_default();
    if !pous_c_src.contains("ENTRY(") {
        return Ok(());
    }
    let pous_h_src = fs::read_to_string(&pous_h).unwrap_or_default();
    let std_hdr = fs::read_to_string(c_inc_dir.join("iec_std_lib.h")).unwrap_or_default();
    let cur_time = if std_hdr.contains("__CURRENT_TIME") { "TIME __CURRENT_TIME = {0, 0};\n" } else { "" };
    let dbg_var = if pous_c_src.contains("__DEBUG") || pous_h_src.contains("__DEBUG") { "BOOL __DEBUG = 0;\n" } else { "" };
    let main_c = out_dir.join("main.c");
    let exe_path = out_dir.join("st_runner");
    let accessor_include = if c_inc_dir.join("accessor.h").is_file() {
        "#include \"accessor.h\"\n"
    } else {
        ""
    };
    let harness = format!(
        "#include <stddef.h>\n#include <stdint.h>\n#include <stdio.h>\n#include \"iec_std_lib.h\"\n{accessor_include}#include \"POUS.h\"\n#include \"POUS.c\"\n{cur_time}{dbg_var}int main(void) {{\n    printf(\"%lld\\n\", (long long)ENTRY(1, NULL));\n    return 0;\n}}\n"
    );
    fs::write(&main_c, harness.as_bytes())
        .map_err(|e| ("emit_st_io".to_string(), format!("write ST C harness: {e}")))?;
    let mut cc = Command::new("cc");
    cc.arg("-I").arg(c_inc_dir).arg("-I").arg(out_dir).arg(&main_c).arg("-o").arg(&exe_path).arg("-lm");
    let compile = run_cmd_with_timeout(&mut cc, None, timeout, "cc_st").map_err(|e| {
        let sig = if e.contains("timed out") { "emit_st_c_compile_timeout" } else { "emit_st_c_compile" };
        (sig.to_string(), e)
    })?;
    if !compile.status.success() {
        return Err(("emit_st_c_compile".to_string(), format!("cc failed on matiec C output: {}", stderr_or_stdout(&compile))));
    }
    let mut run_cmd = Command::new(&exe_path);
    let run = run_cmd_with_timeout(&mut run_cmd, None, timeout, "st_c_bin").map_err(|e| {
        let sig = if e.contains("timed out") { "emit_st_run_timeout" } else { "emit_st_run" };
        (sig.to_string(), e)
    })?;
    if !run.status.success() {
        return Err(("emit_st_run".to_string(), format!("ST C binary exited {}: {}", run.status, stderr_or_stdout(&run))));
    }
    let text = String::from_utf8_lossy(&run.stdout);
    let got = text
        .trim()
        .parse::<i64>()
        .map_err(|e| ("emit_st_parse_out".to_string(), format!("parse ST C stdout `{text}`: {e}")))?;
    if got != expected {
        return Err(("emit_st_value_mismatch".to_string(), format!("ST C mismatch: got {got}, expected {expected}")));
    }
    record_target_exec(TargetCounter::StExec, 1, sink);
    Ok(())
}

pub(crate) fn validate_st_maybe_run(
    st_code: &str,
    expected: Option<i64>,
    kind: StToolKind,
    bin: &Path,
    timeout: Duration,
    tag: &str,
    sink: TelemetrySink<'_>,
) -> Result<(), (String, String)> {
    let tmp = new_scratch_dir(tag).map_err(|e| ("emit_st_io".to_string(), e))?;
    let st_path = tmp.0.join("emitted.st");
    let out_dir = tmp.0.join("st_out");
    fs::create_dir_all(&out_dir)
        .map_err(|e| ("emit_st_io".to_string(), format!("create ST out dir: {e}")))?;
    fs::write(&st_path, st_code.as_bytes())
        .map_err(|e| ("emit_st_io".to_string(), format!("write ST file: {e}")))?;
    let lib_dir = if kind == StToolKind::Iec2c { find_matiec_lib_dir(bin) } else { None };
    let mut cmd = Command::new(bin);
    let label = match kind {
        StToolKind::Iec2c => {
            cmd.args(["-f", "-l", "-p"]);
            if let Some(ref d) = lib_dir { cmd.arg("-I").arg(d); }
            cmd.arg("-T").arg(&out_dir).arg(&st_path);
            "iec2c"
        }
        StToolKind::Plc => {
            cmd.arg("--ir").arg(&st_path).arg("-o").arg(out_dir.join("emitted.ll"));
            "plc"
        }
    };
    let out = run_cmd_with_timeout(&mut cmd, None, timeout, label).map_err(|e| {
        let sig = if e.contains("timed out") { "emit_st_compile_timeout" } else { "emit_st_compile_spawn" };
        (sig.to_string(), e)
    })?;
    if !out.status.success() {
        return Err(("emit_st_compile".to_string(), format!("{label} failed on emitted ST: {}", stderr_or_stdout(&out))));
    }
    record_target_exec(TargetCounter::St, 1, sink);
    if kind != StToolKind::Iec2c || !cc_available() {
        return Ok(());
    }
    let Some(exp) = expected else { return Ok(()); };
    let Some(c_inc_dir) = find_matiec_c_inc_dir(lib_dir.as_deref()) else { return Ok(()); };
    compile_and_run_st_c(&out_dir, &c_inc_dir, exp, timeout, sink)
}

pub(crate) fn validate_st_exec(
    st_code: &str, kind: StToolKind, bin: &Path, timeout: Duration, tag: &str, sink: TelemetrySink<'_>,
) -> Result<(), (String, String)> {
    validate_st_maybe_run(st_code, None, kind, bin, timeout, tag, sink)
}

/// Validate emitted IEC 61131-3 ST with an explicit `iec2c`/`plc` binary and optional isolated telemetry.
pub fn validate_st_with_tool(
    st_code: &str, kind: StToolKind, bin: &Path, timeout: Duration, tag: &str, telemetry: Option<&Telemetry>,
) -> Result<(), (String, String)> {
    let sink = telemetry.map_or(TelemetrySink::None, TelemetrySink::Direct);
    validate_st_exec(st_code, kind, bin, timeout, tag, sink)
}

/// Validate emitted IEC 61131-3 ST and compile+execute its `iec2c` C output against `expected`.
pub fn validate_and_run_st_with_tool(
    st_code: &str, expected: i64, kind: StToolKind, bin: &Path, timeout: Duration, tag: &str, telemetry: Option<&Telemetry>,
) -> Result<(), (String, String)> {
    let sink = telemetry.map_or(TelemetrySink::None, TelemetrySink::Direct);
    validate_st_maybe_run(st_code, Some(expected), kind, bin, timeout, tag, sink)
}
