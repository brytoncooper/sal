//! Target toolchain validator runners (`C11`, `Rust`, `Swift`, `Kotlin`, `ST`, `WGSL`).

use crate::diff_exec::{StToolKind, new_scratch_dir, run_cmd_with_timeout};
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
    if !trimmed.is_empty() {
        return trimmed.to_string();
    }
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

pub(crate) fn compile_and_run_native(
    full_src: &str,
    expected: i64,
    tag: &str,
    spec: &NativeSpec<'_>,
) -> Result<(), (String, String)> {
    let sig_prefix = spec.sig_prefix;
    let lang = spec.lang;
    let tmp = new_scratch_dir(tag).map_err(|e| (format!("{sig_prefix}_io"), e))?;
    let src_path = tmp.0.join(spec.file_name);
    let exe_path = tmp.0.join("emitted_bin");
    fs::write(&src_path, full_src.as_bytes())
        .map_err(|e| (format!("{sig_prefix}_io"), format!("write {lang} file: {e}")))?;
    let mut cmd = Command::new(spec.compiler);
    cmd.args(spec.flags).arg(&src_path).arg("-o").arg(&exe_path);
    let label = spec.compiler.to_string_lossy();
    let compile = run_cmd_with_timeout(&mut cmd, None, spec.timeout, &label).map_err(|e| {
        let k = if e.contains("timed out") { "compile_timeout" } else { "compile_spawn" };
        (format!("{sig_prefix}_{k}"), e)
    })?;
    if !compile.status.success() {
        return Err((
            format!("{sig_prefix}_compile"),
            format!("{label} failed on emitted {lang}: {}", stderr_or_stdout(&compile)),
        ));
    }
    let mut run_cmd = Command::new(&exe_path);
    let run = run_cmd_with_timeout(&mut run_cmd, None, spec.timeout, lang).map_err(|e| {
        let k = if e.contains("timed out") { "run_timeout" } else { "run_spawn" };
        (format!("{sig_prefix}_{k}"), e)
    })?;
    if !run.status.success() {
        return Err((
            format!("{sig_prefix}_run"),
            format!("emitted {lang} exited {}: {}", run.status, stderr_or_stdout(&run)),
        ));
    }
    let text = String::from_utf8_lossy(&run.stdout);
    let got = text
        .trim()
        .parse::<i64>()
        .map_err(|e| (format!("{sig_prefix}_parse_out"), format!("parse {lang} stdout `{text}`: {e}")))?;
    if got != expected {
        return Err((
            format!("{sig_prefix}_value_mismatch"),
            format!("{lang} mismatch: got {got}, expected {expected}"),
        ));
    }
    Ok(())
}

pub(crate) fn compile_and_run_swift_exec(
    emitted_swift: &str,
    expected: i64,
    swiftc_bin: &Path,
    timeout: Duration,
    tag: &str,
    sink: TelemetrySink<'_>,
) -> Result<(), (String, String)> {
    let full_sw = format!("{emitted_swift}\nprint(entry())\n");
    let spec = NativeSpec {
        file_name: "emitted.swift",
        compiler: swiftc_bin,
        flags: &[],
        lang: "Swift",
        sig_prefix: "emit_swift",
        timeout,
    };
    compile_and_run_native(&full_sw, expected, tag, &spec)?;
    record_target_exec(TargetCounter::Swift, 1, sink);
    Ok(())
}

/// Compile and execute emitted Swift with an explicit `swiftc` binary and optional isolated telemetry.
pub fn compile_and_run_swift_with_tool(
    emitted_swift: &str,
    expected: i64,
    swiftc_bin: &Path,
    timeout: Duration,
    tag: &str,
    telemetry: Option<&Telemetry>,
) -> Result<(), (String, String)> {
    let sink = telemetry.map_or(TelemetrySink::None, TelemetrySink::Direct);
    compile_and_run_swift_exec(emitted_swift, expected, swiftc_bin, timeout, tag, sink)
}

pub(crate) fn validate_wgsl_exec(
    wgsl_code: &str,
    naga_bin: &Path,
    timeout: Duration,
    tag: &str,
    sink: TelemetrySink<'_>,
) -> Result<(), (String, String)> {
    let tmp = new_scratch_dir(tag).map_err(|e| ("emit_wgsl_io".to_string(), e))?;
    let wgsl_path = tmp.0.join("shader.wgsl");
    fs::write(&wgsl_path, wgsl_code.as_bytes())
        .map_err(|e| ("emit_wgsl_io".to_string(), format!("write WGSL file: {e}")))?;
    let mut cmd = Command::new(naga_bin);
    cmd.arg(&wgsl_path);
    let out = run_cmd_with_timeout(&mut cmd, None, timeout, "naga").map_err(|e| {
        let sig = if e.contains("timed out") { "emit_wgsl_naga_timeout" } else { "emit_wgsl_naga_spawn" };
        (sig.to_string(), e)
    })?;
    if !out.status.success() {
        return Err((
            "emit_wgsl_naga_invalid".to_string(),
            format!("naga rejected emitted WGSL: {}", stderr_or_stdout(&out)),
        ));
    }
    record_target_exec(TargetCounter::WgslNaga, 1, sink);
    Ok(())
}

/// Validate emitted WGSL with an explicit `naga` binary and optional isolated telemetry.
pub fn validate_wgsl_with_tool(
    wgsl_code: &str,
    naga_bin: &Path,
    timeout: Duration,
    tag: &str,
    telemetry: Option<&Telemetry>,
) -> Result<(), (String, String)> {
    let sink = telemetry.map_or(TelemetrySink::None, TelemetrySink::Direct);
    validate_wgsl_exec(wgsl_code, naga_bin, timeout, tag, sink)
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
        return Err((
            "emit_kotlin_compile".to_string(),
            format!("kotlinc failed on emitted Kotlin: {}", stderr_or_stdout(&compile)),
        ));
    }

    let mut run_cmd = Command::new(java_bin);
    run_cmd.arg("-jar").arg(&jar_path);
    let run = run_cmd_with_timeout(&mut run_cmd, None, timeout, "java").map_err(|e| {
        let k = if e.contains("timed out") { "run_timeout" } else { "run_spawn" };
        (format!("emit_kotlin_{k}"), e)
    })?;
    if !run.status.success() {
        return Err((
            "emit_kotlin_run".to_string(),
            format!("emitted Kotlin exited {}: {}", run.status, stderr_or_stdout(&run)),
        ));
    }
    let text = String::from_utf8_lossy(&run.stdout);
    let got = text
        .trim()
        .parse::<i64>()
        .map_err(|e| ("emit_kotlin_parse_out".to_string(), format!("parse Kotlin stdout `{text}`: {e}")))?;
    if got != expected {
        return Err((
            "emit_kotlin_value_mismatch".to_string(),
            format!("Kotlin mismatch: got {got}, expected {expected}"),
        ));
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
    cands.push(PathBuf::from("/usr/share/matiec/lib"));
    cands.push(PathBuf::from("/usr/local/share/matiec/lib"));
    cands.into_iter().find(|d| d.join("ieclib.txt").is_file())
}

pub(crate) fn validate_st_exec(
    st_code: &str,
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

    let mut cmd = Command::new(bin);
    let label = match kind {
        StToolKind::Iec2c => {
            cmd.args(["-f", "-l", "-p"]);
            if let Some(lib_dir) = find_matiec_lib_dir(bin) {
                cmd.arg("-I").arg(lib_dir);
            }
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
        return Err((
            "emit_st_compile".to_string(),
            format!("{label} failed on emitted ST: {}", stderr_or_stdout(&out)),
        ));
    }
    record_target_exec(TargetCounter::St, 1, sink);
    Ok(())
}

/// Validate emitted IEC 61131-3 ST with an explicit `iec2c`/`plc` binary and optional isolated telemetry.
pub fn validate_st_with_tool(
    st_code: &str,
    kind: StToolKind,
    bin: &Path,
    timeout: Duration,
    tag: &str,
    telemetry: Option<&Telemetry>,
) -> Result<(), (String, String)> {
    let sink = telemetry.map_or(TelemetrySink::None, TelemetrySink::Direct);
    validate_st_exec(st_code, kind, bin, timeout, tag, sink)
}
