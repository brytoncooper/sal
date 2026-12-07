use super::stderr_or_stdout;
use crate::diff_exec::{new_scratch_dir, run_cmd_with_timeout};
use crate::telemetry::{TargetCounter, Telemetry, TelemetrySink, record_target_exec};
use std::fs;
use std::path::Path;
use std::process::{Command, Output};
use std::time::Duration;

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

pub(in crate::diff_emit) fn run_wgsl(
    wgsl_code: &str,
    entry: Option<&str>,
    expected: Option<i64>,
    runner_bin: &Path,
    timeout: Duration,
    tag: &str,
) -> Result<(Output, i32, i32), (String, String)> {
    let tmp = new_scratch_dir(tag).map_err(|e| ("emit_wgsl_io".to_string(), e))?;
    let wgsl_path = tmp.0.join("shader.wgsl");
    fs::write(&wgsl_path, wgsl_code.as_bytes())
        .map_err(|e| ("emit_wgsl_io".to_string(), format!("write WGSL file: {e}")))?;
    let mut cmd = Command::new(runner_bin);
    cmd.arg(&wgsl_path);
    if let Some(ep) = entry { cmd.arg("--entry").arg(ep); }
    if let Some(exp) = expected.and_then(|value| i32::try_from(value).ok()) {
        cmd.arg("--expect-i32").arg(exp.to_string());
    }
    let out = run_cmd_with_timeout(&mut cmd, None, timeout, "sal-wgsl-runner").map_err(|e| {
        let sig = if e.contains("timed out") { "emit_wgsl_exec_timeout" } else { "emit_wgsl_exec_fail" };
        (sig.to_string(), e)
    })?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let (value, fault) = parse_wgsl_runner_output(&stdout).ok_or_else(|| (
        "emit_wgsl_exec_fail".to_string(),
        format!("invalid sal-wgsl-runner response ({}): {}", out.status, stderr_or_stdout(&out)),
    ))?;
    Ok((out, value, fault))
}

// @sace-calls run_wgsl
pub(crate) fn execute_wgsl_exec(
    wgsl_code: &str,
    entry: Option<&str>,
    expected: Option<i64>,
    runner_bin: &Path,
    timeout: Duration,
    tag: &str,
    sink: TelemetrySink<'_>,
) -> Result<(i32, i32), (String, String)> {
    let (out, got, fault) = run_wgsl(wgsl_code, entry, expected, runner_bin, timeout, tag)?;
    if fault != 0 {
        return Err(("emit_wgsl_exec_fail".to_string(), format!("WGSL faulted (FAULT={fault}, RESULT={got}): {}", stderr_or_stdout(&out))));
    }
    if let Some(exp) = expected && i64::from(got) != exp {
        return Err(("emit_wgsl_exec_mismatch".to_string(), format!("WGSL mismatch: got {got}, expected {exp}")));
    }
    if !out.status.success() {
        return Err(("emit_wgsl_exec_fail".to_string(), format!("sal-wgsl-runner exited {}: {}", out.status, stderr_or_stdout(&out))));
    }
    record_target_exec(TargetCounter::WgslExec, 1, sink);
    Ok((got, fault))
}

/// Execute emitted WGSL via `sal-wgsl-runner` and return its `(result, sal_fault)` readback.
/// A nonzero fault is reported as an error. An optional oracle is compared at full `i64` width.
pub fn execute_wgsl_with_tool(
    wgsl_code: &str,
    entry: Option<&str>,
    expected: Option<i64>,
    runner_bin: &Path,
    timeout: Duration,
    tag: &str,
    telemetry: Option<&Telemetry>,
) -> Result<(i32, i32), (String, String)> {
    let sink = telemetry.map_or(TelemetrySink::None, TelemetrySink::Direct);
    execute_wgsl_exec(wgsl_code, entry, expected, runner_bin, timeout, tag, sink)
}
