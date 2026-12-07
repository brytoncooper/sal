//! Multi-target source emitter verification helpers (`C`, `Rust`, `JS`, `Swift`, `Kotlin`, `ST`, `WGSL`).

use crate::diff_exec::{
    SUBPROCESS_TIMEOUT, cc_available, new_scratch_dir, node_available, run_cmd_with_timeout,
    rustc_available, swiftc_available,
};
use sal_codegen::{EmitError, EmitTarget, emit_module};
use sal_core::{Module, check_module, parse_module};
use std::fs;
use std::process::Command;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EmitCheckKind {
    AllTargets,
    HostTargets,
    ScalarEditTargets,
}

fn compile_and_run_native(
    file_name: &str,
    full_src: &str,
    compiler: &str,
    flags: &[&str],
    expected: i64,
    (lang, sig_prefix): (&str, &str),
    tag: &str,
) -> Result<(), (String, String)> {
    let tmp = new_scratch_dir(tag).map_err(|e| (format!("{sig_prefix}_io"), e))?;
    let src_path = tmp.0.join(file_name);
    let exe_path = tmp.0.join("emitted_bin");
    fs::write(&src_path, full_src.as_bytes())
        .map_err(|e| (format!("{sig_prefix}_io"), format!("write {lang} file: {e}")))?;
    let mut cmd = Command::new(compiler);
    cmd.args(flags).arg(&src_path).arg("-o").arg(&exe_path);
    let compile = run_cmd_with_timeout(&mut cmd, None, SUBPROCESS_TIMEOUT, compiler).map_err(|e| {
        let k = if e.contains("timed out") { "compile_timeout" } else { "compile_spawn" };
        (format!("{sig_prefix}_{k}"), e)
    })?;
    if !compile.status.success() {
        return Err((
            format!("{sig_prefix}_compile"),
            format!("{compiler} failed on emitted {lang}: {}", String::from_utf8_lossy(&compile.stderr).trim()),
        ));
    }
    let mut run_cmd = Command::new(&exe_path);
    let run = run_cmd_with_timeout(&mut run_cmd, None, SUBPROCESS_TIMEOUT, lang).map_err(|e| {
        let k = if e.contains("timed out") { "run_timeout" } else { "run_spawn" };
        (format!("{sig_prefix}_{k}"), e)
    })?;
    if !run.status.success() {
        return Err((
            format!("{sig_prefix}_run"),
            format!("emitted {lang} exited {}: {}", run.status, String::from_utf8_lossy(&run.stderr).trim()),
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

fn run_emitted_js(js_code: &str, expected: i64) -> Result<(), (String, String)> {
    let full = format!("{js_code}\nprocess.stdout.write(String(entry()));\n");
    let mut node = Command::new("node");
    node.arg("--input-type=module");
    let out = run_cmd_with_timeout(&mut node, Some(full.as_bytes()), SUBPROCESS_TIMEOUT, "node_js").map_err(|e| {
        let k = if e.contains("timed out") { "run_timeout" } else { "run_spawn" };
        (format!("emit_js_{k}"), e)
    })?;
    if !out.status.success() {
        return Err(("emit_js_run".to_string(), format!("emitted JS failed: {}", String::from_utf8_lossy(&out.stderr).trim())));
    }
    let text = String::from_utf8_lossy(&out.stdout);
    let got = text
        .trim()
        .parse::<i64>()
        .map_err(|e| ("emit_js_parse_out".to_string(), format!("parse JS stdout `{text}`: {e}")))?;
    if got != expected {
        return Err(("emit_js_value_mismatch".to_string(), format!("JS mismatch: got {got}, expected {expected}")));
    }
    Ok(())
}

fn run_compiled_emit_checks(
    emitted_c: &str,
    emitted_js: Option<&str>,
    emitted_rs: &str,
    emitted_swift: &str,
    expected: i64,
    tag: &str,
) -> Result<(), (String, String)> {
    if cc_available() {
        let full_c = format!("{emitted_c}\n#include <stdio.h>\nint main(void) {{ printf(\"%lld\", (long long)entry()); return 0; }}\n");
        compile_and_run_native("emitted.c", &full_c, "cc", &["-std=c11", "-Wall", "-Wextra", "-Werror"], expected, ("C11", "emit_c"), &format!("{tag}_c"))?;
    }
    if let Some(js) = emitted_js
        && node_available()
    {
        run_emitted_js(js, expected)?;
    }
    if rustc_available() {
        let full_rs = format!("#![allow(non_snake_case, unused)]\n{emitted_rs}\nfn main() {{ print!(\"{{}}\", entry()); }}\n");
        compile_and_run_native("emitted.rs", &full_rs, "rustc", &["--edition", "2024"], expected, ("Rust", "emit_rust"), &format!("{tag}_rs"))?;
    }
    if swiftc_available() {
        let full_sw = format!("{emitted_swift}\nprint(entry())\n");
        compile_and_run_native("emitted.swift", &full_sw, "swiftc", &[], expected, ("Swift", "emit_swift"), &format!("{tag}_swift"))?;
    }
    Ok(())
}

/// Emit all 6 host+PLC targets (`C`, `Rust`, `JS`, `Swift`, `Kotlin`, `ST`) and optionally
/// compile/execute C11, JS, Rust, and Swift to check semantic equivalence against `expected`.
pub fn verify_emitted_targets(
    module: &Module,
    expected: i64,
    run_compilers: bool,
    tag: &str,
) -> Result<u64, (String, String)> {
    const TARGETS: [(EmitTarget, &str); 6] = [
        (EmitTarget::C, "c"),
        (EmitTarget::Rust, "rust"),
        (EmitTarget::Js, "js"),
        (EmitTarget::Swift, "swift"),
        (EmitTarget::Kotlin, "kotlin"),
        (EmitTarget::St, "st"),
    ];
    let (mut emitted_c, mut emitted_js, mut emitted_rs, mut emitted_swift) =
        (String::new(), String::new(), String::new(), String::new());
    for (target, name) in TARGETS {
        let code = emit_module(module, target).map_err(|e| (format!("emit_{name}_failed"), format!("{e}")))?;
        if code.is_empty() || code.contains("/* match */") || code.contains("unsupported") {
            return Err((format!("emit_{name}_placeholder"), format!("target `{name}` emitted placeholder output")));
        }
        match target {
            EmitTarget::C => emitted_c = code,
            EmitTarget::Js => emitted_js = code,
            EmitTarget::Rust => emitted_rs = code,
            EmitTarget::Swift => emitted_swift = code,
            _ => {}
        }
    }
    if run_compilers {
        run_compiled_emit_checks(&emitted_c, Some(&emitted_js), &emitted_rs, &emitted_swift, expected, tag)?;
    }
    Ok(6)
}

/// Emit all 5 host targets (`C`, `Rust`, `JS`, `Swift`, `Kotlin`) for rich Wave 1 modules,
/// assert `ST` and `WGSL` fail closed, and optionally compile/execute C11, JS, Rust, and Swift.
pub fn verify_emitted_host_targets(
    module: &Module,
    expected: i64,
    run_compilers: bool,
    tag: &str,
) -> Result<u64, (String, String)> {
    const HOST_TARGETS: [(EmitTarget, &str); 5] = [
        (EmitTarget::C, "c"),
        (EmitTarget::Rust, "rust"),
        (EmitTarget::Js, "js"),
        (EmitTarget::Swift, "swift"),
        (EmitTarget::Kotlin, "kotlin"),
    ];
    let (mut emitted_c, mut emitted_js, mut emitted_rs, mut emitted_swift) =
        (String::new(), String::new(), String::new(), String::new());
    for (target, name) in HOST_TARGETS {
        let code = emit_module(module, target).map_err(|e| (format!("emit_host_{name}_failed"), format!("{e}")))?;
        if code.is_empty() || code.contains("/* match */") || code.contains("unsupported") {
            return Err((format!("emit_host_{name}_placeholder"), format!("target `{name}` emitted placeholder output")));
        }
        match target {
            EmitTarget::C => emitted_c = code,
            EmitTarget::Js => emitted_js = code,
            EmitTarget::Rust => emitted_rs = code,
            EmitTarget::Swift => emitted_swift = code,
            _ => {}
        }
    }
    for (target, name) in [(EmitTarget::St, "st"), (EmitTarget::Wgsl, "wgsl")] {
        match emit_module(module, target) {
            Err(EmitError::Unsupported { .. }) => {}
            Ok(out) => {
                return Err((
                    format!("emit_host_{name}_accepted_unsupported"),
                    format!("expected `{name}` fail-closed on Decimal/payload Choice, got {} bytes", out.len()),
                ));
            }
        }
    }
    if run_compilers {
        run_compiled_emit_checks(&emitted_c, Some(&emitted_js), &emitted_rs, &emitted_swift, expected, tag)?;
    }
    Ok(7)
}

/// Emit scalar `edit` modules to `C`, `Rust`, and `Swift`, verify `JS`/`ST`/`WGSL` fail closed,
/// and compile/execute C11, Rust, and Swift binaries against `expected`.
pub fn verify_scalar_edit_emit_targets(
    module: &Module,
    expected: i64,
    run_compilers: bool,
    tag: &str,
) -> Result<u64, (String, String)> {
    const EDIT_TARGETS: [(EmitTarget, &str); 3] = [
        (EmitTarget::C, "c"),
        (EmitTarget::Rust, "rust"),
        (EmitTarget::Swift, "swift"),
    ];
    let (mut emitted_c, mut emitted_rs, mut emitted_swift) = (String::new(), String::new(), String::new());
    for (target, name) in EDIT_TARGETS {
        let code = emit_module(module, target).map_err(|e| (format!("emit_scalar_edit_{name}_failed"), format!("{e}")))?;
        if code.is_empty() || code.contains("/* match */") || code.contains("unsupported") {
            return Err((format!("emit_scalar_edit_{name}_placeholder"), format!("target `{name}` emitted placeholder output")));
        }
        match target {
            EmitTarget::C => emitted_c = code,
            EmitTarget::Rust => emitted_rs = code,
            EmitTarget::Swift => emitted_swift = code,
            _ => {}
        }
    }
    for (target, name) in [(EmitTarget::Js, "js"), (EmitTarget::St, "st"), (EmitTarget::Wgsl, "wgsl")] {
        match emit_module(module, target) {
            Err(EmitError::Unsupported { .. }) => {}
            Ok(out) => {
                return Err((
                    format!("emit_scalar_edit_{name}_accepted_unsupported"),
                    format!("expected `{name}` fail-closed on scalar edit/Decimal, got {} bytes", out.len()),
                ));
            }
        }
    }
    if run_compilers {
        run_compiled_emit_checks(&emitted_c, None, &emitted_rs, &emitted_swift, expected, tag)?;
    }
    Ok(6)
}

/// Exact-signature classifier for emitter shrinker predicates (returns `None` on parse/check fail).
pub fn classify_emit_failure(
    src: &str,
    expected: i64,
    run_compilers: bool,
    kind: EmitCheckKind,
) -> Option<String> {
    let m = parse_module(src).ok()?;
    check_module(&m).ok()?;
    let res = match kind {
        EmitCheckKind::AllTargets => verify_emitted_targets(&m, expected, run_compilers, "shrink_emit"),
        EmitCheckKind::HostTargets => verify_emitted_host_targets(&m, expected, run_compilers, "shrink_host"),
        EmitCheckKind::ScalarEditTargets => verify_scalar_edit_emit_targets(&m, expected, run_compilers, "shrink_se"),
    };
    res.err().map(|(sig, _)| sig)
}

/// Emit a valid GPU-admissible kernel to `EmitTarget::Wgsl` and verify structural WGSL tokens.
pub fn verify_wgsl_supported_target(module: &Module) -> Result<u64, (String, String)> {
    let code = emit_module(module, EmitTarget::Wgsl)
        .map_err(|e| ("emit_wgsl_failed".to_string(), format!("{e}")))?;
    if code.is_empty() || code.contains("/* match */") || code.contains("unsupported") {
        return Err(("emit_wgsl_placeholder".to_string(), "WGSL emitted empty or placeholder output".to_string()));
    }
    for needle in ["alias Meters = f32;", "struct Vec3", "struct Transform", "array<f32, 4>", "ptr<function,", "fn kernelEval"] {
        if !code.contains(needle) {
            return Err(("emit_wgsl_missing_token".to_string(), format!("WGSL output missing `{needle}`")));
        }
    }
    Ok(1)
}
