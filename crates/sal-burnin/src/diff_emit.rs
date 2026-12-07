//! Multi-target source emitter verification helpers (`C`, `Rust`, `JS`, `Swift`, `Kotlin`, `ST`, `WGSL`).

#[path = "diff_validators.rs"]
mod diff_validators;

pub use diff_validators::{
    compile_and_run_kotlin_with_tools, compile_and_run_swift_with_tool, execute_wgsl_with_tool,
    validate_and_run_st_with_tool, validate_st_with_tool, validate_wgsl_with_tool,
};

/// Whether the selected ST toolchain can execute code and observe its fault parameters.
#[must_use]
pub fn st_fault_execution_available() -> bool {
    // @sace-calls st_c_include_dir
    st_validator_tool().is_some_and(|(kind, bin)| {
        let lib_dir = diff_validators::find_matiec_lib_dir(bin);
        diff_validators::st_c_include_dir(kind, lib_dir.as_deref()).is_some()
    })
}

use crate::diff_exec::{
    JVM_COMPILE_TIMEOUT, SUBPROCESS_TIMEOUT, cc_available, kotlin_bins, naga_bin, node_available,
    run_cmd_with_timeout, rustc_available, st_validator_tool, swiftc_bin, wgsl_runner_bin,
};
use crate::telemetry::{TargetCounter, TelemetrySink, record_target_exec};
use diff_validators::{
    ExecutionCheck, NativeSpec, check_process, compile_and_run_kotlin_exec, compile_and_run_native, compile_and_run_swift_exec,
    execute_wgsl_exec, validate_st_maybe_run, validate_wgsl_exec,
};
use sal_codegen::{EmitError, EmitTarget, emit_module};
use sal_core::{Module, check_module, parse_module};

#[path = "diff_wgsl.rs"]
mod diff_wgsl;

pub use diff_wgsl::verify_wgsl_value;
pub(crate) use diff_wgsl::validate_wgsl_parity;

#[path = "diff_emit_parity.rs"]
mod diff_emit_parity;

pub(crate) use diff_emit_parity::{EntryInput, SourceExpectation, check_source_backends};
use std::path::Path;
use std::process::Command;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EmitCheckKind {
    AllTargets,
    HostTargets,
    ScalarEditTargets,
}

struct EmittedSources<'a> {
    c: &'a str,
    js: Option<&'a str>,
    rs: &'a str,
    swift: &'a str,
    kotlin: Option<&'a str>,
    st: Option<&'a str>,
}

fn run_emitted_js(js_code: &str, expected: ExecutionCheck) -> Result<(), (String, String)> {
    let full = format!("{js_code}\nprocess.stdout.write(String(entry()));\n");
    let mut node = Command::new("node");
    node.arg("--input-type=module");
    let out = run_cmd_with_timeout(&mut node, Some(full.as_bytes()), SUBPROCESS_TIMEOUT, "node_js").map_err(|e| {
        let k = if e.contains("timed out") { "run_timeout" } else { "run_spawn" };
        (format!("emit_js_{k}"), e)
    })?;
    check_process(&out, expected, "emit_js", "JS")
}

fn run_compiled_emit_checks(
    src: &EmittedSources<'_>,
    expected: i64,
    tag: &str,
    sink: TelemetrySink<'_>,
) -> Result<(), (String, String)> {
    std::thread::scope(|s| {
        let c_h = cc_available().then(|| {
            s.spawn(move || {
                let full_c = format!(
                    "{}\n#include <stdio.h>\nint main(void) {{ printf(\"%lld\", (long long)entry()); return 0; }}\n",
                    src.c
                );
                let spec = NativeSpec {
                    file_name: "emitted.c",
                    compiler: Path::new("cc"),
                    flags: &["-std=c11", "-Wall", "-Wextra", "-Werror"],
                    lang: "C11",
                    sig_prefix: "emit_c",
                    timeout: SUBPROCESS_TIMEOUT,
                };
                compile_and_run_native(&full_c, expected, &format!("{tag}_c"), &spec)?;
                record_target_exec(TargetCounter::C, 1, sink);
                Ok(())
            })
        });
        let js_h = src.js.filter(|_| node_available()).map(|js| {
            s.spawn(move || {
                run_emitted_js(js, ExecutionCheck::Value(expected))?;
                record_target_exec(TargetCounter::Js, 1, sink);
                Ok(())
            })
        });
        let rs_h = rustc_available().then(|| {
            s.spawn(move || {
                let full_rs = format!("#![allow(non_snake_case, unused)]\n{}\nfn main() {{ print!(\"{{}}\", entry()); }}\n", src.rs);
                let spec = NativeSpec {
                    file_name: "emitted.rs",
                    compiler: Path::new("rustc"),
                    flags: &["--edition", "2024"],
                    lang: "Rust",
                    sig_prefix: "emit_rust",
                    timeout: SUBPROCESS_TIMEOUT,
                };
                compile_and_run_native(&full_rs, expected, &format!("{tag}_rs"), &spec)?;
                record_target_exec(TargetCounter::Rust, 1, sink);
                Ok(())
            })
        });
        let sw_h = swiftc_bin().map(|swiftc| {
            s.spawn(move || {
                compile_and_run_swift_exec(src.swift, expected, swiftc, SUBPROCESS_TIMEOUT, &format!("{tag}_swift"), sink)
            })
        });
        let kt_h = src.kotlin.and_then(|kt| {
            kotlin_bins().map(|(kotlinc, java)| {
                s.spawn(move || {
                    compile_and_run_kotlin_exec(kt, expected, kotlinc, java, JVM_COMPILE_TIMEOUT, &format!("{tag}_kt"), sink)
                })
            })
        });
        let st_h = src.st.and_then(|st| {
            st_validator_tool().map(|(kind, bin)| {
                s.spawn(move || validate_st_maybe_run(st, Some(expected), kind, bin, SUBPROCESS_TIMEOUT, &format!("{tag}_st"), sink))
            })
        });
        for h in [c_h, js_h, rs_h, sw_h, kt_h, st_h].into_iter().flatten() {
            match h.join() {
                Ok(res) => res?,
                Err(_) => return Err(("emit_worker_panic".to_string(), "target compiler thread panicked".to_string())),
            }
        }
        Ok(())
    })
}

/// Emit all 6 host+PLC targets (`C`, `Rust`, `JS`, `Swift`, `Kotlin`, `ST`) and optionally
/// compile/validate C11, JS, Rust, Swift, Kotlin, and ST against `expected`.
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
    let (mut c, mut js, mut rs, mut swift, mut kt, mut st) =
        (String::new(), String::new(), String::new(), String::new(), String::new(), String::new());
    for (target, name) in TARGETS {
        let code = emit_module(module, target).map_err(|e| (format!("emit_{name}_failed"), format!("{e}")))?;
        if code.is_empty() || code.contains("/* match */") || code.contains("unsupported") {
            return Err((format!("emit_{name}_placeholder"), format!("target `{name}` emitted placeholder output")));
        }
        match target {
            EmitTarget::C => c = code,
            EmitTarget::Js => js = code,
            EmitTarget::Rust => rs = code,
            EmitTarget::Swift => swift = code,
            EmitTarget::Kotlin => kt = code,
            EmitTarget::St => st = code,
            EmitTarget::Wgsl => {}
        }
    }
    if run_compilers {
        let sink = if tag.starts_with("shrink_") { TelemetrySink::None } else { TelemetrySink::Global };
        let srcs = EmittedSources {
            c: &c,
            js: Some(&js),
            rs: &rs,
            swift: &swift,
            kotlin: Some(&kt),
            st: Some(&st),
        };
        run_compiled_emit_checks(&srcs, expected, tag, sink)?;
    }
    Ok(6)
}

/// Emit all 5 host targets (`C`, `Rust`, `JS`, `Swift`, `Kotlin`) for rich Wave 1 modules,
/// assert `ST` and `WGSL` fail closed, and optionally compile/execute available toolchains.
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
    let (mut c, mut js, mut rs, mut swift, mut kt) =
        (String::new(), String::new(), String::new(), String::new(), String::new());
    for (target, name) in HOST_TARGETS {
        let code = emit_module(module, target).map_err(|e| (format!("emit_host_{name}_failed"), format!("{e}")))?;
        if code.is_empty() || code.contains("/* match */") || code.contains("unsupported") {
            return Err((format!("emit_host_{name}_placeholder"), format!("target `{name}` emitted placeholder output")));
        }
        match target {
            EmitTarget::C => c = code,
            EmitTarget::Js => js = code,
            EmitTarget::Rust => rs = code,
            EmitTarget::Swift => swift = code,
            EmitTarget::Kotlin => kt = code,
            EmitTarget::St | EmitTarget::Wgsl => {}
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
        let sink = if tag.starts_with("shrink_") { TelemetrySink::None } else { TelemetrySink::Global };
        let srcs = EmittedSources {
            c: &c,
            js: Some(&js),
            rs: &rs,
            swift: &swift,
            kotlin: Some(&kt),
            st: None,
        };
        run_compiled_emit_checks(&srcs, expected, tag, sink)?;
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
    let (mut c, mut rs, mut swift) = (String::new(), String::new(), String::new());
    for (target, name) in EDIT_TARGETS {
        let code = emit_module(module, target).map_err(|e| (format!("emit_scalar_edit_{name}_failed"), format!("{e}")))?;
        if code.is_empty() || code.contains("/* match */") || code.contains("unsupported") {
            return Err((format!("emit_scalar_edit_{name}_placeholder"), format!("target `{name}` emitted placeholder output")));
        }
        match target {
            EmitTarget::C => c = code,
            EmitTarget::Rust => rs = code,
            EmitTarget::Swift => swift = code,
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
        let sink = if tag.starts_with("shrink_") { TelemetrySink::None } else { TelemetrySink::Global };
        let srcs = EmittedSources { c: &c, js: None, rs: &rs, swift: &swift, kotlin: None, st: None };
        run_compiled_emit_checks(&srcs, expected, tag, sink)?;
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
    if !crate::diff_wave1::has_int_entry(src) {
        return None;
    }
    let m = parse_module(src).ok()?;
    check_module(&m).ok()?;
    let res = match kind {
        EmitCheckKind::AllTargets => verify_emitted_targets(&m, expected, run_compilers, "shrink_emit"),
        EmitCheckKind::HostTargets => verify_emitted_host_targets(&m, expected, run_compilers, "shrink_host"),
        EmitCheckKind::ScalarEditTargets => verify_scalar_edit_emit_targets(&m, expected, run_compilers, "shrink_se"),
    };
    res.err().map(|(sig, _)| sig)
}

/// Validate already-emitted WGSL source with `naga` and execute on `sal-wgsl-runner` when available.
/// Without a module there is no oracle, so execution checks only `sal_fault`; use
/// `verify_wgsl_value` to compare the returned value with the interpreter.
pub fn validate_wgsl_source(
    wgsl_code: &str,
    run_compilers: bool,
    tag: &str,
) -> Result<(), (String, String)> {
    if !run_compilers {
        return Ok(());
    }
    if let Some(naga) = naga_bin() {
        validate_wgsl_exec(wgsl_code, naga, SUBPROCESS_TIMEOUT, tag, TelemetrySink::Global)?;
    }
    if let Some(runner) = wgsl_runner_bin() {
        let entry = if wgsl_code.contains("fn entry(") {
            Some("entry")
        } else if wgsl_code.contains("fn kernelEval(") {
            Some("kernelEval")
        } else {
            None
        };
        if entry.is_some() {
            execute_wgsl_exec(wgsl_code, entry, None, runner, SUBPROCESS_TIMEOUT, tag, TelemetrySink::Global)?;
        }
    }
    Ok(())
}

/// Emit a valid GPU-admissible kernel to `EmitTarget::Wgsl`, verify structural tokens, and
/// when `run_compilers` is true validate with `naga` and execute via `sal-wgsl-runner` if installed.
pub fn verify_wgsl_target(module: &Module, run_compilers: bool, tag: &str) -> Result<u64, (String, String)> {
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
    validate_wgsl_parity(module, &code, "kernelEval", run_compilers, tag)?;
    Ok(1)
}

/// Emit a valid GPU-admissible kernel to `EmitTarget::Wgsl` and validate/execute if tools are installed.
pub fn verify_wgsl_supported_target(module: &Module) -> Result<u64, (String, String)> {
    verify_wgsl_target(module, true, "wgsl")
}
