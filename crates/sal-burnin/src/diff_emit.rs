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
    JVM_COMPILE_TIMEOUT, SUBPROCESS_TIMEOUT, cc_available, kotlin_bins, node_available,
    rustc_available, st_validator_tool, swiftc_bin, wgsl_runner_bin,
};
use crate::telemetry::{TargetCounter, TelemetrySink, record_target_exec};
use diff_validators::{
    ExecutionCheck, NativeSpec, check_process, compile_and_run_kotlin_exec, compile_and_run_native,
    compile_and_run_swift_exec, execute_wgsl_exec, run_tool_cmd, validate_st_maybe_run,
    wrap_c_entry, wrap_rust_entry,
};
use sal_codegen::{EmitError, EmitTarget, emit_module};
use sal_core::{Module, check_module, parse_module};

#[path = "diff_wgsl.rs"]
mod diff_wgsl;

pub use diff_wgsl::verify_wgsl_value;
pub(crate) use diff_wgsl::validate_wgsl_parity;
use diff_wgsl::validate_wgsl_naga;

#[path = "diff_emit_parity.rs"]
mod diff_emit_parity;

pub(crate) use diff_emit_parity::{EntryInput, SourceExpectation, check_source_backends};
use std::process::Command;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EmitCheckKind {
    AllTargets,
    HostTargets,
    ScalarEditTargets,
}

#[derive(Default)]
struct EmittedSources {
    c: Option<String>,
    js: Option<String>,
    rs: Option<String>,
    swift: Option<String>,
    kotlin: Option<String>,
    st: Option<String>,
}

struct EmitProfile {
    emit_targets: &'static [(EmitTarget, &'static str)],
    unsupported_targets: &'static [(EmitTarget, &'static str)],
    sig_prefix: &'static str,
    unsupported_reason: &'static str,
    count: u64,
}

const ALL_TARGETS_PROFILE: EmitProfile = EmitProfile {
    emit_targets: &[
        (EmitTarget::C, "c"), (EmitTarget::Rust, "rust"), (EmitTarget::Js, "js"),
        (EmitTarget::Swift, "swift"), (EmitTarget::Kotlin, "kotlin"), (EmitTarget::St, "st"),
    ],
    unsupported_targets: &[], sig_prefix: "emit", unsupported_reason: "", count: 6,
};

const HOST_TARGETS_PROFILE: EmitProfile = EmitProfile {
    emit_targets: &[
        (EmitTarget::C, "c"), (EmitTarget::Rust, "rust"), (EmitTarget::Js, "js"),
        (EmitTarget::Swift, "swift"), (EmitTarget::Kotlin, "kotlin"),
    ],
    unsupported_targets: &[(EmitTarget::St, "st"), (EmitTarget::Wgsl, "wgsl")],
    sig_prefix: "emit_host", unsupported_reason: "Decimal/payload Choice", count: 7,
};

const SCALAR_EDIT_PROFILE: EmitProfile = EmitProfile {
    emit_targets: &[(EmitTarget::C, "c"), (EmitTarget::Rust, "rust"), (EmitTarget::Swift, "swift")],
    unsupported_targets: &[(EmitTarget::Js, "js"), (EmitTarget::St, "st"), (EmitTarget::Wgsl, "wgsl")],
    sig_prefix: "emit_scalar_edit", unsupported_reason: "scalar edit/Decimal", count: 6,
};

fn is_placeholder_output(code: &str) -> bool {
    code.is_empty() || code.contains("/* match */") || code.contains("unsupported")
}

// @sace-calls run_tool_cmd
fn run_emitted_js(js_code: &str, arg: &str, expected: ExecutionCheck) -> Result<(), (String, String)> {
    let full = format!("{js_code}\nprocess.stdout.write(String(entry({arg})));\n");
    let mut node = Command::new("node");
    node.arg("--input-type=module");
    let out = run_tool_cmd(&mut node, Some(full.as_bytes()), SUBPROCESS_TIMEOUT, "node_js", "emit_js_run_timeout", "emit_js_run_spawn")?;
    check_process(&out, expected, "emit_js", "JS")
}

// @sace-calls c11
// @sace-calls rust
// @sace-calls wrap_c_entry
// @sace-calls wrap_rust_entry
fn run_compiled_emit_checks(
    src: &EmittedSources, expected: i64, tag: &str, sink: TelemetrySink<'_>,
) -> Result<(), (String, String)> {
    std::thread::scope(|s| {
        let c_h = src.c.as_deref().filter(|_| cc_available()).map(|code| {
            s.spawn(move || {
                let spec = NativeSpec::c11(SUBPROCESS_TIMEOUT);
                compile_and_run_native(&wrap_c_entry(code, ""), expected, &format!("{tag}_c"), &spec, TargetCounter::C, sink)
            })
        });
        let js_h = src.js.as_deref().filter(|_| node_available()).map(|js| {
            s.spawn(move || {
                run_emitted_js(js, "", ExecutionCheck::Value(expected))?;
                record_target_exec(TargetCounter::Js, 1, sink);
                Ok(())
            })
        });
        let rs_h = src.rs.as_deref().filter(|_| rustc_available()).map(|code| {
            s.spawn(move || {
                let spec = NativeSpec::rust(SUBPROCESS_TIMEOUT);
                compile_and_run_native(&wrap_rust_entry(code, ""), expected, &format!("{tag}_rs"), &spec, TargetCounter::Rust, sink)
            })
        });
        let sw_h = src.swift.as_deref().and_then(|sw| {
            swiftc_bin().map(|swiftc| s.spawn(move || compile_and_run_swift_exec(sw, expected, swiftc, SUBPROCESS_TIMEOUT, &format!("{tag}_swift"), sink)))
        });
        let kt_h = src.kotlin.as_deref().and_then(|kt| {
            kotlin_bins().map(|(kotlinc, java)| s.spawn(move || compile_and_run_kotlin_exec(kt, expected, kotlinc, java, JVM_COMPILE_TIMEOUT, &format!("{tag}_kt"), sink)))
        });
        let st_h = src.st.as_deref().and_then(|st| {
            st_validator_tool().map(|(kind, bin)| s.spawn(move || validate_st_maybe_run(st, Some(expected), kind, bin, SUBPROCESS_TIMEOUT, &format!("{tag}_st"), sink)))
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

// @sace-calls is_placeholder_output
fn verify_emit_profile(
    module: &Module, expected: i64, run_compilers: bool, tag: &str, profile: &EmitProfile,
) -> Result<u64, (String, String)> {
    let mut srcs = EmittedSources::default();
    let prefix = profile.sig_prefix;
    for &(target, name) in profile.emit_targets {
        let code = emit_module(module, target).map_err(|e| (format!("{prefix}_{name}_failed"), format!("{e}")))?;
        if is_placeholder_output(&code) {
            return Err((format!("{prefix}_{name}_placeholder"), format!("target `{name}` emitted placeholder output")));
        }
        match target {
            EmitTarget::C => srcs.c = Some(code),
            EmitTarget::Js => srcs.js = Some(code),
            EmitTarget::Rust => srcs.rs = Some(code),
            EmitTarget::Swift => srcs.swift = Some(code),
            EmitTarget::Kotlin => srcs.kotlin = Some(code),
            EmitTarget::St => srcs.st = Some(code),
            EmitTarget::Wgsl => {}
        }
    }
    for &(target, name) in profile.unsupported_targets {
        match emit_module(module, target) {
            Err(EmitError::Unsupported { .. }) => {}
            Ok(out) => return Err((
                format!("{prefix}_{name}_accepted_unsupported"),
                format!("expected `{name}` fail-closed on {}, got {} bytes", profile.unsupported_reason, out.len()),
            )),
        }
    }
    if run_compilers {
        let sink = if tag.starts_with("shrink_") { TelemetrySink::None } else { TelemetrySink::Global };
        run_compiled_emit_checks(&srcs, expected, tag, sink)?;
    }
    Ok(profile.count)
}

/// Emit all 6 host+PLC targets (`C`, `Rust`, `JS`, `Swift`, `Kotlin`, `ST`) and optionally
/// compile/validate C11, JS, Rust, Swift, Kotlin, and ST against `expected`.
// @sace-calls verify_emit_profile
pub fn verify_emitted_targets(
    module: &Module, expected: i64, run_compilers: bool, tag: &str,
) -> Result<u64, (String, String)> {
    verify_emit_profile(module, expected, run_compilers, tag, &ALL_TARGETS_PROFILE)
}

/// Emit all 5 host targets (`C`, `Rust`, `JS`, `Swift`, `Kotlin`) for rich Wave 1 modules,
/// assert `ST` and `WGSL` fail closed, and optionally compile/execute available toolchains.
// @sace-calls verify_emit_profile
pub fn verify_emitted_host_targets(
    module: &Module, expected: i64, run_compilers: bool, tag: &str,
) -> Result<u64, (String, String)> {
    verify_emit_profile(module, expected, run_compilers, tag, &HOST_TARGETS_PROFILE)
}

/// Emit scalar `edit` modules to `C`, `Rust`, and `Swift`, verify `JS`/`ST`/`WGSL` fail closed,
/// and compile/execute C11, Rust, and Swift binaries against `expected`.
// @sace-calls verify_emit_profile
pub fn verify_scalar_edit_emit_targets(
    module: &Module, expected: i64, run_compilers: bool, tag: &str,
) -> Result<u64, (String, String)> {
    verify_emit_profile(module, expected, run_compilers, tag, &SCALAR_EDIT_PROFILE)
}

/// Exact-signature classifier for emitter shrinker predicates (returns `None` on parse/check fail).
pub fn classify_emit_failure(
    src: &str, expected: i64, run_compilers: bool, kind: EmitCheckKind,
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
// @sace-calls validate_wgsl_naga
pub fn validate_wgsl_source(wgsl_code: &str, run_compilers: bool, tag: &str) -> Result<(), (String, String)> {
    if !run_compilers {
        return Ok(());
    }
    validate_wgsl_naga(wgsl_code, tag)?;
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
// @sace-calls is_placeholder_output
pub fn verify_wgsl_target(module: &Module, run_compilers: bool, tag: &str) -> Result<u64, (String, String)> {
    let code = emit_module(module, EmitTarget::Wgsl)
        .map_err(|e| ("emit_wgsl_failed".to_string(), format!("{e}")))?;
    if is_placeholder_output(&code) {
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
