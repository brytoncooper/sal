//! Execute whichever source emitters accept a parity fixture. Emitters that return
//! `EmitError::Unsupported` are skipped and never counted. Value fixtures cover the
//! host languages only; trap fixtures also run WGSL. ST has no trap channel, so
//! `diff_faults` accounts for it separately.

use super::diff_validators::{
    ExecutionCheck, NativeSpec, compile_kotlin_check, compile_native_check, wrap_c_entry,
    wrap_kotlin_entry, wrap_rust_entry, wrap_swift_entry,
};
use super::diff_wgsl::verify_wgsl_fault;
use super::run_emitted_js;
use crate::diff_exec::{JVM_COMPILE_TIMEOUT, SUBPROCESS_TIMEOUT, cc_available, kotlin_bins, node_available, rustc_available, swiftc_bin};
use crate::telemetry::{TargetCounter, TelemetrySink, record_target_exec};
use sal_codegen::{EmitError, EmitTarget, emit_module};
use sal_core::ast::Item;
use sal_core::Module;
use std::path::Path;

pub(crate) use super::diff_validators::ExecutionCheck as SourceExpectation;

#[derive(Clone, Copy)]
pub(crate) enum EntryInput {
    None,
    Scalar(i64),
    // SAL currently has no Array literal. Supply a fixed-size array at the host boundary.
    Array,
}

#[derive(Clone, Copy)]
enum Tool<'a> {
    C,
    Rust,
    Js,
    Swift(&'a Path),
    Kotlin(&'a Path, &'a Path),
}

// @sace-calls check_host_source
pub(crate) fn check_source_backends(
    module: &Module, input: EntryInput, expected: ExecutionCheck, tag: &str,
    sink: TelemetrySink<'_>, mut verified: impl FnMut(&'static str),
) -> Vec<String> {
    if module.items.iter().any(|item| matches!(item, Item::ExternFn(_))) {
        return Vec::new();
    }
    let hosts = [
        (EmitTarget::C, "c11", cc_available().then_some(Tool::C), TargetCounter::C),
        (EmitTarget::Rust, "rust", rustc_available().then_some(Tool::Rust), TargetCounter::Rust),
        (EmitTarget::Js, "js", node_available().then_some(Tool::Js), TargetCounter::Js),
        (EmitTarget::Swift, "swift", swiftc_bin().map(Tool::Swift), TargetCounter::Swift),
        (EmitTarget::Kotlin, "kotlin", kotlin_bins().map(|(kc, java)| Tool::Kotlin(kc, java)), TargetCounter::Kotlin),
    ];
    let mut errors = Vec::new();
    for (target, name, tool, counter) in hosts {
        let Some(tool) = tool else { continue; };
        let Ok(code) = emit_module(module, target) else { continue; };
        match check_host_source(tool, &code, input, expected, tag) {
            Ok(true) => {
                record_target_exec(counter, 1, sink);
                verified(name);
            }
            Ok(false) => {}
            Err((sig, detail)) => errors.push(format!("{name} [{sig}]: {detail}")),
        }
    }
    if !matches!(input, EntryInput::None) || !matches!(expected, ExecutionCheck::Trap) {
        return errors;
    }
    match emit_module(module, EmitTarget::Wgsl) {
        Ok(code) => match verify_wgsl_fault(&code, "entry", tag, sink) {
            Ok(true) => verified("wgsl"),
            Ok(false) => {}
            Err((sig, detail)) => errors.push(format!("wgsl [{sig}]: {detail}")),
        },
        Err(EmitError::Unsupported { .. }) => {}
    }
    errors
}

// @sace-calls wrap_c_entry
// @sace-calls wrap_rust_entry
// @sace-calls wrap_swift_entry
// @sace-calls wrap_kotlin_entry
// @sace-calls c11
// @sace-calls rust
// @sace-calls swift
fn check_host_source(
    tool: Tool<'_>, code: &str, input: EntryInput, expected: ExecutionCheck, tag: &str,
) -> Result<bool, (String, String)> {
    let arg = match input {
        EntryInput::None => String::new(),
        EntryInput::Scalar(value) => match tool {
            Tool::Js => format!("{value}n"),
            Tool::Kotlin(..) => format!("{value}L"),
            _ => value.to_string(),
        },
        EntryInput::Array => match tool {
            Tool::Rust | Tool::Swift(_) => "[7, 9]".to_string(),
            Tool::Kotlin(..) => "arrayOf(7L, 9L)".to_string(),
            Tool::C | Tool::Js => return Ok(false),
        },
    };
    // A definition in the selected target is required. An undeclared helper,
    // rejected compiler invocation or crashed compiler is a harness failure.
    match tool {
        Tool::Js => run_emitted_js(code, &arg, expected)?,
        Tool::Kotlin(kotlinc, java) => compile_kotlin_check(&wrap_kotlin_entry(code, &arg), expected, kotlinc, java, JVM_COMPILE_TIMEOUT, tag)?,
        Tool::C => compile_native_check(&wrap_c_entry(code, &arg), expected, tag, &NativeSpec::c11(SUBPROCESS_TIMEOUT))?,
        Tool::Rust => compile_native_check(&wrap_rust_entry(code, &arg), expected, tag, &NativeSpec::rust(SUBPROCESS_TIMEOUT))?,
        Tool::Swift(swiftc) => compile_native_check(&wrap_swift_entry(code, &arg), expected, tag, &NativeSpec::swift(swiftc, SUBPROCESS_TIMEOUT))?,
    }
    Ok(true)
}
