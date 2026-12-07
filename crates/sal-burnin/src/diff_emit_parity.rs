//! Execute whichever source emitters accept a parity fixture. Emitters that return
//! `EmitError::Unsupported` are skipped and never counted. Value fixtures cover the
//! host languages only; trap fixtures also run WGSL. ST has no trap channel, so
//! `diff_faults` accounts for it separately.

use super::diff_validators::{ExecutionCheck, NativeSpec, compile_kotlin_check, compile_native_check};
use super::diff_wgsl::verify_wgsl_fault;
use super::run_emitted_js;
use crate::diff_exec::{JVM_COMPILE_TIMEOUT, SUBPROCESS_TIMEOUT, cc_available, kotlin_bins, node_available, rustc_available, swiftc_bin};
use crate::telemetry::{TargetCounter, TelemetrySink, record_target_exec};
use sal_codegen::{EmitError, EmitTarget, emit_module};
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
    module: &Module,
    input: EntryInput,
    expected: ExecutionCheck,
    tag: &str,
    sink: TelemetrySink<'_>,
    mut verified: impl FnMut(&'static str),
) -> Vec<String> {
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
        Tool::Js => {
            let wrapped = if arg.is_empty() {
                code.to_owned()
            } else {
                format!("{code}\nconst salEntry = entry; entry = () => salEntry({arg});")
            };
            run_emitted_js(&wrapped, expected)?;
        }
        Tool::Kotlin(kotlinc, java) => {
            let full = format!("{code}\nfun main() {{ println(entry({arg})) }}\n");
            compile_kotlin_check(&full, expected, kotlinc, java, JVM_COMPILE_TIMEOUT, tag)?;
        }
        tool => {
            let (full, file_name, compiler, flags, lang, sig_prefix): (_, _, _, &[_], _, _) = match tool {
                Tool::C => (
                    format!("{code}\n#include <stdio.h>\nint main(void) {{ printf(\"%lld\", (long long)entry({arg})); }}\n"),
                    "emitted.c", Path::new("cc"), &["-std=c11", "-Wall", "-Wextra", "-Werror"], "C11", "emit_c",
                ),
                Tool::Rust => (
                    format!("#![allow(non_snake_case, unused)]\n{code}\nfn main() {{ print!(\"{{}}\", entry({arg})); }}\n"),
                    "emitted.rs", Path::new("rustc"), &["--edition", "2024"], "Rust", "emit_rust",
                ),
                Tool::Swift(swiftc) => (
                    format!("{code}\nprint(entry({arg}))\n"), "emitted.swift", swiftc, &[], "Swift", "emit_swift",
                ),
                Tool::Js | Tool::Kotlin(..) => return Err(("emit_harness".into(), "unexpected native compiler".into())),
            };
            let spec = NativeSpec { file_name, compiler, flags, lang, sig_prefix, timeout: SUBPROCESS_TIMEOUT };
            compile_native_check(&full, expected, tag, &spec)?;
        }
    }
    Ok(true)
}
