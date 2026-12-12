//! `sal build` subcommand — standalone native `.o` (Cranelift AOT dev builds, or LLVM `--release`
//! `-O3` / `--size` `-Oz` builds via `SAL-MIR`) and WebAssembly 1.0 `.wasm` + `.mjs` builds, plus
//! `sal emit llvm` textual LLVM IR.

use crate::load_and_check;
use sal_codegen::aot::{RuntimeLinkInfo, ensure_runtime_staticlib_for_object};
use sal_codegen::mir::retain_reachable_items;
use sal_codegen::{
    LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object, compile_module_object,
    compile_module_wasm, lower_module_to_mir,
};
use std::fs;
use std::path::Path;
use std::process::ExitCode;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BuildTarget {
    Native,
    Wasm,
}

struct BuildRequest {
    target: BuildTarget,
    input: String,
    out: String,
    release: bool,
    size: bool,
    entries: Vec<String>,
}

const BUILD_USAGE: &str =
    "usage: sal build [--target native|wasm] [--release] [--size] [--entry <fn>]... <file.sal> -o <out_path>";

/// Parse `--entry <fn>` / `--entry=<fn>` at `args[idx]`; returns how many arguments were consumed.
pub(crate) fn parse_entry_flag(args: &[String], idx: usize, entries: &mut Vec<String>) -> Result<usize, ExitCode> {
    let arg = args[idx].as_str();
    if arg == "--entry" {
        let Some(val) = args.get(idx + 1) else {
            eprintln!("error: `--entry` requires a function name");
            return Err(ExitCode::FAILURE);
        };
        entries.push(val.clone());
        return Ok(2);
    }
    if let Some(val) = arg.strip_prefix("--entry=") {
        entries.push(val.to_string());
        return Ok(1);
    }
    Ok(0)
}

fn parse_target(raw: &str) -> Result<BuildTarget, ExitCode> {
    match raw {
        "native" => Ok(BuildTarget::Native),
        "wasm" => Ok(BuildTarget::Wasm),
        other => {
            eprintln!("error: unknown build target `{other}` (expected `native` or `wasm`)");
            Err(ExitCode::FAILURE)
        }
    }
}

fn parse_cli_flags(args: &[String]) -> Result<BuildRequest, ExitCode> {
    let mut target = BuildTarget::Native;
    let mut input: Option<String> = None;
    let mut out: Option<String> = None;
    let (mut release, mut size, mut entries) = (false, false, Vec::new());
    let mut idx = 0;

    while idx < args.len() {
        let arg = args[idx].as_str();
        let consumed = parse_entry_flag(args, idx, &mut entries)?;
        if consumed > 0 {
            idx += consumed;
        } else if arg == "--release" || arg == "--size" {
            release = true;
            size |= arg == "--size";
            idx += 1;
        } else if arg == "--target" {
            let Some(val) = args.get(idx + 1) else {
                eprintln!("error: `--target` requires `native` or `wasm`");
                return Err(ExitCode::FAILURE);
            };
            target = parse_target(val)?;
            idx += 2;
        } else if let Some(val) = arg.strip_prefix("--target=") {
            target = parse_target(val)?;
            idx += 1;
        } else if arg == "-o" || arg == "--out" {
            let Some(val) = args.get(idx + 1) else {
                eprintln!("error: `{arg}` requires an output path");
                return Err(ExitCode::FAILURE);
            };
            out = Some(val.clone());
            idx += 2;
        } else if arg.starts_with('-') {
            eprintln!("error: unknown option `{arg}` for `sal build`");
            return Err(ExitCode::FAILURE);
        } else if input.is_none() {
            input = Some(arg.to_string());
            idx += 1;
        } else {
            eprintln!("error: unexpected extra argument `{arg}`");
            return Err(ExitCode::FAILURE);
        }
    }

    let Some(input) = input else {
        eprintln!("error: missing input `<file.sal>`\n{BUILD_USAGE}");
        return Err(ExitCode::FAILURE);
    };
    let Some(out) = out else {
        eprintln!("error: missing output `-o <out_path>`\n{BUILD_USAGE}");
        return Err(ExitCode::FAILURE);
    };
    if target == BuildTarget::Wasm && (release || !entries.is_empty()) {
        eprintln!("error: `--release`, `--size`, and `--entry` are only supported for `--target native`");
        return Err(ExitCode::FAILURE);
    }
    Ok(BuildRequest { target, input, out, release, size, entries })
}

/// Write a native object to `out` and stage `libsal_rt.a` next to it when the object needs it.
fn write_object_with_runtime(out: &str, bytes: &[u8]) -> Result<Option<RuntimeLinkInfo>, ExitCode> {
    if let Err(e) = fs::write(out, bytes) {
        eprintln!("error writing `{out}`: {e}");
        return Err(ExitCode::FAILURE);
    }
    ensure_runtime_staticlib_for_object(Path::new(out)).map_err(|e| {
        eprintln!("native runtime staticlib error: {e}");
        ExitCode::FAILURE
    })
}

fn print_runtime_info(rt_info: Option<RuntimeLinkInfo>) {
    if let Some(rt) = rt_info {
        println!(
            "  runtime archive: `{}` (link flags: {})",
            rt.archive_path.display(),
            rt.native_flags.join(" ")
        );
    }
}

fn emit_native_object(module: &sal_core::Module, out: &str, check_us: u128) -> ExitCode {
    let artifact = match compile_module_object(module) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("native AOT codegen error: {e}");
            return ExitCode::FAILURE;
        }
    };
    let rt_info = match write_object_with_runtime(out, &artifact.object_bytes) {
        Ok(info) => info,
        Err(code) => return code,
    };
    let exports = artifact.exports.join(", ");
    println!(
        "Built `{out}` ({} bytes)\n  [target: {} | check: {check_us} µs | AOT compile: {} µs]\n  exports (C-ABI): {exports}",
        artifact.object_bytes.len(),
        artifact.target_triple,
        artifact.compile_micros
    );
    print_runtime_info(rt_info);
    ExitCode::SUCCESS
}

fn emit_llvm_object(module: &sal_core::Module, cfg: &BuildRequest, check_us: u128) -> ExitCode {
    let options = LlvmBuildOptions {
        opt: if cfg.size { LlvmOptLevel::Oz } else { LlvmOptLevel::O3 },
        entries: (!cfg.entries.is_empty()).then(|| cfg.entries.clone()),
    };
    let artifact = match compile_module_llvm_object(module, &options) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("LLVM release codegen error: {e}");
            return ExitCode::FAILURE;
        }
    };
    let rt_info = match write_object_with_runtime(&cfg.out, &artifact.object_bytes) {
        Ok(info) => info,
        Err(code) => return code,
    };
    println!(
        "Built `{}` ({} bytes)\n  [target: {} | check: {check_us} µs | SAL-MIR + LLVM {} compile: {} µs]\n  exports (C-ABI): {}",
        cfg.out,
        artifact.object_bytes.len(),
        artifact.target_triple,
        artifact.opt.clang_flag(),
        artifact.compile_micros,
        artifact.exports.join(", ")
    );
    print_runtime_info(rt_info);
    ExitCode::SUCCESS
}

fn emit_wasm_bundle(module: &sal_core::Module, out: &str, check_us: u128) -> ExitCode {
    let artifact = match compile_module_wasm(module) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("WASM codegen error: {e}");
            return ExitCode::FAILURE;
        }
    };
    if let Err(e) = fs::write(out, &artifact.bytes) {
        eprintln!("error writing `{out}`: {e}");
        return ExitCode::FAILURE;
    }
    let mjs_path = format!("{out}.mjs");
    if let Err(e) = fs::write(&mjs_path, &artifact.js_loader) {
        eprintln!("error writing `{mjs_path}`: {e}");
        return ExitCode::FAILURE;
    }
    println!(
        "Built `{out}` ({} bytes) + `{mjs_path}` ({} bytes)\n  [target: wasm32 | check: {check_us} µs | WASM compile: {} µs]",
        artifact.bytes.len(),
        artifact.js_loader.len(),
        artifact.compile_micros
    );
    ExitCode::SUCCESS
}

// @sace-calls emit_llvm_object
/// Execute `sal build [--target native|wasm] [--release] [--size] [--entry <fn>]... <file.sal> -o <out_path>`.
///
/// Plain native builds stay on the millisecond Cranelift AOT path (optionally tree-shaken to the
/// `--entry` roots); `--release` / `--size` lower through `SAL-MIR` to LLVM IR and run clang.
pub fn cmd_build(args: &[String]) -> ExitCode {
    let Ok(cfg) = parse_cli_flags(args) else {
        return ExitCode::FAILURE;
    };
    let Ok((module, check_us)) = load_and_check(&cfg.input) else {
        return ExitCode::FAILURE;
    };
    match cfg.target {
        BuildTarget::Native if cfg.release => emit_llvm_object(&module, &cfg, check_us),
        BuildTarget::Native if !cfg.entries.is_empty() => {
            let roots: Vec<&str> = cfg.entries.iter().map(String::as_str).collect();
            match retain_reachable_items(&module, &roots) {
                Ok(shaken) => emit_native_object(&shaken, &cfg.out, check_us),
                Err(e) => {
                    eprintln!("error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        BuildTarget::Native => emit_native_object(&module, &cfg.out, check_us),
        BuildTarget::Wasm => emit_wasm_bundle(&module, &cfg.out, check_us),
    }
}

/// Execute `sal emit llvm [--size] [--entry <fn>]... <file.sal>`: print the `SAL-MIR` lowered LLVM IR.
pub fn cmd_emit_llvm(args: &[String]) -> ExitCode {
    let (mut size, mut entries, mut input) = (false, Vec::new(), None);
    let mut idx = 0;
    while idx < args.len() {
        let consumed = match parse_entry_flag(args, idx, &mut entries) {
            Ok(n) => n,
            Err(code) => return code,
        };
        let arg = args[idx].as_str();
        if consumed > 0 {
            idx += consumed;
            continue;
        }
        if arg == "--size" {
            size = true;
        } else if arg.starts_with('-') || input.is_some() {
            eprintln!("error: unexpected argument `{arg}`\nusage: sal emit llvm [--size] [--entry <fn>]... <file.sal>");
            return ExitCode::FAILURE;
        } else {
            input = Some(arg);
        }
        idx += 1;
    }
    let Some(path) = input else {
        eprintln!("error: missing input `<file.sal>`\nusage: sal emit llvm [--size] [--entry <fn>]... <file.sal>");
        return ExitCode::FAILURE;
    };
    let Ok((module, _)) = load_and_check(path) else {
        return ExitCode::FAILURE;
    };
    let roots: Vec<&str> = entries.iter().map(String::as_str).collect();
    let opt = if size { LlvmOptLevel::Oz } else { LlvmOptLevel::O3 };
    let entry_slice = (!roots.is_empty()).then_some(roots.as_slice());
    let emitted = lower_module_to_mir(&module, entry_slice)
        .map_err(sal_codegen::LlvmError::from)
        .and_then(|mir| sal_codegen::llvm::emit_mir_llvm_ir_for_entries(&mir, opt, entry_slice));
    match emitted {
        Ok(ir) => {
            print!("{ir}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("LLVM emit error: {e}");
            ExitCode::FAILURE
        }
    }
}
