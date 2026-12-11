//! `sal build` subcommand — standalone native `.o` (AOT) and WebAssembly 1.0 `.wasm` + `.mjs` builds.

use crate::load_and_check;
use sal_codegen::aot::ensure_runtime_staticlib_for_object;
use sal_codegen::{compile_module_object, compile_module_wasm};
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
    let mut idx = 0;

    while idx < args.len() {
        let arg = args[idx].as_str();
        if arg == "--target" {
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
        eprintln!("error: missing input `<file.sal>`\nusage: sal build [--target native|wasm] <file.sal> -o <out_path>");
        return Err(ExitCode::FAILURE);
    };
    let Some(out) = out else {
        eprintln!("error: missing output `-o <out_path>`\nusage: sal build [--target native|wasm] <file.sal> -o <out_path>");
        return Err(ExitCode::FAILURE);
    };
    Ok(BuildRequest { target, input, out })
}

fn emit_native_object(module: &sal_core::Module, out: &str, check_us: u128) -> ExitCode {
    let artifact = match compile_module_object(module) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("native AOT codegen error: {e}");
            return ExitCode::FAILURE;
        }
    };
    if let Err(e) = fs::write(out, &artifact.object_bytes) {
        eprintln!("error writing `{out}`: {e}");
        return ExitCode::FAILURE;
    }
    let rt_info = match ensure_runtime_staticlib_for_object(Path::new(out)) {
        Ok(info) => info,
        Err(e) => {
            eprintln!("native runtime staticlib error: {e}");
            return ExitCode::FAILURE;
        }
    };
    let exports = artifact.exports.join(", ");
    println!(
        "Built `{out}` ({} bytes)\n  [target: {} | check: {check_us} µs | AOT compile: {} µs]\n  exports (C-ABI): {exports}",
        artifact.object_bytes.len(),
        artifact.target_triple,
        artifact.compile_micros
    );
    if let Some(rt) = rt_info {
        println!(
            "  runtime archive: `{}` (link flags: {})",
            rt.archive_path.display(),
            rt.native_flags.join(" ")
        );
    }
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

/// Execute `sal build [--target native|wasm] <file.sal> -o <out_path>`.
pub fn cmd_build(args: &[String]) -> ExitCode {
    let Ok(cfg) = parse_cli_flags(args) else {
        return ExitCode::FAILURE;
    };
    let Ok((module, check_us)) = load_and_check(&cfg.input) else {
        return ExitCode::FAILURE;
    };
    match cfg.target {
        BuildTarget::Native => emit_native_object(&module, &cfg.out, check_us),
        BuildTarget::Wasm => emit_wasm_bundle(&module, &cfg.out, check_us),
    }
}
