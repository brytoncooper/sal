#![forbid(unsafe_code)]
//! `sal` CLI — check, run (Cranelift JIT), build (native `.o` via Cranelift or LLVM release / `.wasm`),
//! benchmark, and emit targets (including LLVM IR).

mod build;

use sal_codegen::emit::{CEmitOptions, emit_c_with_options};
use sal_codegen::jit::compile_module_native_for_entry;
use sal_codegen::{EmitTarget, emit_module};
use sal_core::{check_module, parse_module};
use std::env;
use std::fs;
use std::process::ExitCode;
use std::time::Instant;

fn usage() {
    eprintln!(
        "SAL (Symbol-Addressed Language) Stage 0 CLI\n\n\
         USAGE:\n\
           sal check <file.sal>\n\
           sal run   <file.sal> <functionName> [intArgs...]\n\
           sal bench <file.sal> <functionName> [intArgs...]\n\
           sal build [--target native|wasm] [--release] [--size] [--entry <fn>]... <file.sal> -o <out_path>\n\
           sal emit  <c|rust|swift|kotlin|js|st|wgsl> [--header] [--fault=abort|flag] <file.sal>\n\
           sal emit  llvm [--size] [--entry <fn>]... <file.sal>"
    );
}

pub(crate) fn load_and_check(path: &str) -> Result<(sal_core::Module, u128), ExitCode> {
    let src = fs::read_to_string(path).map_err(|e| {
        eprintln!("error reading `{path}`: {e}");
        ExitCode::FAILURE
    })?;
    let t0 = Instant::now();
    let module = parse_module(&src).map_err(|e| {
        eprintln!("{path}: {e}");
        ExitCode::FAILURE
    })?;
    if let Err(err) = check_module(&module) {
        for d in err.diagnostics {
            eprintln!("{path}:{}:{} [{}] {}", d.line, d.col, d.symbol, d.message);
            if let Some(s) = d.suggestion {
                eprintln!("  hint: {s}");
            }
        }
        return Err(ExitCode::FAILURE);
    }
    Ok((module, t0.elapsed().as_micros()))
}

fn parse_i64_args(raw: &[String]) -> Result<Vec<i64>, ExitCode> {
    raw.iter()
        .map(|s| {
            s.parse::<i64>().map_err(|_| {
                eprintln!("error: argument `{s}` is not a valid Int");
                ExitCode::FAILURE
            })
        })
        .collect()
}

pub fn run_native_cmd(args: &[String], bench: bool) -> ExitCode {
    if args.len() < 2 {
        usage();
        return ExitCode::FAILURE;
    }
    let (path, fn_name) = (&args[0], &args[1]);
    let Ok((module, check_us)) = load_and_check(path) else {
        return ExitCode::FAILURE;
    };
    let Ok(call_args) = parse_i64_args(&args[2..]) else {
        return ExitCode::FAILURE;
    };
    let compiled = match compile_module_native_for_entry(&module, fn_name) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("native codegen error: {e}");
            return ExitCode::FAILURE;
        }
    };
    if !bench {
        let t_run = Instant::now();
        return match compiled.call_i64(fn_name, &call_args) {
            Ok(res) => {
                let run_ns = t_run.elapsed().as_nanos();
                println!(
                    "{fn_name}({call_args:?}) = {res}\n  [target: {} | check: {check_us} µs | native JIT compile: {} µs | exec: {run_ns} ns]",
                    compiled.target_triple, compiled.compile_micros
                );
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("execution error: {e}");
                ExitCode::FAILURE
            }
        };
    }
    let iters = 1_000_000u64;
    let mut last = 0i64;
    let t_run = Instant::now();
    for _ in 0..iters {
        match compiled.call_i64(fn_name, &call_args) {
            Ok(v) => last = v,
            Err(e) => {
                eprintln!("execution error: {e}");
                return ExitCode::FAILURE;
            }
        }
    }
    let ns_per_call = (t_run.elapsed().as_nanos() as f64) / (iters as f64);
    println!(
        "SAL Native Benchmark ({})\n  fn: {fn_name}({call_args:?}) -> {last}\n  parse + verify:     {check_us} µs\n  ARM64/x86 codegen:  {} µs\n  1,000,000 calls:    {:.2} ns/call",
        compiled.target_triple, compiled.compile_micros, ns_per_call
    );
    ExitCode::SUCCESS
}

// @sace-calls cmd_emit_llvm
fn cmd_emit(args: &[String]) -> ExitCode {
    if args.len() < 2 {
        usage();
        return ExitCode::FAILURE;
    }
    if args[0] == "llvm" {
        return build::cmd_emit_llvm(&args[1..]);
    }
    let Some(target) = EmitTarget::parse(&args[0]) else {
        eprintln!(
            "unknown target `{}` (expected: c, rust, swift, kotlin, js, st, wgsl, llvm)",
            args[0]
        );
        return ExitCode::FAILURE;
    };
    let mut c_opts = CEmitOptions::default();
    let mut used_c_flag = false;
    let mut input: Option<&str> = None;
    let mut idx = 1;
    while idx < args.len() {
        let arg = args[idx].as_str();
        if arg == "--header" {
            c_opts.emit_header = true;
            used_c_flag = true;
        } else if let Some(val) = arg.strip_prefix("--fault=") {
            used_c_flag = true;
            match val {
                "abort" => c_opts.fault_flag = false,
                "flag" => c_opts.fault_flag = true,
                _ => {
                    eprintln!("unknown `--fault` mode `{val}` (expected: abort, flag)");
                    return ExitCode::FAILURE;
                }
            }
        } else if arg == "--fault" {
            idx += 1;
            let Some(val) = args.get(idx).map(String::as_str) else {
                eprintln!("missing value after `--fault` (expected: abort, flag)");
                return ExitCode::FAILURE;
            };
            used_c_flag = true;
            match val {
                "abort" => c_opts.fault_flag = false,
                "flag" => c_opts.fault_flag = true,
                _ => {
                    eprintln!("unknown `--fault` mode `{val}` (expected: abort, flag)");
                    return ExitCode::FAILURE;
                }
            }
        } else if arg.starts_with('-') {
            eprintln!("unknown option `{arg}`");
            return ExitCode::FAILURE;
        } else if input.is_none() {
            input = Some(arg);
        } else {
            eprintln!("unexpected argument `{arg}`");
            return ExitCode::FAILURE;
        }
        idx += 1;
    }
    if used_c_flag && target != EmitTarget::C {
        eprintln!("error: `--header` and `--fault` are only supported for target `c`");
        return ExitCode::FAILURE;
    }
    let Some(path) = input else {
        usage();
        return ExitCode::FAILURE;
    };
    let Ok((module, _)) = load_and_check(path) else {
        return ExitCode::FAILURE;
    };
    let emitted = if target == EmitTarget::C && used_c_flag {
        emit_c_with_options(&module, c_opts)
    } else {
        emit_module(&module, target)
    };
    match emitted {
        Ok(code) => {
            print!("{code}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("emit error: {e}");
            ExitCode::FAILURE
        }
    }
}

// @sace-calls cmd_emit
fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 {
        usage();
        return ExitCode::FAILURE;
    }
    match args[1].as_str() {
        "check" => match load_and_check(&args[2]) {
            Ok((module, us)) => {
                println!(
                    "OK `{}` — {} symbol(s) verified (types + units + MVS + effects + linear) in {us} µs",
                    args[2],
                    module.items.len()
                );
                ExitCode::SUCCESS
            }
            Err(code) => code,
        },
        "run" => run_native_cmd(&args[2..], false),
        "bench" => run_native_cmd(&args[2..], true),
        "build" => build::cmd_build(&args[2..]),
        "emit" => cmd_emit(&args[2..]),
        _ => {
            usage();
            ExitCode::FAILURE
        }
    }
}
