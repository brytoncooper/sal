#![forbid(unsafe_code)]
//! `sal` CLI — check, run (Cranelift JIT), build (native `.o` / `.wasm`), benchmark, and emit targets.

mod build;

use sal_codegen::{EmitTarget, compile_module_native, emit_module};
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
           sal build [--target native|wasm] <file.sal> -o <out_path>\n\
           sal emit  <c|rust|swift|kotlin|js|st|wgsl> <file.sal>"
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
    let compiled = match compile_module_native(&module) {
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
        "emit" if args.len() >= 4 => {
            let Some(target) = EmitTarget::parse(&args[2]) else {
                eprintln!("unknown target `{}` (expected: c, rust, swift, kotlin, js, st, wgsl)", args[2]);
                return ExitCode::FAILURE;
            };
            let Ok((module, _)) = load_and_check(&args[3]) else {
                return ExitCode::FAILURE;
            };
            match emit_module(&module, target) {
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
        _ => {
            usage();
            ExitCode::FAILURE
        }
    }
}
