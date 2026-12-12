//! `sal emit lean [--prove[=kernel|native]] [--allow-unproved] [--entry <fn>]... [-o out.lean] <file.sal>`:
//! Lean 4 extraction of a module's pure fragment and, with `--prove`, a Lean kernel check of
//! every obligation. A prove run fails when `lean` rejects the file or any theorem depends on
//! an axiom outside `propext`, `Classical.choice` and `Quot.sound` (`native` mode also admits
//! the compiler-trust axioms of `native_decide`).

use crate::load_and_check;
use sal_codegen::emit::{LeanEmitOptions, LeanEmitted, emit_lean_from_module};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

/// The standard axioms every kernel-mode theorem may use.
const LEAN_STD_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// The extra axioms `--prove=native` admits (`native_decide` / `bv_decide` trust the compiler).
const LEAN_NATIVE_AXIOMS: [&str; 2] = ["Lean.ofReduceBool", "Lean.trustCompiler"];

/// The Lean toolchain `sal emit lean` targets (used through an `elan` proxy).
const LEAN_TOOLCHAIN: &str = "leanprover/lean4:v4.36.0";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LeanProveMode {
    Off,
    Kernel,
    Native,
}

struct LeanRequest {
    prove: LeanProveMode,
    allow_unproved: bool,
    entries: Vec<String>,
    out: Option<String>,
    input: String,
}

fn lean_flags(args: &[String]) -> Result<LeanRequest, ExitCode> {
    let mut req = LeanRequest { prove: LeanProveMode::Off, allow_unproved: false, entries: Vec::new(), out: None, input: String::new() };
    let mut it = args.iter();
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--prove" | "--prove=kernel" => req.prove = LeanProveMode::Kernel,
            "--prove=native" => req.prove = LeanProveMode::Native,
            "--allow-unproved" => req.allow_unproved = true,
            "--entry" | "-o" => {
                let Some(v) = it.next() else {
                    eprintln!("`{arg}` needs a value");
                    return Err(ExitCode::FAILURE);
                };
                if arg == "-o" { req.out = Some(v.clone()) } else { req.entries.push(v.clone()) }
            }
            flag if flag.starts_with('-') => {
                eprintln!("unknown `sal emit lean` flag `{flag}`");
                return Err(ExitCode::FAILURE);
            }
            path if req.input.is_empty() => req.input = path.to_string(),
            extra => {
                eprintln!("unexpected argument `{extra}`");
                return Err(ExitCode::FAILURE);
            }
        }
    }
    if req.input.is_empty() {
        eprintln!("usage: sal emit lean [--prove[=kernel|native]] [--allow-unproved] [--entry <fn>]... [-o out.lean] <file.sal>");
        return Err(ExitCode::FAILURE);
    }
    Ok(req)
}

/// The Lean namespace of a source file: its stem in `UpperCamelCase` (`SalExtract` if empty).
fn lean_namespace(path: &str) -> String {
    let stem = Path::new(path).file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
    let mut out = String::new();
    let mut upper = true;
    for c in stem.chars() {
        if c.is_ascii_alphanumeric() {
            out.push(if upper { c.to_ascii_uppercase() } else { c });
            upper = false;
        } else {
            upper = true;
        }
    }
    if out.is_empty() || out.starts_with(|c: char| c.is_ascii_digit()) { format!("SalExtract{out}") } else { out }
}

/// `lean`: `$SAL_LEAN`, else the `elan` proxy pinned to [`LEAN_TOOLCHAIN`], else `lean` on `PATH`.
fn lean_command() -> Command {
    if let Some(path) = std::env::var_os("SAL_LEAN") {
        return Command::new(path);
    }
    let elan = std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan/bin/lean"));
    match elan {
        Some(p) if p.exists() => {
            let mut cmd = Command::new(p);
            cmd.arg(format!("+{LEAN_TOOLCHAIN}"));
            cmd
        }
        _ => Command::new("lean"),
    }
}

/// The axioms `#print axioms` reports for each of `theorems` (fails when one is missing).
fn lean_axioms_used(output: &str, ns: &str, theorems: &[String]) -> Result<BTreeSet<String>, String> {
    let mut used = BTreeSet::new();
    for t in theorems {
        let head = format!("'{ns}.{t}'");
        let line = output.lines().find(|l| l.starts_with(&head)).ok_or_else(|| format!("no axiom report for `{t}`"))?;
        if let Some((_, list)) = line.split_once('[') {
            for a in list.trim_end().trim_end_matches(']').split(',') {
                used.insert(a.trim().to_string());
            }
        }
    }
    Ok(used)
}

/// Runs `lean` on `file`; returns the elapsed milliseconds and the axioms used.
fn lean_prove(file: &Path, ns: &str, emitted: &LeanEmitted, mode: LeanProveMode) -> Result<(u128, BTreeSet<String>), String> {
    let started = Instant::now();
    let run = lean_command()
        .arg(file)
        .output()
        .map_err(|e| format!("cannot run `lean` ({e}): install Lean 4.36 with elan, or set SAL_LEAN"))?;
    let ms = started.elapsed().as_millis();
    let output = format!("{}{}", String::from_utf8_lossy(&run.stdout), String::from_utf8_lossy(&run.stderr));
    if !run.status.success() {
        return Err(format!("lean rejected {}:\n{output}", file.display()));
    }
    let used = lean_axioms_used(&output, ns, &emitted.theorems)?;
    let allowed = |a: &str| LEAN_STD_AXIOMS.contains(&a) || (mode == LeanProveMode::Native && LEAN_NATIVE_AXIOMS.contains(&a));
    let bad: Vec<&String> = used.iter().filter(|a| !allowed(a)).collect();
    if !bad.is_empty() {
        return Err(format!("disallowed axioms {bad:?} in {}", file.display()));
    }
    Ok((ms, used))
}

/// Writes `source` to `out`, or prints it.
fn lean_write_or_print(out: Option<&str>, source: &str) -> ExitCode {
    let Some(path) = out else {
        print!("{source}");
        return ExitCode::SUCCESS;
    };
    match std::fs::write(path, source) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("cannot write {path}: {e}");
            ExitCode::FAILURE
        }
    }
}

/// `sal emit lean ...` (arguments after `lean`).
pub(crate) fn cmd_emit_lean(args: &[String]) -> ExitCode {
    let Ok(req) = lean_flags(args) else { return ExitCode::FAILURE };
    let Ok((module, _)) = load_and_check(&req.input) else { return ExitCode::FAILURE };
    let ns = lean_namespace(&req.input);
    let opts = LeanEmitOptions {
        namespace: ns.clone(),
        source: req.input.clone(),
        allow_unproved: req.allow_unproved,
        axiom_check: req.prove != LeanProveMode::Off,
    };
    let entries: Vec<&str> = req.entries.iter().map(String::as_str).collect();
    let emitted = match emit_lean_from_module(&module, (!entries.is_empty()).then_some(entries.as_slice()), &opts) {
        Ok(e) => e,
        Err(e) => {
            eprintln!("emit error: {e}");
            return ExitCode::FAILURE;
        }
    };
    if req.prove == LeanProveMode::Off {
        return lean_write_or_print(req.out.as_deref(), &emitted.source);
    }
    let scratch = std::env::temp_dir().join(format!("sal-emit-lean-{}", std::process::id()));
    let file = req.out.as_ref().map_or_else(|| scratch.join(format!("{ns}.lean")), PathBuf::from);
    let written = file.parent().map_or(Ok(()), std::fs::create_dir_all).and_then(|()| std::fs::write(&file, &emitted.source));
    if let Err(e) = written {
        eprintln!("cannot write {}: {e}", file.display());
        return ExitCode::FAILURE;
    }
    let result = lean_prove(&file, &ns, &emitted, req.prove);
    let _ = std::fs::remove_dir_all(&scratch);
    match result {
        Ok((ms, axioms)) => {
            let mode = if req.prove == LeanProveMode::Native { "native" } else { "kernel" };
            println!("proved {} theorem(s) with lean ({mode} mode) in {ms} ms", emitted.theorems.len());
            println!("axioms: {}", axioms.into_iter().collect::<Vec<_>>().join(", "));
            if !emitted.obligations.is_empty() {
                println!("unproved obligations: {} ({})", emitted.obligations.len(), emitted.obligations.join(", "));
            }
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("prove error: {e}");
            ExitCode::FAILURE
        }
    }
}
