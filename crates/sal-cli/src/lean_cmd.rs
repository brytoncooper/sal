//! `sal emit lean [--prove[=kernel|native]] [--allow-unproved] [--entry <fn>]... [-o out.lean] <file.sal>`:
//! Lean 4 extraction of a module's pure fragment and, with `--prove`, a Lean kernel check of
//! every obligation. A prove run fails when `lean` rejects the file or any theorem depends on
//! an axiom outside `propext`, `Classical.choice` and `Quot.sound` (`native` mode also admits
//! the compiler-trust axioms of `native_decide`). Axiom reports are read only after a fresh
//! per-run marker the file prints right before its `#print axioms` block, so nothing printed
//! earlier can spoof them.

use crate::load_and_check;
use sal_codegen::emit::{LeanEmitOptions, LeanEmitted, emit_lean_from_module};
use sal_core::Module;
use sal_core::ast::{Item, qualify};
use std::collections::BTreeSet;
use std::hash::{BuildHasher, Hasher, RandomState};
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

/// A fresh, unguessable marker line for the axiom block (`[A-Za-z0-9_]` only): two hashes
/// keyed by `RandomState`, which the standard library seeds from OS randomness.
fn lean_axiom_marker() -> String {
    let mut h = RandomState::new().build_hasher();
    h.write_u32(std::process::id());
    format!("SAL_AXIOM_REPORT_{:016x}{:016x}", h.finish(), RandomState::new().hash_one(std::process::id()))
}

/// The axiom reports printed after the single `marker` line, one per entry (wrapped
/// continuation lines, which start with whitespace, are joined onto their report).
fn lean_axiom_reports(output: &str, marker: &str) -> Result<Vec<String>, String> {
    let markers = output.lines().filter(|l| l.trim() == marker).count();
    if markers != 1 {
        return Err(format!("expected exactly one axiom-report marker in the lean output, found {markers}"));
    }
    let mut reports: Vec<String> = Vec::new();
    for line in output.lines().skip_while(|l| l.trim() != marker).skip(1) {
        match reports.last_mut() {
            Some(last) if line.starts_with(char::is_whitespace) && !line.trim().is_empty() => {
                last.push(' ');
                last.push_str(line.trim());
            }
            _ if line.trim().is_empty() => {}
            _ => reports.push(line.trim().to_string()),
        }
    }
    Ok(reports)
}

/// The axioms `#print axioms` reports for `theorems`: exactly one report per theorem, in file
/// order, after the marker (a missing, extra or malformed report fails the run).
// @sace-calls lean_axiom_reports
fn lean_axioms_used(output: &str, marker: &str, ns: &str, theorems: &[String]) -> Result<BTreeSet<String>, String> {
    let reports = lean_axiom_reports(output, marker)?;
    if reports.len() != theorems.len() {
        return Err(format!("expected {} axiom report(s), lean printed {}:\n{}", theorems.len(), reports.len(), reports.join("\n")));
    }
    let mut used = BTreeSet::new();
    for (t, report) in theorems.iter().zip(&reports) {
        let head = format!("'{ns}.{t}' ");
        let rest = report.strip_prefix(&head).ok_or_else(|| format!("no axiom report for `{t}` (got `{report}`)"))?;
        if rest == "does not depend on any axioms" {
            continue;
        }
        let list = rest.strip_prefix("depends on axioms: [").and_then(|l| l.strip_suffix(']'));
        let list = list.ok_or_else(|| format!("malformed axiom report for `{t}`: `{report}`"))?;
        for a in list.split(',').map(str::trim) {
            if a.is_empty() || a.contains(char::is_whitespace) {
                return Err(format!("malformed axiom report for `{t}`: `{report}`"));
            }
            used.insert(a.to_string());
        }
    }
    Ok(used)
}

/// Laws `--entry` leaves out of the extraction (all of them are kept without entries).
pub(crate) fn lean_skipped_laws(module: &Module, entries: &[String]) -> Vec<String> {
    if entries.is_empty() {
        return Vec::new();
    }
    let laws = module.items.iter().filter_map(|i| if let Item::Law(l) = i { Some(l) } else { None });
    let kept = |l: &sal_core::ast::LawDecl| entries.iter().any(|e| *e == l.name || *e == qualify(&l.namespace, &l.name));
    laws.filter(|l| !kept(l)).map(|l| qualify(&l.namespace, &l.name)).collect()
}

/// Runs `lean` on `file`; returns the elapsed milliseconds and the axioms used.
// @sace-calls lean_axioms_used
fn lean_prove(file: &Path, ns: &str, marker: &str, emitted: &LeanEmitted, mode: LeanProveMode) -> Result<(u128, BTreeSet<String>), String> {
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
    let used = lean_axioms_used(&String::from_utf8_lossy(&run.stdout), marker, ns, &emitted.theorems)?;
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

// @sace-calls lean_namespace
// @sace-calls lean_axiom_marker
// @sace-calls lean_prove
/// Extracts `module` (tree-shaken to `entries`) to Lean and kernel-checks every obligation
/// (`sal prove --lean`): the theorems proved (relative to the namespace) and the elapsed ms.
/// All or nothing: one failing theorem makes `lean` reject the file.
pub(crate) fn lean_kernel_theorems(module: &Module, input: &str, entries: &[String]) -> Result<(Vec<String>, u128), String> {
    let ns = lean_namespace(input);
    let marker = lean_axiom_marker();
    let opts = LeanEmitOptions { namespace: ns.clone(), source: input.to_string(), allow_unproved: false, axiom_check: true, axiom_marker: marker.clone() };
    let roots: Vec<&str> = entries.iter().map(String::as_str).collect();
    let emitted = emit_lean_from_module(module, (!roots.is_empty()).then_some(roots.as_slice()), &opts).map_err(|e| e.to_string())?;
    let scratch = std::env::temp_dir().join(format!("sal-prove-lean-{}", std::process::id()));
    let file = scratch.join(format!("{ns}.lean"));
    std::fs::create_dir_all(&scratch).and_then(|()| std::fs::write(&file, &emitted.source)).map_err(|e| format!("cannot write {}: {e}", file.display()))?;
    let result = lean_prove(&file, &ns, &marker, &emitted, LeanProveMode::Kernel);
    let _ = std::fs::remove_dir_all(&scratch);
    result.map(|(ms, _)| (emitted.theorems, ms))
}

/// `sal emit lean ...` (arguments after `lean`).
// @sace-calls lean_axiom_marker
// @sace-calls lean_prove
// @sace-calls lean_skipped_laws
pub(crate) fn cmd_emit_lean(args: &[String]) -> ExitCode {
    let Ok(req) = lean_flags(args) else { return ExitCode::FAILURE };
    let Ok((module, _)) = load_and_check(&req.input) else { return ExitCode::FAILURE };
    let ns = lean_namespace(&req.input);
    let marker = lean_axiom_marker();
    let opts = LeanEmitOptions {
        namespace: ns.clone(),
        source: req.input.clone(),
        allow_unproved: req.allow_unproved,
        axiom_check: req.prove != LeanProveMode::Off,
        axiom_marker: marker.clone(),
    };
    let skipped = lean_skipped_laws(&module, &req.entries);
    if !skipped.is_empty() {
        eprintln!("note: skipped {} law(s) not named by --entry (not extracted or proved): {}", skipped.len(), skipped.join(", "));
    }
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
    let result = lean_prove(&file, &ns, &marker, &emitted, req.prove);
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
