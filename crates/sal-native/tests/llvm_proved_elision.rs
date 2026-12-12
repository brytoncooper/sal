//! Certified contract elision in the LLVM backend: with valid proved facts the `ensures`
//! `TRAP_CONTRACT` branch disappears from the IR; stale facts (any `FIR` change to the
//! function or a callee), exported `requires`, unproved call sites and SMT-only facts without
//! `--elide=smt` keep every check. The elided build still computes the same results.

mod common;

use common::check_sal;
use sal_core::ast::Module;
use sal_mir::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};
use sal_mir::fir::{FirModule, SiteKind, lower_module_to_fir};
use sal_native::llvm::elide::elide_proved_contracts;
use sal_native::llvm::find_clang;
use sal_native::{LlvmBuildOptions, compile_module_llvm_object, compile_module_native};

const SRC: &str = "function clampSmall(x: Int) returns Int\n  ensures result <= 999 and result >= -999\n  if x > 999\n    return 999\n  end\n  if x < -999\n    return -999\n  end\n  return x\nend\n\
function half(x: Int) returns Int\n  requires x >= 0\n  return x / 2\nend\n\
function callHalf(x: Int) returns Int\n  if x < 0\n    return 0\n  end\n  return half(clampSmall(x))\nend\n";

/// The `ensures` / `requires` trap branches in emitted LLVM IR.
const CONTRACT_TRAP: &str = "call void @.sal.trap(i32 4)";

fn fir_of(module: &Module) -> FirModule {
    lower_module_to_fir(module, None).expect("fir")
}

/// Facts claiming every site of every function proved at `trust` (except `drop`).
fn facts(module: &Module, trust: FactTrust, drop: &dyn Fn(&str, SiteKind) -> bool) -> ProvedFacts {
    let fir = fir_of(module);
    let mut out = ProvedFacts::default();
    for f in &fir.functions {
        let elide_sites = f.sites.iter().filter(|s| !drop(&f.name, s.kind)).map(|s| (s.id, trust)).collect();
        out.functions.insert(f.name.clone(), FnFacts { fir_hash: fir_fn_hash(&fir, f), elide_sites });
    }
    out
}

fn none(_: &str, _: SiteKind) -> bool {
    false
}

/// `CONTRACT_TRAP` count in the IR of `module` built with `facts` for `entries`.
fn traps(module: &Module, facts: Option<ProvedFacts>, entries: Option<&[&str]>, elide_smt: bool) -> usize {
    let options = LlvmBuildOptions { entries: entries.map(|e| e.iter().map(|s| (*s).to_string()).collect()), proved_facts: facts, elide_smt, ..LlvmBuildOptions::default() };
    let art = compile_module_llvm_object(module, &options).unwrap_or_else(|e| panic!("LLVM: {e}"));
    art.ir.matches(CONTRACT_TRAP).count()
}

#[test]
fn certified_ensures_branch_is_dropped() {
    let module = check_sal(SRC);
    let (_, report) = elide_proved_contracts(&module, &facts(&module, FactTrust::Certified, &none), None, false);
    assert_eq!(report.elided, vec!["clampSmall ensures 0"], "exported `requires` stay: {report:?}");
    if find_clang().is_none() {
        eprintln!("skipping LLVM IR checks: no clang found");
        return;
    }
    let before = traps(&module, None, None, false);
    let after = traps(&module, Some(facts(&module, FactTrust::Certified, &none)), None, false);
    println!("contract trap branches: {before} before, {after} after certified elision");
    assert!(before >= 2 && after == before - 1, "ensures branch dropped ({before} -> {after})");
}

#[test]
fn stale_facts_fail_closed() {
    let module = check_sal(SRC);
    let old = facts(&module, FactTrust::Certified, &none);
    let edited = check_sal(&SRC.replace("    return 999\n", "    return 1000\n"));
    let (_, report) = elide_proved_contracts(&edited, &old, None, false);
    assert!(report.elided.is_empty(), "{report:?}");
    assert!(report.notes.iter().any(|n| n.contains("clampSmall") && n.contains("hash mismatch")), "{report:?}");
    assert!(report.notes.iter().any(|n| n.contains("callHalf")), "a callee edit makes its callers' facts stale too: {report:?}");
    let mut forged = old.clone();
    if let Some(f) = forged.functions.get_mut("clampSmall") {
        f.fir_hash[0] ^= 1;
    }
    assert!(elide_proved_contracts(&module, &forged, None, false).1.elided.is_empty(), "a flipped hash bit elides nothing");
    if find_clang().is_some() {
        assert_eq!(traps(&edited, Some(old), None, false), traps(&edited, None, None, false));
    }
}

#[test]
fn requires_elided_only_for_internal_functions_with_proved_callers() {
    let module = check_sal(SRC);
    let all = facts(&module, FactTrust::Certified, &none);
    let entry: &[&str] = &["callHalf"];
    let (_, exported) = elide_proved_contracts(&module, &all, None, false);
    assert!(!exported.elided.iter().any(|e| e.contains("requires")), "exported: {exported:?}");
    let (_, internal) = elide_proved_contracts(&module, &all, Some(entry), false);
    assert!(internal.elided.contains(&"half requires 0".to_string()), "{internal:?}");
    let unproved_call = facts(&module, FactTrust::Certified, &|f, k| f == "callHalf" && k == SiteKind::Requires);
    let (_, kept) = elide_proved_contracts(&module, &unproved_call, Some(entry), false);
    assert!(!kept.elided.iter().any(|e| e.contains("requires")), "an unproved call site keeps the check: {kept:?}");
    if find_clang().is_some() {
        assert!(traps(&module, Some(all), Some(entry), false) < traps(&module, Some(unproved_call), Some(entry), false));
    }
}

#[test]
fn smt_facts_need_explicit_opt_in() {
    let module = check_sal(SRC);
    let smt = facts(&module, FactTrust::SmtChecked, &none);
    assert!(elide_proved_contracts(&module, &smt, None, false).1.elided.is_empty());
    assert_eq!(elide_proved_contracts(&module, &smt, None, true).1.elided, vec!["clampSmall ensures 0"]);
}

#[test]
fn elided_module_computes_the_same_results() {
    let module = check_sal(SRC);
    let (elided, _) = elide_proved_contracts(&module, &facts(&module, FactTrust::Certified, &none), Some(&["callHalf"]), false);
    let (a, b) = (compile_module_native(&module).expect("jit"), compile_module_native(&elided).expect("jit"));
    for x in [-5000, -1, 0, 7, 998, 999, 1000, 123_456] {
        assert_eq!(a.call_i64("callHalf", &[x]).expect("run"), b.call_i64("callHalf", &[x]).expect("run"), "x = {x}");
    }
}

#[test]
fn facts_text_round_trips_and_rejects_garbage() {
    let module = check_sal(SRC);
    let f = facts(&module, FactTrust::SmtChecked, &|name, _| name == "half");
    assert_eq!(ProvedFacts::parse(&f.to_text()), Ok(f.clone()));
    assert!(ProvedFacts::parse("sal-proved-facts/0\n").is_err());
    assert!(ProvedFacts::parse(&f.to_text().replace("site 0 smt", "site 0 maybe")).is_err());
    assert!(ProvedFacts::parse("sal-proved-facts/1\nsite 1 certified\n").is_err(), "a site outside a function");
}

/// Red-team #3 P0: a top-level `sal_ns_withdraw` (native symbol `sal_ns_15sal_ns_withdraw`) and
/// a namespaced `bank::withdraw` (`sal_ns_4bank8withdraw`), both exported `requires` checks.
const ENTRY_SRC: &str = "function sal_ns_withdraw(balance: Int, amount: Int) returns Int\n  requires amount >= 0 and amount <= balance\n  return balance - amount\nend\n\
namespace bank\n  public function withdraw(balance: Int, amount: Int) returns Int\n    requires amount >= 0 and amount <= balance\n    ensures result >= 0\n    return balance - amount\n  end\nend\n";

#[test]
fn every_entry_spelling_keeps_the_exported_requires() {
    let module = check_sal(ENTRY_SRC);
    let all = facts(&module, FactTrust::Certified, &none);
    let cases = [("sal_ns_withdraw", "sal_ns_withdraw"), ("sal_ns_15sal_ns_withdraw", "sal_ns_withdraw"), ("bank::withdraw", "bank::withdraw"), ("sal_ns_4bank8withdraw", "bank::withdraw")];
    for (entry, func) in cases {
        let (elided, report) = elide_proved_contracts(&module, &all, Some(&[entry]), false);
        assert!(!report.elided.contains(&format!("{func} requires 0")), "`--entry {entry}` exports `{func}`: {report:?}");
        let jit = compile_module_native(&elided).expect("jit");
        assert!(jit.call_i64(func, &[5, 1_000_000]).is_err(), "`--entry {entry}`: withdraw(5, 1000000) must trap, not return -999995");
        if find_clang().is_some() {
            assert!(traps(&module, Some(all.clone()), Some(&[entry]), false) >= 1, "`--entry {entry}`: the requires trap stays in the IR");
        }
    }
    let (_, unknown) = elide_proved_contracts(&module, &all, Some(&["sal_ns_9nowhere"]), false);
    assert!(unknown.elided.is_empty(), "an entry naming no function elides nothing: {unknown:?}");
}
