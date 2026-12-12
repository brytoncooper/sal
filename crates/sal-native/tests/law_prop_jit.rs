//! JIT law harnesses (`compile_law_harnesses_native`): the word layout of every generatable
//! shape decodes exactly, `requires` discards, each false `ensures` clause is reported by index,
//! and traps inside a law come back with their exact `TRAP_*` code instead of aborting.

use sal_mir::mir::props::{LawHarness, LawHarnessEntry};
use sal_mir::mir::{TRAP_CONTRACT, TRAP_DIV_ZERO, TRAP_OVERFLOW};
use sal_native::jit::{LawCallOutcome, LawHarnessModule, compile_law_harnesses_native};
use sal_native::runtime::{sal_rt_set_arith_error, sal_rt_set_trap, take_trap};

const LAYOUT_SAL: &str = "\
record Rights\n  builtin: UInt16\n  custom: UInt64\nend\n\n\
choice FieldPolicy\n  Open\n  Sensitive\n  Capability(slot: UInt32)\n  Secret\nend\n\n\
record Pair\n  left: Rights\n  right: Rights\nend\n\n\
function slotOf(p: FieldPolicy) returns UInt32\n  return match p\n    case Capability(slot)\n      slot\n    else\n      0\n  end\nend\n\n\
function isSomeTrue(o: Option<Bool>) returns Bool\n  return match o\n    case Some(x)\n      x\n    case None\n      false\n  end\nend\n\n\
function half(n: Int8) returns Int8\n  requires n != 0\n  return 64 / n\nend\n\n\
law layout(r: Rights, p: FieldPolicy, o: Option<Bool>, u: UInt64, i: Int8, flag: Bool)\n\
  ensures r.builtin == 3 and r.custom == 18446744073709551615\n\
  ensures slotOf(p) == 70\n\
  ensures isSomeTrue(o)\n\
  ensures u == 9223372036854775808 and i == -128 and flag\n\
end\n\n\
law guarded(a: Int8, b: Int8)\n  requires b != 0\n  ensures a / b == a / b\nend\n\n\
law unguarded(a: Int8, b: Int8)\n  ensures a / b == a / b\nend\n\n\
law callee(n: Int8)\n  ensures half(n) <= 64\nend\n\n\
law wide(a: Pair, b: Pair, c: Pair)\n  ensures a.left.builtin == a.left.builtin\nend\n";

fn law_compile() -> LawHarnessModule {
    let module = sal_core::parse_module(LAYOUT_SAL).unwrap_or_else(|e| panic!("parse: {e}"));
    sal_core::check_module(&module).unwrap_or_else(|e| panic!("check: {e:?}"));
    compile_law_harnesses_native(&module).unwrap_or_else(|e| panic!("compile: {e}"))
}

fn law_harness<'m>(m: &'m LawHarnessModule, name: &str) -> &'m LawHarness {
    m.harness(name).unwrap_or_else(|| panic!("no harness `{name}` in {:?}", m.entries()))
}

#[test]
fn layout_words_decode_every_shape_exactly() {
    let m = law_compile();
    assert!(m.entries().iter().all(|e| matches!(e, LawHarnessEntry::Ready(_))), "{:?}", m.entries());
    let h = law_harness(&m, "layout");
    assert_eq!(h.words, 2 + 2 + 2 + 1 + 1 + 1, "Rights 2, FieldPolicy tag+1, Option<Bool> tag+1, scalars 1");
    assert_eq!(h.ensures, 4);
    let good = [3, -1, 2, 70, 1, 1, i64::MIN, -128, 1];
    assert_eq!(m.run(h, &good).ok(), Some(LawCallOutcome::Pass));
    let mutate = |at: usize, v: i64| {
        let mut w = good;
        w[at] = v;
        m.run(h, &w).ok()
    };
    assert_eq!(mutate(1, 0), Some(LawCallOutcome::EnsuresFalse(0)));
    assert_eq!(mutate(3, 71), Some(LawCallOutcome::EnsuresFalse(1)));
    assert_eq!(mutate(2, 3), Some(LawCallOutcome::EnsuresFalse(1)), "Secret has no slot");
    assert_eq!(mutate(4, 0), Some(LawCallOutcome::EnsuresFalse(2)), "None");
    assert_eq!(mutate(5, 0), Some(LawCallOutcome::EnsuresFalse(2)), "Some(false)");
    assert_eq!(mutate(6, i64::MAX), Some(LawCallOutcome::EnsuresFalse(3)));
    assert_eq!(mutate(8, 0), Some(LawCallOutcome::EnsuresFalse(3)));
    assert!(m.run(h, &good[..8]).is_err(), "a wrong word count is an error, not a call");
}

#[test]
fn traps_report_exact_codes_and_requires_discards() {
    let m = law_compile();
    let guarded = law_harness(&m, "guarded");
    assert_eq!(m.run(guarded, &[5, 0]).ok(), Some(LawCallOutcome::Discard));
    assert_eq!(m.run(guarded, &[7, 2]).ok(), Some(LawCallOutcome::Pass));
    assert_eq!(m.run(guarded, &[-128, -1]).ok(), Some(LawCallOutcome::Trapped(TRAP_OVERFLOW)));
    let unguarded = law_harness(&m, "unguarded");
    assert_eq!(m.run(unguarded, &[5, 0]).ok(), Some(LawCallOutcome::Trapped(TRAP_DIV_ZERO)));
    assert_eq!(m.run(unguarded, &[5, 1]).ok(), Some(LawCallOutcome::Pass), "a trap never leaks into the next call");
    let callee = law_harness(&m, "callee");
    assert_eq!(m.run(callee, &[0]).ok(), Some(LawCallOutcome::Trapped(TRAP_CONTRACT)));
    assert_eq!(m.run(callee, &[1]).ok(), Some(LawCallOutcome::Pass));
    let wide = law_harness(&m, "wide");
    assert_eq!(wide.words, 12);
    assert_eq!(m.run(wide, &[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).ok(), Some(LawCallOutcome::Pass));
}

#[test]
fn runtime_trap_record_keeps_the_first_code_and_maps_builtin_errors_to_overflow() {
    assert_eq!(take_trap(), None);
    assert_eq!(sal_rt_set_trap(i64::from(TRAP_DIV_ZERO)), 0);
    assert_eq!(sal_rt_set_trap(i64::from(TRAP_CONTRACT)), 0);
    assert_eq!(take_trap(), Some(TRAP_DIV_ZERO), "the first trap wins");
    assert_eq!(take_trap(), None, "taking clears the flag and the code");
    assert_eq!(sal_rt_set_arith_error(), 0);
    assert_eq!(take_trap(), Some(TRAP_OVERFLOW), "a runtime builtin error traps like AOT: overflow");
}
