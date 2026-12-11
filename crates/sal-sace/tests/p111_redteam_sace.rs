//! Regression tests for red-team P1-6 (rename across `private`/`public`/`namespace`/`test`
//! headers and `::` paths) and P1-7 (choice-variant references index and pull in the
//! owning choice during scoped validation).

use sace_engine::LanguageAdapter;
use sal_core::{SymbolRefKind, extract_refs, parse_item};
use sal_sace::SalAdapter;
use std::collections::BTreeSet;

fn rename(body: &str, old: &str, new: &str, is_definition: bool) -> (String, usize) {
    SalAdapter::new()
        .rename_symbol_body("sal", body, old, new, is_definition)
        .unwrap_or_else(|e| panic!("rename failed: {e}\n{body}"))
}

#[test]
fn p1_6_rename_sees_through_visibility_prefixes_and_namespace_headers() {
    let private_fn = "private function fee(a: Account) returns Account\n  return Account(balance: a.balance)\nend\n";
    let (out, n) = rename(private_fn, "Account", "Ledger", false);
    assert_eq!(n, 3, "{out}");
    assert!(out.contains("private function fee(a: Ledger) returns Ledger") && out.contains("return Ledger(balance:"), "{out}");
    let public_fn = "public function open(x: Int) returns Account\n  return Account(balance: x)\nend\n";
    assert_eq!(rename(public_fn, "Account", "Ledger", false).1, 2);

    // Inside `namespace bank`, the unqualified `Account` is `bank::Account`.
    let namespaced = "namespace bank\nprivate function fee(a: Account) returns Int\n  return a.balance / 100\nend\n";
    let (out, n) = rename(namespaced, "bank::Account", "bank::Ledger", false);
    assert_eq!(n, 1, "{out}");
    assert!(out.starts_with("namespace bank\nprivate function fee(a: Ledger) returns Int"), "{out}");
    // Namespace segments are never symbol references.
    assert_eq!(rename(namespaced, "bank", "vault", false).1, 0);
    // A different namespace's short name is left alone.
    assert_eq!(rename(namespaced, "other::Account", "other::Ledger", false).1, 0);

    let record = "namespace bank\nrecord Account\n  balance: Int\nend\n";
    let (out, n) = rename(record, "bank::Account", "bank::Ledger", true);
    assert_eq!((out.as_str(), n), ("namespace bank\nrecord Ledger\n  balance: Int\nend\n", 1));

    let test_item = "test \"Account works\"\n  let a: Account = Account(balance: 1)\n  assertEq(a.balance, 1)\nend\n";
    let (out, n) = rename(test_item, "Account", "Ledger", false);
    assert_eq!(n, 2, "{out}");
    assert!(out.starts_with("test \"Account works\"\n  let a: Ledger = Ledger(balance: 1)"), "{out}");
}

#[test]
fn p1_6_rename_matches_whole_qualified_paths() {
    let caller = "namespace bank.audit\nfunction check(a: bank::Account) returns bank::Account\n  let b = bank::open(500)\n  return bank::Account(balance: 1)\nend\n";
    let (out, n) = rename(caller, "bank::Account", "bank::Ledger", false);
    assert_eq!(n, 3, "{out}");
    assert!(out.contains("check(a: bank::Ledger) returns bank::Ledger") && out.contains("return bank::Ledger(balance: 1)"), "{out}");
    let (out, n) = rename(caller, "bank::open", "bank::launch", false);
    assert_eq!(n, 1, "{out}");
    assert!(out.contains("let b = bank::launch(500)"), "{out}");
    // A short name never matches the last segment of someone else's path.
    assert_eq!(rename(caller, "open", "launch", false).1, 0);
    assert_eq!(rename(caller, "Account", "Ledger", false).1, 0);
    let unit_wrap = "function f(x: Int) returns money::Cents\n  return x money::Cents\nend\n";
    let (out, n) = rename(unit_wrap, "money::Cents", "money::Micros", false);
    assert_eq!(n, 2, "{out}");
    assert!(out.contains("return x money::Micros"), "{out}");
}

const PAINT: &str = "namespace paint\n  choice Color\n    Red\n    Green(level: Int)\n  end\nend\n\
function pick() returns Int\n  let x = paint::Red\n  return match x\n    case paint::Red\n      1\n    case paint::Green(level)\n      level\n  end\nend\n";

#[test]
fn p1_7_variant_references_depend_on_their_choice() {
    let adapter = SalAdapter::new();
    let snap = adapter.parse_in_memory("paint.sal", PAINT).expect("import");
    let pick = &snap.symbols["sal:value:pick"];
    let refs: BTreeSet<&str> = pick.refs.iter().map(|e| e.to.as_str()).collect();
    assert!(refs.contains("sal:type:paint::Color"), "{refs:?}");
    // Only the variants name the choice, yet scoped validation pulls it in.
    adapter
        .validate_scoped(&snap, &BTreeSet::from(["sal:value:pick".to_string()]))
        .expect("pick validates with only its dependencies");
    // Re-analysis of an edited symbol resolves variant edges the same way.
    let (edges, _) = adapter.analyze_symbol(&snap, pick).expect("analyze");
    assert!(edges.iter().any(|e| e.to == "sal:type:paint::Color"), "{edges:?}");
    // Patterns and qualified variant values are type references; locals and built-ins are not.
    let item = parse_item(&pick.body).expect("parse");
    let names: BTreeSet<String> = extract_refs(&item).into_iter().filter(|r| r.kind == SymbolRefKind::TypeRef).map(|r| r.name).collect();
    assert!(names.contains("paint::Red") && names.contains("paint::Green"), "{names:?}");
    assert!(!names.contains("x") && !names.contains("level"), "{names:?}");
}

#[test]
fn p1_7_unqualified_variants_inside_their_namespace_resolve_too() {
    let src = "namespace paint\n  choice Color\n    Red\n    Green\n  end\n  function first() returns Int\n    let c = Red\n    return match c\n      case Red\n        1\n      case Green\n        2\n    end\n  end\nend\n";
    let adapter = SalAdapter::new();
    let snap = adapter.parse_in_memory("paint.sal", src).expect("import");
    let refs: BTreeSet<&str> = snap.symbols["sal:value:paint::first"].refs.iter().map(|e| e.to.as_str()).collect();
    assert!(refs.contains("sal:type:paint::Color"), "{refs:?}");
    adapter
        .validate_scoped(&snap, &BTreeSet::from(["sal:value:paint::first".to_string()]))
        .expect("paint::first validates with only its dependencies");
}
