//! Namespaced SAL symbols keep their qualified identity and visibility in SACE.

use sace_engine::LanguageAdapter;
use sal_sace::SalAdapter;
use std::collections::BTreeSet;

const SRC: &str = "namespace bank\n  record Account\n    balance: Int\n  end\n  private function fee(a: Account) returns Int\n    return a.balance / 100\n  end\n  function open(balance: Int) returns Account\n    return Account(balance: balance - fee(Account(balance: balance)))\n  end\nend\nfunction fee(x: Int) returns Int\n  return x\nend\nfunction demo() returns Int\n  return bank::open(500).balance + fee(1)\nend\n";

#[test]
fn qualified_symbol_ids_visibility_and_edges() {
    let adapter = SalAdapter::new();
    let snap = adapter.parse_in_memory("bank.sal", SRC).expect("import");
    let ids: BTreeSet<String> = snap.symbols.keys().cloned().collect();
    for id in ["sal:type:bank::Account", "sal:value:bank::fee", "sal:value:bank::open", "sal:value:fee", "sal:value:demo"] {
        assert!(ids.contains(id), "missing {id} in {ids:?}");
    }
    let private_fee = &snap.symbols["sal:value:bank::fee"];
    assert_eq!(private_fee.visibility, "private");
    assert_eq!(private_fee.display_name, "bank::fee");
    assert!(private_fee.contract.surface.starts_with("private namespace bank"), "{}", private_fee.contract.surface);
    assert_eq!(snap.symbols["sal:value:bank::open"].visibility, "pub");
    // Unqualified `fee` inside `bank` binds to `bank::fee`; at top level to the global `fee`.
    let open_refs: BTreeSet<&str> = snap.symbols["sal:value:bank::open"].refs.iter().map(|e| e.to.as_str()).collect();
    assert!(open_refs.contains("sal:value:bank::fee") && open_refs.contains("sal:type:bank::Account"), "{open_refs:?}");
    let demo_refs: BTreeSet<&str> = snap.symbols["sal:value:demo"].refs.iter().map(|e| e.to.as_str()).collect();
    assert!(demo_refs.contains("sal:value:bank::open") && demo_refs.contains("sal:value:fee"), "{demo_refs:?}");
    adapter.validate_scoped(&snap, &ids).expect("namespaced symbols validate");
    // Scoped validation of a single symbol pulls in its namespaced dependencies.
    adapter
        .validate_scoped(&snap, &BTreeSet::from(["sal:value:bank::open".to_string()]))
        .expect("bank::open validates with only its dependencies");
}

#[test]
fn scoped_validation_rejects_private_access_from_outside() {
    let adapter = SalAdapter::new();
    let src = SRC.replace("return bank::open(500).balance + fee(1)", "return bank::fee(bank::open(500))");
    let snap = adapter.parse_in_memory("bank.sal", &src).expect("import");
    let err = adapter
        .validate_scoped(&snap, &BTreeSet::from(["sal:value:demo".to_string()]))
        .expect_err("private access is rejected");
    assert!(err.iter().any(|d| d.symbol_id == "sal:value:demo" && d.message.contains("`bank::fee` is private to namespace `bank`")), "{err:?}");
}
