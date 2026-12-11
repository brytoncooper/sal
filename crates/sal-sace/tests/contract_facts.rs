use sal_core::{
    CapabilityTier, SymbolContract, TargetCompat, TargetId, TargetIncompatibilityReason as Why,
};
use sal_sace::SalAdapter;
use std::collections::BTreeMap;

fn contracts(files: &[(&str, &str)]) -> BTreeMap<String, SymbolContract> {
    let files = files
        .iter()
        .map(|(path, src)| ((*path).to_string(), (*src).to_string()))
        .collect();
    let snapshot = SalAdapter::import_map(&files).expect("import");
    let contracts = SalAdapter::symbol_contracts(&snapshot).expect("contracts");
    // The derived contract hashes exactly like the one SACE stores.
    for (id, contract) in &contracts {
        assert_eq!(contract.hash, snapshot.symbols[id].contract.contract_hash, "{id}");
    }
    contracts
}

#[test]
fn imported_symbols_carry_resource_facts_and_target_compat_across_files() {
    let contracts = contracts(&[
        (
            "money.sal",
            "function addFee(amount: Decimal, fee: Decimal) returns Decimal\n  effects none\ndo\n  return amount + fee\nend\n",
        ),
        (
            "billing.sal",
            "function charge(amount: Decimal) returns Decimal\n  effects none\ndo\n  return addFee(amount, 1.50)\nend\n",
        ),
    ]);
    let charge = &contracts["sal:value:charge"];
    let facts = charge.resource_facts.as_ref().expect("facts");
    assert_eq!(facts.capability_tier, CapabilityTier::Core64);
    assert!(facts.uses_decimal);
    assert!(!facts.may_alloc && !facts.may_suspend && !facts.uses_ffi && !facts.is_recursive);
    assert!(facts.compatible_targets.contains(&TargetId::Rust));
    assert!(!facts.compatible_targets.contains(&TargetId::St));
    assert_eq!(
        charge.target_compat[&TargetId::St],
        TargetCompat::Incompatible(vec![
            Why::UsesDecimal,
            Why::TransitiveCallee("addFee".to_string()),
        ])
    );
    assert_eq!(charge.target_compat[&TargetId::Rust], TargetCompat::Compatible);
    assert!(charge.opt_deps.is_empty());
}

#[test]
fn body_only_edit_changes_resource_facts_but_not_the_contract_hash() {
    let flat = contracts(&[(
        "step.sal",
        "function step(n: Int32) returns Int32\n  effects none\ndo\n  return n\nend\n",
    )]);
    let looping = contracts(&[(
        "step.sal",
        "function step(n: Int32) returns Int32\n  effects none\ndo\n  if n > 0\n    return step(n - 1)\n  end\n  return n\nend\n",
    )]);
    let (flat, looping) = (&flat["sal:value:step"], &looping["sal:value:step"]);
    assert_eq!(flat.hash, looping.hash);
    assert!(!flat.resource_facts.as_ref().expect("facts").is_recursive);
    assert!(looping.resource_facts.as_ref().expect("facts").is_recursive);
}
