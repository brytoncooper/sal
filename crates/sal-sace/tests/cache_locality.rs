use sace_engine::LanguageAdapter;
use sace_model::{Snapshot, SymbolId};
use sal_sace::{
    CacheStats, ContentKey, SalAdapter, SalValidationCache, ScopedValidationReport, plan_work_set,
};
use std::collections::{BTreeMap, BTreeSet};

const LEAF_ID: &str = "sal:value:leaf";
const HELPER_ID: &str = "sal:value:helper";
const ENTRY_ID: &str = "sal:value:entry";

const LEAF_V1: &str = r#"function leaf(x: Int) returns Int
  effects none
do
  return x + 1
end
"#;

const LEAF_V2_BODY_ONLY: &str = r#"function leaf(x: Int) returns Int
  effects none
do
  return x + 42
end
"#;

const LEAF_BAD_BODY: &str = r#"function leaf(x: Int) returns Int
  effects none
do
  return x > 0
end
"#;

const LEAF_BREAKING_CONTRACT: &str = r#"function leaf(x: Int) returns Bool
  effects none
do
  return x > 0
end
"#;

const HELPER_SRC: &str = r#"function helper(x: Int) returns Int
  effects none
do
  return leaf(x) + 10
end
"#;

const ENTRY_SRC: &str = r#"function entry(x: Int) returns Int
  effects none
do
  return helper(x) * 2
end
"#;

fn id_set(ids: &[&str]) -> BTreeSet<SymbolId> {
    ids.iter().map(|s| (*s).to_string()).collect()
}

fn chain_snapshot(leaf: &str, helper: &str, entry: &str) -> Snapshot {
    let combined = format!("{leaf}\n{helper}\n{entry}");
    SalAdapter::import_source("chain.sal", &combined).expect("import valid chain snapshot")
}

fn apply_symbol_edit(base: &Snapshot, symbol_id: &str, new_body: &str) -> Snapshot {
    let adapter = SalAdapter::new();
    let mut next = base.clone();
    {
        let sv = next
            .symbols
            .get_mut(symbol_id)
            .expect("target symbol exists");
        sv.body = new_body.to_string();
    }
    let updated_view = next.symbols[symbol_id].clone();
    let (refs, contract) = adapter
        .analyze_symbol(&next, &updated_view)
        .expect("analyze edited symbol");
    let sv = next
        .symbols
        .get_mut(symbol_id)
        .expect("target symbol exists");
    sv.refs = refs;
    sv.contract = contract;
    sv.rehash();
    next
}

fn assert_send_sync<T: Send + Sync>() {}

#[test]
fn adapter_and_cache_thread_safety_and_clear() {
    assert_eq!(std::mem::size_of::<SalAdapter>(), 0);
    assert_send_sync::<SalAdapter>();
    assert_send_sync::<SalValidationCache>();

    let snap = chain_snapshot(LEAF_V1, HELPER_SRC, ENTRY_SRC);
    let all = id_set(&[LEAF_ID, HELPER_ID, ENTRY_ID]);
    let mut cache = SalValidationCache::new();

    let first = cache
        .validate_scoped_cached(&snap, &all)
        .expect("initial validation passes");
    assert_eq!(
        first,
        ScopedValidationReport {
            checked_count: 3,
            cache_hits: 0,
            cache_misses: 3,
        }
    );
    assert_eq!(
        cache.stats(),
        CacheStats {
            hits: 0,
            misses: 3,
            entries: 3,
        }
    );

    cache.clear();
    assert_eq!(cache.stats(), CacheStats::default());

    let after_clear = cache
        .validate_scoped_cached(&snap, &all)
        .expect("re-validation after clear passes");
    assert_eq!(after_clear.cache_hits, 0);
    assert_eq!(after_clear.cache_misses, 3);
}

#[test]
fn body_only_edit_o1_locality_and_untouched_callers() {
    let snap_v1 = chain_snapshot(LEAF_V1, HELPER_SRC, ENTRY_SRC);
    let all = id_set(&[LEAF_ID, HELPER_ID, ENTRY_ID]);
    let mut cache = SalValidationCache::new();

    let cold = cache
        .validate_scoped_cached(&snap_v1, &all)
        .expect("initial v1 valid");
    assert_eq!(cold.cache_misses, 3);
    assert_eq!(cold.cache_hits, 0);

    let snap_v2 = apply_symbol_edit(&snap_v1, LEAF_ID, LEAF_V2_BODY_ONLY);
    let edited = id_set(&[LEAF_ID]);
    let work_set = plan_work_set(&snap_v1, &snap_v2, &edited);

    // O(1) body-edit locality: only `leaf` is planned; `helper` and `entry` are untouched.
    assert_eq!(work_set, id_set(&[LEAF_ID]));

    let inc = cache
        .validate_scoped_cached(&snap_v2, &work_set)
        .expect("body edit validates");
    assert_eq!(
        inc,
        ScopedValidationReport {
            checked_count: 1,
            cache_hits: 0,
            cache_misses: 1,
        }
    );

    // Re-checking all 3 symbols on v2 must get 100% cache hits because helper & entry keys never changed.
    let full_v2 = cache
        .validate_scoped_cached(&snap_v2, &all)
        .expect("all symbols remain cached on v2");
    assert_eq!(
        full_v2,
        ScopedValidationReport {
            checked_count: 3,
            cache_hits: 3,
            cache_misses: 0,
        }
    );
}

#[test]
fn cache_hit_zero_rework_on_revert() {
    let snap_v1 = chain_snapshot(LEAF_V1, HELPER_SRC, ENTRY_SRC);
    let all = id_set(&[LEAF_ID, HELPER_ID, ENTRY_ID]);
    let mut cache = SalValidationCache::new();

    cache
        .validate_scoped_cached(&snap_v1, &all)
        .expect("warm cache on v1");

    // v1 -> v2 (1 miss)
    let snap_v2 = apply_symbol_edit(&snap_v1, LEAF_ID, LEAF_V2_BODY_ONLY);
    let edited = id_set(&[LEAF_ID]);
    let ws_v2 = plan_work_set(&snap_v1, &snap_v2, &edited);
    assert_eq!(ws_v2, id_set(&[LEAF_ID]));
    let rep_v2 = cache
        .validate_scoped_cached(&snap_v2, &ws_v2)
        .expect("v2 valid");
    assert_eq!(rep_v2.cache_misses, 1);
    assert_eq!(rep_v2.cache_hits, 0);

    // v2 -> v1 revert (100% cache hit, 0 misses!)
    let original_leaf_body = snap_v1.symbols[LEAF_ID].body.clone();
    let snap_v1_reverted = apply_symbol_edit(&snap_v2, LEAF_ID, &original_leaf_body);
    let ws_revert = plan_work_set(&snap_v2, &snap_v1_reverted, &edited);
    assert_eq!(ws_revert, id_set(&[LEAF_ID]));
    let rep_revert = cache
        .validate_scoped_cached(&snap_v1_reverted, &ws_revert)
        .expect("revert hits cache");
    assert_eq!(
        rep_revert,
        ScopedValidationReport {
            checked_count: 1,
            cache_hits: 1,
            cache_misses: 0,
        }
    );
    assert_eq!(
        cache.stats(),
        CacheStats {
            hits: 1,
            misses: 4,
            entries: 4,
        }
    );
}

#[test]
fn contract_breaking_edit_exact_impact_and_cached_rejection() {
    let snap_v1 = chain_snapshot(LEAF_V1, HELPER_SRC, ENTRY_SRC);
    let all = id_set(&[LEAF_ID, HELPER_ID, ENTRY_ID]);
    let mut cache = SalValidationCache::new();

    cache
        .validate_scoped_cached(&snap_v1, &all)
        .expect("warm cache on v1");

    // Change `leaf` return type from `Int` to `Bool`: breaks `helper`, leaves `entry` out of work_set.
    let snap_broken = apply_symbol_edit(&snap_v1, LEAF_ID, LEAF_BREAKING_CONTRACT);
    let edited = id_set(&[LEAF_ID]);
    let work_set = plan_work_set(&snap_v1, &snap_broken, &edited);
    assert_eq!(work_set, id_set(&[LEAF_ID, HELPER_ID]));
    assert!(!work_set.contains(ENTRY_ID));

    let first_err = cache
        .validate_scoped_cached(&snap_broken, &work_set)
        .expect_err("contract mismatch in helper must be rejected");
    assert!(
        first_err.iter().any(|d| d.symbol_id == HELPER_ID),
        "expected diagnostic on helper, got: {first_err:?}"
    );
    let stats_after_first = cache.stats();
    assert_eq!(stats_after_first.misses, 5);
    assert_eq!(stats_after_first.hits, 0);

    // Re-running validation on the same broken snapshot hits cached pass for `leaf` AND cached rejection for `helper`!
    let second_err = cache
        .validate_scoped_cached(&snap_broken, &work_set)
        .expect_err("cached rejection must be replayed");
    assert_eq!(second_err.len(), first_err.len());
    assert_eq!(second_err[0].symbol_id, first_err[0].symbol_id);
    assert_eq!(second_err[0].message, first_err[0].message);

    let stats_after_second = cache.stats();
    assert_eq!(stats_after_second.misses, stats_after_first.misses);
    assert_eq!(stats_after_second.hits, stats_after_first.hits + 2);

    // Deletion of `leaf` also pulls direct caller `helper` into work_set and rejects `helper`.
    let mut snap_deleted = snap_v1.clone();
    snap_deleted
        .symbols
        .get_mut(LEAF_ID)
        .expect("leaf exists")
        .alive = false;
    let ws_deleted = plan_work_set(&snap_v1, &snap_deleted, &edited);
    assert_eq!(ws_deleted, id_set(&[LEAF_ID, HELPER_ID]));
    let del_err = cache
        .validate_scoped_cached(&snap_deleted, &ws_deleted)
        .expect_err("deleting leaf must fail helper validation");
    assert!(del_err.iter().any(|d| d.symbol_id == HELPER_ID));
}

#[test]
fn incremental_cached_matches_cold_full_validation() {
    let adapter = SalAdapter::new();
    let all = id_set(&[LEAF_ID, HELPER_ID, ENTRY_ID]);
    let edited_leaf = id_set(&[LEAF_ID]);

    let s0 = chain_snapshot(LEAF_V1, HELPER_SRC, ENTRY_SRC);
    let s1 = apply_symbol_edit(&s0, LEAF_ID, LEAF_V2_BODY_ONLY);
    let s2 = apply_symbol_edit(&s1, LEAF_ID, LEAF_BAD_BODY);
    let s3 = apply_symbol_edit(&s2, LEAF_ID, LEAF_V1);
    let s4 = apply_symbol_edit(&s3, LEAF_ID, LEAF_BREAKING_CONTRACT);

    let mut cache = SalValidationCache::new();
    let initial_inc = cache.validate_scoped_cached(&s0, &all);
    let initial_cold = adapter.validate_scoped(&s0, &all);
    assert_eq!(initial_inc.is_ok(), initial_cold.is_ok());

    // Transitions from valid snapshots: incremental work_set validation == cold full validation.
    for (prev, next) in [(&s0, &s1), (&s1, &s2), (&s3, &s4)] {
        let ws = plan_work_set(prev, next, &edited_leaf);
        let inc_res = cache.validate_scoped_cached(next, &ws);
        let cold_res = adapter.validate_scoped(next, &all);
        assert_eq!(inc_res.is_ok(), cold_res.is_ok());
    }

    // Even from an invalid state (`s2 -> s3` fix), incremental + full cached agree with cold full.
    let ws_fix = plan_work_set(&s2, &s3, &edited_leaf);
    assert_eq!(
        cache.validate_scoped_cached(&s3, &ws_fix).is_ok(),
        adapter.validate_scoped(&s3, &all).is_ok()
    );
    for snap in [&s0, &s1, &s2, &s3, &s4] {
        assert_eq!(
            cache.validate_scoped_cached(snap, &all).is_ok(),
            adapter.validate_scoped(snap, &all).is_ok()
        );
    }
}

#[test]
fn content_keys_and_validation_are_order_independent() {
    let forward = chain_snapshot(LEAF_V1, HELPER_SRC, ENTRY_SRC);
    let reversed_src = format!("{ENTRY_SRC}\n{HELPER_SRC}\n{LEAF_V1}");
    let reversed = SalAdapter::import_source("chain.sal", &reversed_src).expect("import reversed");

    let mut multi_files = BTreeMap::new();
    multi_files.insert("z_entry.sal".to_string(), ENTRY_SRC.to_string());
    multi_files.insert("m_helper.sal".to_string(), HELPER_SRC.to_string());
    multi_files.insert("a_leaf.sal".to_string(), LEAF_V1.to_string());
    let multi_snap = SalAdapter::import_map(&multi_files).expect("import multi-file");

    let mut cache = SalValidationCache::new();
    let all = id_set(&[LEAF_ID, HELPER_ID, ENTRY_ID]);

    for sym_id in &all {
        let k_fwd: ContentKey = cache
            .compute_key(&forward, sym_id)
            .expect("forward key exists");
        let k_rev: ContentKey = cache
            .compute_key(&reversed, sym_id)
            .expect("reversed key exists");
        let k_multi: ContentKey = cache
            .compute_key(&multi_snap, sym_id)
            .expect("multi-file key exists");
        assert_eq!(k_fwd, k_rev);
        assert_eq!(k_fwd, k_multi);
    }

    // Warm cache with forward import; reversed and multi-file snapshots must get 100% hits!
    let rep_fwd = cache
        .validate_scoped_cached(&forward, &all)
        .expect("forward validates");
    assert_eq!(rep_fwd.cache_misses, 3);
    assert_eq!(rep_fwd.cache_hits, 0);

    let rep_rev = cache
        .validate_scoped_cached(&reversed, &all)
        .expect("reversed validates from cache");
    assert_eq!(rep_rev.cache_misses, 0);
    assert_eq!(rep_rev.cache_hits, 3);

    let rep_multi = cache
        .validate_scoped_cached(&multi_snap, &all)
        .expect("multi-file validates from cache");
    assert_eq!(rep_multi.cache_misses, 0);
    assert_eq!(rep_multi.cache_hits, 3);
}
