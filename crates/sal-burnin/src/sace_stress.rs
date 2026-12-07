//! Large-scale SACE symbol-graph stress engine: O(1) body-edit latency, transitive invalidation, rename.

use crate::rng::Rng;
use crate::shrink::BugRegistry;
use crate::telemetry::Telemetry;
use sace_engine::LanguageAdapter;
use sace_model::{Snapshot, SymbolId};
use sal_core::{check_module, parse_module};
use sal_sace::{SalAdapter, SalValidationCache, plan_work_set};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Instant;

const GROUPS_PER_CONTAINER: usize = 20;
const MAX_LATENCY_WINDOW: usize = 512;

#[derive(Clone)]
pub struct SaceGraph {
    pub num_groups: usize,
    pub base_snapshot: Snapshot,
    pub id_by_name: BTreeMap<String, SymbolId>,
}

fn leaf_body(g: usize, delta: i64) -> String {
    format!(
        "function leaf{g}(x: U{g}) returns R{g}\n  effects none\ndo\n  return R{g}(v: x + ({delta}) U{g})\nend\n"
    )
}

fn record_body(g: usize, broken_tag: Option<u64>) -> String {
    match broken_tag {
        None => format!("record R{g}\n  v: U{g}\nend\n"),
        Some(tag) => format!("record R{g}\n  broken_{tag}: Bool\nend\n"),
    }
}

/// Build an `N`-symbol SAL dependency graph across modular `.sal` containers.
pub fn build_sace_graph(n_symbols: usize) -> Result<SaceGraph, String> {
    let num_groups = (n_symbols / 5).max(1);
    let mut files: BTreeMap<String, String> = BTreeMap::new();
    let mut chunk_idx = 0usize;
    let mut buf = String::new();

    for g in 0..num_groups {
        let _ = writeln!(buf, "unit U{g}: Int\n");
        buf.push_str(&record_body(g, None));
        buf.push('\n');
        buf.push_str(&leaf_body(g, 1));
        let _ = writeln!(
            buf,
            "\nfunction mid{g}(x: U{g}) returns R{g}\n  effects none\ndo\n  return leaf{g}(x)\nend\n\n\
             function top{g}(x: Int) returns Int\n  effects none\ndo\n  let r = mid{g}(x U{g})\n  return r.v as Int\nend\n"
        );
        if (g + 1) % GROUPS_PER_CONTAINER == 0 || g + 1 == num_groups {
            files.insert(format!("pkg_{chunk_idx:04}.sal"), std::mem::take(&mut buf));
            chunk_idx += 1;
        }
    }

    let snap = SalAdapter::import_map(&files)?;
    let mut id_by_name = BTreeMap::new();
    for (id, sv) in snap.live_symbols() {
        id_by_name.insert(sv.display_name.clone(), id.clone());
    }
    Ok(SaceGraph {
        num_groups,
        base_snapshot: snap,
        id_by_name,
    })
}

fn mutate_symbol_in_place(
    adapter: &SalAdapter,
    snap: &mut Snapshot,
    sym_id: &SymbolId,
    new_body: &str,
) -> Result<(), String> {
    {
        let sv = snap
            .symbols
            .get_mut(sym_id)
            .ok_or_else(|| format!("missing symbol `{sym_id}`"))?;
        sv.body = new_body.to_string();
    }
    let view = snap
        .symbols
        .get(sym_id)
        .cloned()
        .ok_or_else(|| format!("missing symbol `{sym_id}`"))?;
    let (refs, contract) = adapter.analyze_symbol(snap, &view)?;
    let sv = snap
        .symbols
        .get_mut(sym_id)
        .ok_or_else(|| format!("missing symbol `{sym_id}`"))?;
    sv.refs = refs;
    sv.contract = contract;
    sv.rehash();
    Ok(())
}

fn sync_one_symbol(dst: &mut Snapshot, src: &Snapshot, sym_id: &SymbolId) {
    if let Some(sv) = src.symbols.get(sym_id) {
        dst.symbols.insert(sym_id.clone(), sv.clone());
    }
}

fn percentile_us(samples: &[u64], pct: usize) -> u64 {
    if samples.is_empty() {
        return 0;
    }
    let mut sorted = samples.to_vec();
    sorted.sort_unstable();
    let idx = ((sorted.len() - 1) * pct) / 100;
    sorted[idx]
}

fn verify_body_edit_locality(
    adapter: &SalAdapter,
    graph: &SaceGraph,
    snap_prev: &mut Snapshot,
    snap_cur: &mut Snapshot,
    cache: &mut SalValidationCache,
    g: usize,
    delta: i64,
) -> Result<u64, (String, String)> {
    let Some(leaf_id) = graph.id_by_name.get(&format!("leaf{g}")) else {
        return Err(("sace_missing_leaf".to_string(), format!("leaf{g} not indexed")));
    };
    let Some(mid_id) = graph.id_by_name.get(&format!("mid{g}")) else {
        return Err(("sace_missing_mid".to_string(), format!("mid{g} not indexed")));
    };
    let warm_set = BTreeSet::from([leaf_id.clone(), mid_id.clone()]);
    if let Err(diags) = cache.validate_scoped_cached(snap_cur, &warm_set) {
        return Err(("sace_warm_failed".to_string(), format!("leaf{g}: {diags:?}")));
    }

    let body_v2 = leaf_body(g, delta);
    let t0 = Instant::now();
    mutate_symbol_in_place(adapter, snap_cur, leaf_id, &body_v2)
        .map_err(|e| ("sace_mutate_leaf".to_string(), e))?;
    let edited = BTreeSet::from([leaf_id.clone()]);
    let work = plan_work_set(snap_prev, snap_cur, &edited);
    let report = cache
        .validate_scoped_cached(snap_cur, &work)
        .map_err(|d| ("sace_body_edit_rejected".to_string(), format!("{d:?}")))?;
    let elapsed_us = u64::try_from(t0.elapsed().as_micros()).unwrap_or(u64::MAX);
    sync_one_symbol(snap_prev, snap_cur, leaf_id);

    if work != edited || report.checked_count != 1 {
        return Err((
            "sace_o1_locality_broken".to_string(),
            format!("work={work:?} expected={edited:?} report={report:?}"),
        ));
    }
    // Untouched caller `mid{g}` must remain a 100% cache hit!
    let mid_check = cache
        .validate_scoped_cached(snap_cur, &BTreeSet::from([mid_id.clone()]))
        .map_err(|d| ("sace_mid_recheck_failed".to_string(), format!("{d:?}")))?;
    if mid_check.cache_hits != 1 || mid_check.cache_misses != 0 {
        return Err((
            "sace_caller_cache_bust".to_string(),
            format!("mid{g} lost cache on body-only edit: {mid_check:?}"),
        ));
    }
    Ok(elapsed_us)
}

fn verify_transitive_contract_invalidation(
    adapter: &SalAdapter,
    graph: &SaceGraph,
    snap_prev: &mut Snapshot,
    snap_cur: &mut Snapshot,
    cache: &mut SalValidationCache,
    g: usize,
    break_tag: u64,
) -> Result<(), (String, String)> {
    let ids: Vec<SymbolId> = [
        format!("R{g}"),
        format!("leaf{g}"),
        format!("mid{g}"),
        format!("top{g}"),
    ]
    .iter()
    .filter_map(|name| graph.id_by_name.get(name).cloned())
    .collect();
    if ids.len() != 4 {
        return Err(("sace_group_incomplete".to_string(), format!("group {g} missing symbols")));
    }
    let (rec_id, leaf_id, mid_id, top_id) = (&ids[0], &ids[1], &ids[2], &ids[3]);
    let group_set: BTreeSet<SymbolId> = ids.iter().cloned().collect();
    if let Err(diags) = cache.validate_scoped_cached(snap_cur, &group_set) {
        return Err(("sace_pre_contract_invalid".to_string(), format!("{diags:?}")));
    }

    // Unique breaking contract edit on `R{g}` guarantees a fresh ContentKey across every caller.
    mutate_symbol_in_place(adapter, snap_cur, rec_id, &record_body(g, Some(break_tag)))
        .map_err(|e| ("sace_break_record".to_string(), e))?;
    let edited = BTreeSet::from([rec_id.clone()]);
    let work = plan_work_set(snap_prev, snap_cur, &edited);
    let includes_all =
        work.contains(rec_id) && work.contains(leaf_id) && work.contains(mid_id) && work.contains(top_id);
    if !includes_all {
        let _ = mutate_symbol_in_place(adapter, snap_cur, rec_id, &record_body(g, None));
        return Err((
            "sace_transitive_invalidation_missed".to_string(),
            format!("group {g}: work_set={work:?} missing direct/transitive callers"),
        ));
    }
    let before_hits = cache.stats().hits;
    let broken_res = cache.validate_scoped_cached(snap_cur, &work);
    let hits_during_break = cache.stats().hits.saturating_sub(before_hits);

    // Restore valid `R{g}` cleanly before reporting or continuing
    let _ = mutate_symbol_in_place(adapter, snap_cur, rec_id, &record_body(g, None));
    sync_one_symbol(snap_prev, snap_cur, rec_id);

    if broken_res.is_ok() {
        return Err((
            "sace_stale_cache_accepted_break".to_string(),
            format!("group {g}: breaking R{g} edit passed cached validation!"),
        ));
    }
    if hits_during_break != 0 {
        return Err((
            "sace_stale_cache_hit".to_string(),
            format!("group {g}: got {hits_during_break} stale cache hits on contract break"),
        ));
    }
    // Reverting to v1 should immediately hit cache for all 4 symbols!
    let restored = cache
        .validate_scoped_cached(snap_cur, &group_set)
        .map_err(|d| ("sace_restore_invalid".to_string(), format!("{d:?}")))?;
    if restored.cache_hits != 4 || restored.cache_misses != 0 {
        return Err((
            "sace_revert_cache_miss".to_string(),
            format!("group {g}: expected 4 cache hits on revert, got {restored:?}"),
        ));
    }
    Ok(())
}

fn verify_scope_aware_rename(adapter: &SalAdapter, rng: &mut Rng) -> Result<(), (String, String)> {
    let n = rng.range_i64(1, 999);
    let old = format!("Calc{n}");
    let new = format!("Metric{n}");
    let rec_def = format!("record {old}\n  {old}: Int\nend\n");
    let user_fn = format!(
        "-- {old} comment\nfunction useVal(x: {old}) returns {old}\n  effects none\ndo\n  let label = \"{old}\"\n  let n = stringLength(label)\n  return {old}({old}: x.{old} + n)\nend\n"
    );
    let (ren_rec, n_rec) = adapter
        .rename_symbol_body("sal", &rec_def, &old, &new, true)
        .map_err(|e| ("sace_rename_rec_err".to_string(), e))?;
    let (ren_fn, n_fn) = adapter
        .rename_symbol_body("sal", &user_fn, &old, &new, false)
        .map_err(|e| ("sace_rename_fn_err".to_string(), e))?;

    let ok_rec = n_rec == 1 && ren_rec.contains(&format!("record {new}")) && ren_rec.contains(&format!("  {old}: Int"));
    let ok_fn = n_fn == 3
        && ren_fn.contains(&format!("-- {old} comment"))
        && ren_fn.contains(&format!("let label = \"{old}\""))
        && ren_fn.contains(&format!("return {new}({old}: x.{old} + n)"));
    if !ok_rec || !ok_fn {
        return Err((
            "sace_rename_scope_violation".to_string(),
            format!("n_rec={n_rec} n_fn={n_fn}\n{ren_rec}\n{ren_fn}"),
        ));
    }
    let combined = format!("{ren_rec}\n{ren_fn}");
    let m = parse_module(&combined).map_err(|e| ("sace_rename_parse".to_string(), format!("{e}")))?;
    check_module(&m).map_err(|e| ("sace_rename_check".to_string(), format!("{e}")))?;
    Ok(())
}

pub struct SaceWorkerState {
    adapter: SalAdapter,
    snap_prev: Snapshot,
    snap_cur: Snapshot,
    cache: SalValidationCache,
    latencies_us: Vec<u64>,
    step_count: u64,
}

impl SaceWorkerState {
    #[must_use]
    pub fn from_graph(graph: &SaceGraph) -> Self {
        Self {
            adapter: SalAdapter::new(),
            snap_prev: graph.base_snapshot.clone(),
            snap_cur: graph.base_snapshot.clone(),
            cache: SalValidationCache::new(),
            latencies_us: Vec::with_capacity(MAX_LATENCY_WINDOW),
            step_count: 0,
        }
    }
}

pub fn run_sace_step(
    rng: &mut Rng,
    graph: &SaceGraph,
    state: &mut SaceWorkerState,
    telemetry: &Telemetry,
    bugs: &BugRegistry,
) {
    let seed = rng.next_u64();
    let g = rng.range(graph.num_groups);
    let delta = rng.range_i64(2, 100_000);
    match verify_body_edit_locality(
        &state.adapter,
        graph,
        &mut state.snap_prev,
        &mut state.snap_cur,
        &mut state.cache,
        g,
        delta,
    ) {
        Ok(us) => {
            if state.latencies_us.len() >= MAX_LATENCY_WINDOW {
                let idx = usize::try_from(state.step_count).unwrap_or(0) % MAX_LATENCY_WINDOW;
                state.latencies_us[idx] = us;
            } else {
                state.latencies_us.push(us);
            }
            let p50 = percentile_us(&state.latencies_us, 50);
            let p99 = percentile_us(&state.latencies_us, 99);
            telemetry.update_sace_latency(p50, p99);
            telemetry.sace_edits.fetch_add(1, Ordering::Relaxed);
        }
        Err((sig, detail)) => {
            let _ = bugs.record_non_source_bug("sace", &sig, &detail, seed, &detail);
        }
    }

    if state.step_count.is_multiple_of(4) {
        let g2 = rng.range(graph.num_groups);
        if let Err((sig, detail)) = verify_transitive_contract_invalidation(
            &state.adapter,
            graph,
            &mut state.snap_prev,
            &mut state.snap_cur,
            &mut state.cache,
            g2,
            state.step_count,
        ) {
            let _ = bugs.record_non_source_bug("sace", &sig, &detail, seed, &detail);
        } else {
            telemetry.sace_edits.fetch_add(1, Ordering::Relaxed);
        }
    }

    if state.step_count.is_multiple_of(3) {
        if let Err((sig, detail)) = verify_scope_aware_rename(&state.adapter, rng) {
            let _ = bugs.record_non_source_bug("sace", &sig, &detail, seed, &detail);
        } else {
            telemetry.sace_edits.fetch_add(1, Ordering::Relaxed);
        }
    }
    state.step_count = state.step_count.wrapping_add(1);
}

pub fn run_sace_worker(
    seed: u64,
    graph: Arc<SaceGraph>,
    telemetry: Arc<Telemetry>,
    bugs: Arc<BugRegistry>,
    stop: Arc<AtomicBool>,
) {
    let mut rng = Rng::new(seed);
    let mut state = SaceWorkerState::from_graph(&graph);
    while !stop.load(Ordering::Acquire) {
        run_sace_step(&mut rng, &graph, &mut state, &telemetry, &bugs);
    }
}
