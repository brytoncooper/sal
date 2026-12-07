//! Multi-threaded runtime hammer for Decimal128 scopes, generational Pool ABA, and CoW List/Map.

use crate::rng::Rng;
use crate::shrink::BugRegistry;
use crate::telemetry::Telemetry;
use sal_codegen::runtime::{
    sal_rt_dec_add, sal_rt_dec_drop, sal_rt_dec_eq, sal_rt_dec_from_scaled, sal_rt_dec_keep,
    sal_rt_dec_lt, sal_rt_dec_mantissa, sal_rt_dec_mark, sal_rt_dec_mul, sal_rt_dec_neg,
    sal_rt_dec_release_from, sal_rt_dec_scale, sal_rt_dec_sub, sal_rt_list_clone,
    sal_rt_list_drop, sal_rt_list_get, sal_rt_list_len, sal_rt_list_new, sal_rt_list_push,
    sal_rt_list_rc, sal_rt_list_set, sal_rt_map_clone, sal_rt_map_drop, sal_rt_map_get,
    sal_rt_map_has, sal_rt_map_len, sal_rt_map_new, sal_rt_map_rc, sal_rt_map_set,
    sal_rt_pool_alloc, sal_rt_pool_capacity, sal_rt_pool_drop, sal_rt_pool_free, sal_rt_pool_get,
    sal_rt_pool_is_live, sal_rt_pool_len, sal_rt_pool_new_bounded, sal_rt_pool_set,
    sal_rt_take_arith_error,
};
use sal_core::numeric::Decimal128;
use std::cmp::Ordering as CmpOrd;
use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

fn hammer_decimals(rng: &mut Rng) -> Result<u64, (String, String)> {
    let _ = sal_rt_take_arith_error();
    let outer_mark = sal_rt_dec_mark();
    let m1 = rng.range_i64(-50_000, 50_000);
    let s1 = u8::try_from(rng.range(5)).unwrap_or(0);
    let m2 = rng.range_i64(-50_000, 50_000);
    let s2 = u8::try_from(rng.range(5)).unwrap_or(0);

    let d1 = Decimal128::from_scaled(i128::from(m1), s1)
        .map_err(|e| ("dec_oracle_init".to_string(), format!("{e}")))?;
    let d2 = Decimal128::from_scaled(i128::from(m2), s2)
        .map_err(|e| ("dec_oracle_init".to_string(), format!("{e}")))?;

    let inner_mark = sal_rt_dec_mark();
    let h1 = sal_rt_dec_from_scaled(m1, i64::from(s1));
    let h2 = sal_rt_dec_from_scaled(m2, i64::from(s2));
    let h_sum = sal_rt_dec_add(h1, h2);
    let h_diff = sal_rt_dec_sub(h1, h2);
    let h_prod = sal_rt_dec_mul(h1, h2);
    let h_neg = sal_rt_dec_neg(h_sum);

    let exp_sum = d1
        .checked_add(d2)
        .map_err(|e| ("dec_oracle_add".to_string(), format!("{e}")))?;
    let exp_diff = d1
        .checked_sub(d2)
        .map_err(|e| ("dec_oracle_sub".to_string(), format!("{e}")))?;
    let exp_prod = d1
        .checked_mul(d2)
        .map_err(|e| ("dec_oracle_mul".to_string(), format!("{e}")))?;
    let exp_neg = exp_sum.neg();

    let mut err: Option<(String, String)> = None;
    if sal_rt_take_arith_error() != 0 {
        err = Some(("dec_unexpected_arith_err".to_string(), format!("d1={d1} d2={d2}")));
    } else if i128::from(sal_rt_dec_mantissa(h_sum)) != exp_sum.mantissa()
        || sal_rt_dec_scale(h_sum) != i64::from(exp_sum.scale())
        || i128::from(sal_rt_dec_mantissa(h_diff)) != exp_diff.mantissa()
        || i128::from(sal_rt_dec_mantissa(h_prod)) != exp_prod.mantissa()
        || i128::from(sal_rt_dec_mantissa(h_neg)) != exp_neg.mantissa()
    {
        err = Some((
            "dec_rt_value_mismatch".to_string(),
            format!("d1={d1} d2={d2} sum={exp_sum} prod={exp_prod}"),
        ));
    } else if sal_rt_dec_lt(h1, h2) != i64::from(d1.cmp_val(d2) == CmpOrd::Less)
        || sal_rt_dec_eq(h1, h2) != i64::from(d1.eq_val(d2))
    {
        err = Some(("dec_rt_cmp_mismatch".to_string(), format!("d1={d1} d2={d2}")));
    }

    // Keep `h_prod` across inner scope release; `h_sum` and `h_diff` must be reclaimed!
    let _ = sal_rt_dec_keep(h_prod);
    let _ = sal_rt_dec_release_from(inner_mark, -1);
    if err.is_none()
        && (sal_rt_dec_drop(h_sum) != 0
            || i128::from(sal_rt_dec_mantissa(h_prod)) != exp_prod.mantissa())
    {
        err = Some((
            "dec_scope_keep_violation".to_string(),
            "kept decimal lost or unkept decimal survived release_from".to_string(),
        ));
    }

    let _ = sal_rt_dec_release_from(outer_mark, -1);
    if err.is_none() && sal_rt_dec_mark() != outer_mark {
        err = Some((
            "dec_mark_leak".to_string(),
            format!("mark {} != outer {}", sal_rt_dec_mark(), outer_mark),
        ));
    }
    match err {
        Some(e) => Err(e),
        None => Ok(12),
    }
}

fn hammer_pool(rng: &mut Rng) -> Result<u64, (String, String)> {
    let cap = rng.range_i64(0, 12);
    let cap_u = usize::try_from(cap).unwrap_or(0);
    let pool = sal_rt_pool_new_bounded(cap);
    if pool <= 0 || sal_rt_pool_capacity(pool) != cap {
        let _ = sal_rt_pool_drop(pool);
        return Err(("pool_init_fail".to_string(), format!("cap={cap} handle={pool}")));
    }

    let mut live: Vec<(i64, i64)> = Vec::new();
    let mut stale: Vec<i64> = Vec::new();
    let mut ops = 2u64;
    let mut err: Option<(String, String)> = None;

    for _ in 0..24 {
        ops += 1;
        match rng.range(4) {
            0 => {
                let val = rng.gen_edge_i64();
                let id = sal_rt_pool_alloc(pool, val);
                if live.len() >= cap_u {
                    if id != -1 {
                        err = Some(("pool_oom_bypass".to_string(), format!("allocated {id} past cap {cap}")));
                        break;
                    }
                } else if id < 0 || sal_rt_pool_is_live(pool, id) != 1 || sal_rt_pool_get(pool, id) != val {
                    err = Some(("pool_alloc_corrupt".to_string(), format!("id={id} val={val}")));
                    break;
                } else {
                    live.push((id, val));
                }
            }
            1 if !live.is_empty() => {
                let idx = rng.range(live.len());
                let (id, _) = live[idx];
                let new_val = rng.gen_small_i64();
                if sal_rt_pool_set(pool, id, new_val) != 1 || sal_rt_pool_get(pool, id) != new_val {
                    err = Some(("pool_set_fail".to_string(), format!("id={id}")));
                    break;
                }
                live[idx].1 = new_val;
            }
            2 if !live.is_empty() => {
                let idx = rng.range(live.len());
                let (id, _) = live.swap_remove(idx);
                if sal_rt_pool_free(pool, id) != 1 || sal_rt_pool_free(pool, id) != 0 {
                    err = Some(("pool_free_fail".to_string(), format!("id={id}")));
                    break;
                }
                stale.push(id);
            }
            _ => {
                if let Some(&old_id) = rng.pick(&stale)
                    && (sal_rt_pool_is_live(pool, old_id) != 0
                        || sal_rt_pool_get(pool, old_id) != 0
                        || sal_rt_pool_set(pool, old_id, 77) != 0
                        || sal_rt_pool_free(pool, old_id) != 0)
                {
                    err = Some(("pool_aba_violation".to_string(), format!("stale id={old_id}")));
                    break;
                }
            }
        }
        if usize::try_from(sal_rt_pool_len(pool)).unwrap_or(usize::MAX) != live.len() {
            err = Some(("pool_len_drift".to_string(), format!("expected {}", live.len())));
            break;
        }
    }

    let dropped = sal_rt_pool_drop(pool);
    let dbl = sal_rt_pool_drop(pool);
    if err.is_none() && (dropped != 1 || dbl != 0) {
        err = Some(("pool_drop_fail".to_string(), format!("dropped={dropped} dbl={dbl}")));
    }
    match err {
        Some(e) => Err(e),
        None => Ok(ops),
    }
}

fn hammer_cow_list_map(rng: &mut Rng) -> Result<u64, (String, String)> {
    // 1. CoW List
    let a = sal_rt_list_new();
    let mut oracle_a = Vec::new();
    for _ in 0..5 {
        let v = rng.gen_small_i64();
        let _ = sal_rt_list_push(a, v);
        oracle_a.push(v);
    }
    let b = sal_rt_list_clone(a);
    let mut oracle_b = oracle_a.clone();
    let shared_ok = sal_rt_list_rc(a) == 2 && sal_rt_list_rc(b) == 2;
    let idx = rng.range(oracle_b.len());
    let repl = rng.gen_small_i64().wrapping_add(1000);
    let set_ok = sal_rt_list_set(b, i64::try_from(idx).unwrap_or(0), repl) == 1;
    oracle_b[idx] = repl;
    let split_ok = sal_rt_list_rc(a) == 1 && sal_rt_list_rc(b) == 1;
    let values_ok = sal_rt_list_len(a) == i64::try_from(oracle_a.len()).unwrap_or(0)
        && sal_rt_list_len(b) == i64::try_from(oracle_b.len()).unwrap_or(0)
        && sal_rt_list_get(a, i64::try_from(idx).unwrap_or(0)) == oracle_a[idx]
        && sal_rt_list_get(b, i64::try_from(idx).unwrap_or(0)) == oracle_b[idx];
    let drop_list_ok = sal_rt_list_drop(a) == 1
        && sal_rt_list_drop(a) == 0
        && sal_rt_list_drop(b) == 1;
    if !(shared_ok && set_ok && split_ok && values_ok && drop_list_ok) {
        return Err((
            "cow_list_violation".to_string(),
            format!("shared={shared_ok} set={set_ok} split={split_ok} vals={values_ok} drop={drop_list_ok}"),
        ));
    }

    // 2. CoW Map
    let m1 = sal_rt_map_new();
    let mut om1 = BTreeMap::new();
    for k in 0..4i64 {
        let v = rng.gen_small_i64();
        let _ = sal_rt_map_set(m1, k, v);
        om1.insert(k, v);
    }
    let m2 = sal_rt_map_clone(m1);
    let mut om2 = om1.clone();
    let m_shared = sal_rt_map_rc(m1) == 2 && sal_rt_map_rc(m2) == 2;
    let mut_key = rng.range_i64(0, 3);
    let mut_val = rng.gen_small_i64().wrapping_add(5000);
    let _ = sal_rt_map_set(m2, mut_key, mut_val);
    om2.insert(mut_key, mut_val);
    let m_split = sal_rt_map_rc(m1) == 1 && sal_rt_map_rc(m2) == 1;
    let m_vals = sal_rt_map_len(m1) == i64::try_from(om1.len()).unwrap_or(0)
        && sal_rt_map_has(m1, mut_key) == 1
        && sal_rt_map_get(m1, mut_key) == om1.get(&mut_key).copied().unwrap_or(0)
        && sal_rt_map_get(m2, mut_key) == om2.get(&mut_key).copied().unwrap_or(0);
    let m_drop = sal_rt_map_drop(m1) == 1 && sal_rt_map_drop(m1) == 0 && sal_rt_map_drop(m2) == 1;
    if !(m_shared && m_split && m_vals && m_drop) {
        return Err((
            "cow_map_violation".to_string(),
            format!("shared={m_shared} split={m_split} vals={m_vals} drop={m_drop}"),
        ));
    }
    Ok(24)
}

pub fn run_concurrency_step(rng: &mut Rng, telemetry: &Telemetry, bugs: &BugRegistry) {
    let seed = rng.next_u64();
    let mut total_ops = 0u64;
    for res in [hammer_decimals(rng), hammer_pool(rng), hammer_cow_list_map(rng)] {
        match res {
            Ok(ops) => total_ops += ops,
            Err((sig, detail)) => {
                let _ = bugs.record_non_source_bug("concurrency", &sig, &detail, seed, &detail);
            }
        }
    }
    telemetry.concurrency_ops.fetch_add(total_ops, Ordering::Relaxed);
}

pub fn run_concurrency_worker(
    seed: u64,
    telemetry: Arc<Telemetry>,
    bugs: Arc<BugRegistry>,
    stop: Arc<AtomicBool>,
) {
    let mut rng = Rng::new(seed);
    while !stop.load(Ordering::Acquire) {
        run_concurrency_step(&mut rng, &telemetry, &bugs);
    }
}
