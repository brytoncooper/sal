//! Bounded, ABA-safe generational `Pool<Node>` + packed 64-bit `Id<Node>` runtime
//! matching `SAL.ChoiceAndArena` (`SAL.Choice.PoolModel`).

use super::{alloc_handle, with_state};

/// Default hard capacity for unbounded-signature `sal_rt_pool_new()`.
const DEFAULT_POOL_CAPACITY: usize = 65_536;

/// Maximum generation encodable in a non-negative packed 64-bit `Id` (`0..=i32::MAX`).
///
/// When a slot at `MAX_LIVE_GENERATION` is freed, its generation advances to
/// `0x8000_0000` and it is permanently retired (never pushed back to `free_list`),
/// guaranteeing zero wraparound ABA while keeping all valid `Id` values `>= 0`.
const MAX_LIVE_GENERATION: u32 = 0x7FFF_FFFF;

pub(crate) struct PoolSlot {
    generation: u32,
    value: Option<i64>,
}

/// Bounded generational arena with deterministic LIFO slot recycling and atomic OOM.
pub(crate) struct GenPool {
    capacity: usize,
    live_count: usize,
    slots: Vec<PoolSlot>,
    free_list: Vec<u32>,
}

fn pack_id(index: u32, generation: u32) -> i64 {
    let bits = (u64::from(generation) << 32) | u64::from(index);
    i64::try_from(bits).unwrap_or(-1)
}

fn unpack_id(id: i64) -> Option<(usize, u32)> {
    let bits = u64::try_from(id).ok()?;
    let index = u32::try_from(bits & 0xFFFF_FFFF).ok()?;
    let generation = u32::try_from(bits >> 32).ok()?;
    let idx = usize::try_from(index).ok()?;
    Some((idx, generation))
}

fn pool_alloc(pool: &mut GenPool, value: i64) -> i64 {
    if pool.live_count >= pool.capacity {
        return -1;
    }
    if let Some(index) = pool.free_list.last().copied() {
        let Ok(idx) = usize::try_from(index) else {
            return -1;
        };
        let Some(slot) = pool.slots.get_mut(idx) else {
            return -1;
        };
        if slot.value.is_some() || slot.generation > MAX_LIVE_GENERATION {
            return -1;
        }
        let _ = pool.free_list.pop();
        slot.value = Some(value);
        pool.live_count += 1;
        return pack_id(index, slot.generation);
    }
    if pool.slots.len() >= pool.capacity {
        return -1;
    }
    let Ok(index) = u32::try_from(pool.slots.len()) else {
        return -1;
    };
    pool.slots.push(PoolSlot {
        generation: 0,
        value: Some(value),
    });
    pool.live_count += 1;
    pack_id(index, 0)
}

fn pool_get(pool: &GenPool, id: i64) -> Option<i64> {
    let (idx, generation) = unpack_id(id)?;
    let slot = pool.slots.get(idx)?;
    if slot.generation != generation {
        return None;
    }
    slot.value
}

fn pool_set(pool: &mut GenPool, id: i64, value: i64) -> bool {
    let Some((idx, generation)) = unpack_id(id) else {
        return false;
    };
    let Some(slot) = pool.slots.get_mut(idx) else {
        return false;
    };
    if slot.generation != generation || slot.value.is_none() {
        return false;
    }
    slot.value = Some(value);
    true
}

fn pool_free(pool: &mut GenPool, id: i64) -> bool {
    let Some((idx, generation)) = unpack_id(id) else {
        return false;
    };
    let Ok(index) = u32::try_from(idx) else {
        return false;
    };
    let Some(slot) = pool.slots.get_mut(idx) else {
        return false;
    };
    if slot.generation != generation || slot.value.is_none() {
        return false;
    }
    slot.value = None;
    pool.live_count = pool.live_count.saturating_sub(1);
    if slot.generation < MAX_LIVE_GENERATION {
        slot.generation += 1;
        pool.free_list.push(index);
    } else {
        slot.generation = slot.generation.saturating_add(1);
    }
    true
}

fn insert_pool(capacity: usize) -> i64 {
    with_state(|st| {
        let Some(id) = alloc_handle(st) else {
            return 0;
        };
        st.pools.insert(
            id,
            GenPool {
                capacity,
                live_count: 0,
                slots: Vec::new(),
                free_list: Vec::new(),
            },
        );
        id
    })
}

/// Allocate an empty bounded generational `Pool<I64>` with default capacity (`65_536`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_new() -> i64 {
    insert_pool(DEFAULT_POOL_CAPACITY)
}

/// Allocate an empty bounded generational `Pool<I64>` with hard `capacity >= 0` (`0` if negative).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_new_bounded(capacity: i64) -> i64 {
    let Ok(cap) = usize::try_from(capacity) else {
        return 0;
    };
    insert_pool(cap)
}

/// Destroy a `Pool<I64>` handle and reclaim its arena (`1` if removed, `0` if invalid/dropped).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_drop(handle: i64) -> i64 {
    with_state(|st| i64::from(st.pools.remove(&handle).is_some()))
}

/// Allocate a slot storing `val`, returning its packed generational `Id` (or `-1` on OOM/invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_alloc(handle: i64, val: i64) -> i64 {
    with_state(|st| {
        st.pools
            .get_mut(&handle)
            .map_or(-1, |pool| pool_alloc(pool, val))
    })
}

/// Read the value at generational `id`, trapping (sticky error + `0`) on stale, out-of-bounds, or invalid handle.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_get(handle: i64, id: i64) -> i64 {
    with_state(|st| {
        let Some(val) = st.pools.get(&handle).and_then(|pool| pool_get(pool, id)) else {
            super::decimal::set_arith_error_flag();
            return 0;
        };
        val
    })
}

/// Overwrite the value at live generational `id`, returning `1` on success or `0` if stale/invalid.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_set(handle: i64, id: i64, val: i64) -> i64 {
    with_state(|st| {
        i64::from(
            st.pools
                .get_mut(&handle)
                .is_some_and(|pool| pool_set(pool, id, val)),
        )
    })
}

/// Free a live generational `id`, incrementing its generation and recycling the slot (`1` or `0`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_free(handle: i64, id: i64) -> i64 {
    with_state(|st| {
        i64::from(
            st.pools
                .get_mut(&handle)
                .is_some_and(|pool| pool_free(pool, id)),
        )
    })
}

/// Return `1` iff `id` refers to a currently live slot with matching generation, else `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_is_live(handle: i64, id: i64) -> i64 {
    with_state(|st| {
        i64::from(
            st.pools
                .get(&handle)
                .is_some_and(|pool| pool_get(pool, id).is_some()),
        )
    })
}

/// Return the number of currently live slots in a `Pool<I64>` (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_len(handle: i64) -> i64 {
    with_state(|st| {
        st.pools
            .get(&handle)
            .map_or(0, |pool| i64::try_from(pool.live_count).unwrap_or(i64::MAX))
    })
}

/// Return the hard slot capacity of a `Pool<I64>` (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_pool_capacity(handle: i64) -> i64 {
    with_state(|st| {
        st.pools
            .get(&handle)
            .map_or(0, |pool| i64::try_from(pool.capacity).unwrap_or(i64::MAX))
    })
}
