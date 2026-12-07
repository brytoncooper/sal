import SAL.Choice.PoolSteps

namespace SAL.Choice

private theorem no_free_iff_full (pool : Pool α) :
    pool.firstFree = none ↔ pool.liveCount = pool.cap := by
  rw [← pool.length_eq]
  simp only [Pool.firstFree, Pool.liveCount, List.findIdx?_eq_none_iff, List.countP_eq_length,
    Option.isNone_eq_false_iff]

private theorem alloc_oom_iff_full (pool : Pool α) (value : α) :
    pool.alloc value = .error .outOfMemory ↔ pool.liveCount = pool.cap := by
  rw [← no_free_iff_full]
  unfold Pool.alloc
  split <;> simp_all

theorem pool_bounds_and_oom_atomicity (pool : Pool α) :
    (∀ next, PoolSteps pool next →
      next.cap = pool.cap ∧ next.slots.length = pool.cap ∧ next.liveCount ≤ pool.cap) ∧
    (∀ value, pool.alloc value = .error .outOfMemory ↔ pool.liveCount = pool.cap) ∧
    (∀ value, pool.alloc value = .error .outOfMemory →
      pool.allocState value = (pool, .error .outOfMemory)) := by
  refine ⟨?_, alloc_oom_iff_full pool, ?_⟩
  · intro next steps
    have capacity := steps.cap_eq
    have length := next.length_eq.trans capacity
    refine ⟨capacity, length, ?_⟩
    exact length ▸ List.countP_le_length
  · intro value failed
    simp [Pool.allocState, failed]

/-- Each successful write changes only its own slot and each successful set keeps it live. -/
theorem pool_get_after_alloc_and_set (pool : Pool α) :
    (∀ {value next handle}, pool.alloc value = .ok (next, handle) →
      next.get handle = .ok value ∧
      ∀ other : Id α, handle.index ≠ other.index → next.get other = pool.get other) ∧
    (∀ {handle value next}, pool.set handle value = .ok next →
      next.get handle = .ok value ∧ next.liveCount = pool.liveCount ∧
      ∀ other : Id α, handle.index ≠ other.index → next.get other = pool.get other) ∧
    (∀ {handle next}, pool.free handle = .ok next →
      ∀ other : Id α, handle.index ≠ other.index → next.get other = pool.get other) := by
  refine ⟨?_, ?_, ?_⟩
  · intro value next handle success
    obtain ⟨_, bound, rfl⟩ := Pool.alloc_update success
    exact ⟨Pool.get_replaced bound, fun _ distinct => Pool.get_replace_other distinct⟩
  · intro handle value next success
    have count := Pool.set_liveCount success
    obtain ⟨_, read, rfl⟩ := Pool.set_update success
    exact ⟨Pool.get_replaced (Pool.get_ok_iff.mp read).1, count,
      fun _ distinct => Pool.get_replace_other distinct⟩
  · intro handle next success other distinct
    obtain ⟨_, _, rfl⟩ := Pool.free_update success
    exact Pool.get_replace_other distinct

end SAL.Choice
