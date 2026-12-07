import SAL.Choice.PoolAccess

namespace SAL.Choice

theorem PoolStep.cap_eq {pool next : Pool α} (step : PoolStep pool next) :
    next.cap = pool.cap := by
  cases step with
  | alloc success => obtain ⟨_, _, rfl⟩ := Pool.alloc_update success; rfl
  | set success => obtain ⟨_, _, rfl⟩ := Pool.set_update success; rfl
  | free success => obtain ⟨_, _, rfl⟩ := Pool.free_update success; rfl

theorem PoolSteps.cap_eq {pool next : Pool α} (steps : PoolSteps pool next) :
    next.cap = pool.cap := by
  induction steps with
  | refl => rfl
  | tail _ step ih => exact step.cap_eq.trans ih

private theorem generation_after_replace {pool : Pool α} {written read : Nat}
    {old updated observed : Slot α} (before : pool.slots[written]? = some old)
    (monotone : old.generation ≤ updated.generation) (found : pool.slots[read]? = some observed) :
    ∃ slot, (pool.replace written updated).slots[read]? = some slot ∧
      observed.generation ≤ slot.generation := by
  by_cases same : written = read
  · subst read
    have equal := Option.some.inj (found.symm.trans before)
    subst observed
    have bound : written < pool.cap := by
      simpa only [pool.length_eq] using of_getElem?_eq_some before
    exact ⟨updated, Pool.replace_self bound, monotone⟩
  · exact ⟨observed, (Pool.replace_other same).trans found, Nat.le_refl _⟩

theorem PoolStep.generation_monotone {pool next : Pool α} (step : PoolStep pool next)
    {index : Nat} {old : Slot α} (found : pool.slots[index]? = some old) :
    ∃ slot, next.slots[index]? = some slot ∧ old.generation ≤ slot.generation := by
  cases step with
  | alloc success =>
    obtain ⟨before, _, rfl⟩ := Pool.alloc_update success
    exact generation_after_replace before (Nat.le_refl _) found
  | set success =>
    obtain ⟨_, read, rfl⟩ := Pool.set_update success
    exact generation_after_replace (Pool.get_ok_iff.mp read).2 (Nat.le_refl _) found
  | free success =>
    obtain ⟨_, read, rfl⟩ := Pool.free_update success
    exact generation_after_replace (Pool.get_ok_iff.mp read).2 (Nat.le_succ _) found

theorem PoolSteps.generation_monotone {pool next : Pool α} (steps : PoolSteps pool next)
    {index : Nat} {old : Slot α} (found : pool.slots[index]? = some old) :
    ∃ slot, next.slots[index]? = some slot ∧ old.generation ≤ slot.generation := by
  induction steps with
  | refl => exact ⟨old, found, Nat.le_refl _⟩
  | tail _ step ih =>
    obtain ⟨middle, middleAt, oldLeMiddle⟩ := ih
    obtain ⟨slot, slotAt, middleLeSlot⟩ := step.generation_monotone middleAt
    exact ⟨slot, slotAt, Nat.le_trans oldLeMiddle middleLeSlot⟩

/-- After freeing a live handle, successful operations can only preserve or raise the new
generation at its index. Rejected operations and reads cannot change it. -/
theorem pool_generational_aba_safety {pool freed next : Pool α} {handle : Id α}
    (released : pool.free handle = .ok freed) (later : PoolSteps freed next) :
    next.get handle = .error .staleHandle ∧
      (∀ value, next.set handle value = .error .staleHandle) ∧
      next.free handle = .error .staleHandle := by
  obtain ⟨old, valid, freedEq⟩ := Pool.free_update released
  have bound := (Pool.get_ok_iff.mp valid).1
  have reusedIndex : freed.slots[handle.index]? = some ⟨handle.generation + 1, none⟩ := by
    rw [freedEq]
    exact Pool.replace_self bound
  obtain ⟨slot, slotAt, grew⟩ := later.generation_monotone reusedIndex
  have nextBound : handle.index < next.cap := by
    have capEq := later.cap_eq.trans (PoolStep.free released).cap_eq
    simpa only [capEq] using bound
  have mismatch : slot.generation ≠ handle.generation := by
    change handle.generation + 1 ≤ slot.generation at grew
    omega
  have stale : next.get handle = .error .staleHandle := by
    simp [Pool.get, nextBound, slotAt, mismatch]
  exact ⟨stale, fun value => by simp [Pool.set, stale], by simp [Pool.free, stale]⟩

end SAL.Choice
