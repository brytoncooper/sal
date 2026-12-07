import SAL.Choice.PoolModel

namespace SAL.Choice.Pool

theorem get_ok_iff {pool : Pool α} {handle : Id α} {value : α} :
    pool.get handle = .ok value ↔
      handle.index < pool.cap ∧ pool.slots[handle.index]? = some ⟨handle.generation, some value⟩ := by
  by_cases bound : handle.index < pool.cap
  · cases found : pool.slots[handle.index]? with
    | none => simp [get, bound, found]
    | some slot =>
      cases slot with
      | mk generation occupant =>
        by_cases same : generation = handle.generation
        · subst generation
          cases occupant <;> simp [get, bound, found]
        · simp [get, bound, found, same]
  · simp [get, bound]

theorem replace_self {pool : Pool α} {index : Nat} {slot : Slot α}
    (bound : index < pool.cap) : (pool.replace index slot).slots[index]? = some slot := by
  exact List.getElem?_set_self (by simpa [pool.length_eq] using bound)

theorem replace_other {pool : Pool α} {written read : Nat} {slot : Slot α}
    (distinct : written ≠ read) : (pool.replace written slot).slots[read]? = pool.slots[read]? :=
  List.getElem?_set_ne distinct

theorem get_replace_other {pool : Pool α} {index : Nat} {handle : Id α} {slot : Slot α}
    (distinct : index ≠ handle.index) : (pool.replace index slot).get handle = pool.get handle := by
  simp only [get, replace, List.getElem?_set_ne distinct]

theorem alloc_update {pool next : Pool α} {handle : Id α} {value : α}
    (success : pool.alloc value = .ok (next, handle)) :
    pool.slots[handle.index]? = some ⟨handle.generation, none⟩ ∧
      handle.index < pool.cap ∧
      next = pool.replace handle.index ⟨handle.generation, some value⟩ := by
  unfold alloc at success
  split at success
  next => contradiction
  next index found =>
    have bound := firstFree_lt found
    have emptySlot := List.of_findIdx?_eq_some found
    rw [List.getElem?_eq_getElem bound] at emptySlot
    have slotEq : pool.slots[index] = ⟨(pool.slots[index]).generation, none⟩ := by
      cases slotAt : pool.slots[index] with
      | mk generation occupant =>
        cases occupant <;> simp_all
    simp only [Except.ok.injEq, Prod.mk.injEq] at success
    obtain ⟨rfl, rfl⟩ := success
    exact ⟨(List.getElem?_eq_getElem bound).trans (congrArg some slotEq),
      by simpa [pool.length_eq] using bound, rfl⟩

theorem set_update {pool next : Pool α} {handle : Id α} {value : α}
    (success : pool.set handle value = .ok next) :
    ∃ old, pool.get handle = .ok old ∧
      next = pool.replace handle.index ⟨handle.generation, some value⟩ := by
  cases read : pool.get handle with
  | error fault => simp [set, read] at success
  | ok old => exact ⟨old, rfl, by simpa [set, read, eq_comm] using success⟩

theorem free_update {pool next : Pool α} {handle : Id α}
    (success : pool.free handle = .ok next) :
    ∃ old, pool.get handle = .ok old ∧
      next = pool.replace handle.index ⟨handle.generation + 1, none⟩ := by
  cases read : pool.get handle with
  | error fault => simp [free, read] at success
  | ok old => exact ⟨old, rfl, by simpa [free, read, eq_comm] using success⟩

theorem get_replaced {pool : Pool α} {handle : Id α} {value : α}
    (bound : handle.index < pool.cap) :
    (pool.replace handle.index ⟨handle.generation, some value⟩).get handle = .ok value :=
  get_ok_iff.mpr ⟨bound, replace_self bound⟩

theorem set_liveCount {pool next : Pool α} {handle : Id α} {value : α}
    (success : pool.set handle value = .ok next) : next.liveCount = pool.liveCount := by
  obtain ⟨old, read, rfl⟩ := set_update success
  obtain ⟨bound, slotAt⟩ := get_ok_iff.mp read
  have indexBound : handle.index < pool.slots.length := by simpa [pool.length_eq]
  rw [List.getElem?_eq_getElem indexBound, Option.some.injEq] at slotAt
  simp only [liveCount, replace, List.countP_set indexBound, slotAt, Option.isSome_some,
    ↓reduceIte]
  have occupied : 1 ≤ pool.slots.countP (fun slot => slot.occupant.isSome) := by
    simpa only [slotAt, Option.isSome_some, ↓reduceIte] using
      (List.boole_getElem_le_countP (p := fun slot : Slot α => slot.occupant.isSome) indexBound)
  omega

end SAL.Choice.Pool
