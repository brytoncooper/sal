import SAL.Invariants

namespace SAL

theorem Store.lookup_typed {store : Store} {slot : Nat} (found : (Store.context store)[slot]? = some (some ty)) :
    ∃ value, store[slot]? = some (some value) ∧ value.type = ty := by
  simp only [Store.context, List.getElem?_map] at found
  cases raw : store[slot]? with
  | none => simp [raw] at found
  | some entry =>
    cases entry with
    | none => simp [raw] at found
    | some value => exact ⟨value, rfl, by simpa [raw] using found⟩

theorem Store.context_set_none :
    Store.context (store.set slot none) = (Store.context store).set slot none := by
  simp [Store.context]

theorem Store.valid_set_none (valid : Store.Valid store) : Store.Valid (store.set slot none) := by
  induction store generalizing slot with
  | nil => exact valid
  | cons head rest ih =>
    cases slot with
    | zero =>
      intro value member
      exact valid value (List.mem_cons_of_mem _ (by simpa using member))
    | succ slot =>
      intro value member
      simp only [List.set_cons_succ, List.mem_cons] at member
      exact member.elim (fun same => valid value (List.mem_cons.mpr (.inl same)))
        (ih (fun v h => valid v (List.mem_cons_of_mem _ h)) value)

theorem Store.owns_set_none (found : store[slot]? = some (some value)) (id : Nat) :
    Store.owns id store = Store.owns id (store.set slot none) + value.owns id := by
  induction store generalizing slot with
  | nil => simp at found
  | cons head rest ih =>
    cases slot with
    | zero =>
      simp at found
      subst head
      simp [Store.owns, Nat.add_comm]
    | succ slot =>
      simp only [List.getElem?_cons_succ] at found
      simp only [Store.owns, List.set_cons_succ]
      rw [ih found, Nat.add_assoc]

theorem Store.erased_lookup {store : Store} {slot : Nat} (found : store[slot]? = some (some value)) :
    (Store.erase store)[slot]? = some value.erase := by
  simp [Store.erase, found]

theorem Store.erased_take {store : Store} {slot ticket : Nat}
    (found : store[slot]? = some (some (.resource name ticket))) :
    Store.erase (store.set slot none) = Store.erase store := by
  induction store generalizing slot with
  | nil => simp at found
  | cons head rest ih =>
    cases slot with
    | zero =>
      simp at found
      subst head
      rfl
    | succ slot =>
      change _ :: Store.erase (rest.set slot none) = _ :: Store.erase rest
      rw [ih (by simpa using found)]

theorem Store.leave_typed (typed : Store.context store = slot :: output)
    (valid : Store.Valid store) (safe : slot.all Ty.copyable = true) :
    ∃ rest top, store = top :: rest ∧ leaveScope store = .ok rest ∧
      Store.context rest = output ∧ Store.Valid rest ∧
      ∀ id, Store.owns id store = Store.owns id rest := by
  cases store with
  | nil => simp [Store.context] at typed
  | cons top rest =>
    simp only [Store.context, List.map_cons, List.cons.injEq] at typed
    refine ⟨rest, top, rfl, ?_, typed.2, ?_, ?_⟩
    · cases top with
      | none => rfl
      | some value =>
        have copy : value.type.copyable = true := by simpa [← typed.1] using safe
        simp [leaveScope, copy]
    · intro value member
      exact valid value (List.mem_cons_of_mem _ member)
    · intro id
      cases top with
      | none => simp [Store.owns]
      | some value =>
        have copy : value.type.copyable = true := by simpa [← typed.1] using safe
        simp [Store.owns, value.owns_eq_zero copy]

end SAL
