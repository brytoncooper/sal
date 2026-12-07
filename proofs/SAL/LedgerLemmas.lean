import SAL.StoreLemmas

namespace SAL

theorem Ledger.take_balanced {ledger : Ledger} {slot : Nat} (balanced : ledger.Balanced store frame)
    (found : store[slot]? = some (some value)) :
    ledger.Balanced (store.set slot none) (hold frame value) := by
  intro id
  have h := balanced id
  rw [Store.owns_set_none found id] at h
  simpa only [hold, Nat.add_left_comm, Nat.add_assoc] using h

theorem Ledger.allocate_balanced {ledger : Ledger} (balanced : ledger.Balanced store frame) :
    ({ ledger with next := ledger.next + 1 } : Ledger).Balanced store
      (hold frame (.resource name ledger.next)) := by
  intro id
  have h := balanced id
  by_cases same : id = ledger.next
  · simp [hold, Value.owns, same] at h ⊢
    omega
  · have bound : id < ledger.next + 1 ↔ id < ledger.next := by omega
    simpa [hold, Value.owns, same, bound] using h

theorem Ledger.consume_balanced {ledger : Ledger} (balanced : ledger.Balanced store (hold frame (.resource name ticket))) :
    ∃ after, ledger.consume ticket = .ok after ∧ after.Balanced store frame ∧ ledger.Extends after := by
  have atTicket := balanced ticket
  simp [hold, Value.owns] at atTicket
  have allocated : ticket < ledger.next := by
    by_cases inRange : ticket < ledger.next
    · exact inRange
    · simp [inRange] at atTicket
  have fresh : ticket ∉ ledger.spent := by
    intro member
    have positive := List.count_pos_iff.mpr member
    simp [allocated] at atTicket
    omega
  refine ⟨{ ledger with spent := ticket :: ledger.spent }, ?_, ?_, ⟨Nat.le_refl _, [ticket], rfl⟩⟩
  · simp [Ledger.consume, show ¬ ticket ≥ ledger.next by omega, fresh]
  · intro id
    have h := balanced id
    by_cases same : id = ticket
    · subst id
      simp [hold, Value.owns] at h
      simp
      omega
    · simpa [hold, Value.owns, same, List.count_cons_of_ne (Ne.symm same)] using h

end SAL
