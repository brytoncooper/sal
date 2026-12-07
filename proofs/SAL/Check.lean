import SAL.Check.Sound
import SAL.Check.Complete
import SAL.Check.Examples
import SAL.CoreSoundness

namespace SAL

theorem check_iff_hasType :
    check budget input expr = .ok (ty, output) ↔ HasType budget input expr ty output :=
  ⟨check_sound, check_complete⟩

/-- A successful compile carries the source and erased execution guarantees
    for the same result. Complete consumption applies at a closed return boundary. -/
theorem compile_checked_sound
    (compiled : compileChecked budget input expr = .ok (ty, output, erased))
    (state : StateTyped store ledger input) :
    ∃ result, eval expr store ledger = .ok result ∧
      evalErased erased store.erase = .ok (result.value.erase, result.trace) ∧
      (∀ event ∈ result.trace, event.effect ∈ budget) ∧
      (∀ entry ∈ result.audit, entry.effect.isSink = true → entry.argument.type.secret = false) ∧
      (output.NoLiveMust → ty.copyable = true →
        ∃ consumed, ledger.next ≤ result.ledger.next ∧
          result.ledger.spent = consumed ++ ledger.spent ∧
          ∀ id, consumed.count id =
            if id < ledger.next then Store.owns id store
            else if id < result.ledger.next then 1 else 0) := by
  simp only [compileChecked, Check.bind_eq_ok, pure_except, Except.ok.injEq,
    Prod.mk.injEq] at compiled
  obtain ⟨⟨_, _⟩, accepted, rfl, rfl, rfl⟩ := compiled
  have typing := check_sound accepted
  obtain ⟨result, proof⟩ := sound_eval typing state.context_eq state.valid state.balanced
  refine ⟨result, proof.runs, proof.erasedEval, ?_, ?_, ?_⟩
  · intro event member
    obtain ⟨entry, found, rfl⟩ := List.mem_map.mp member
    exact (proof.audit entry found).1
  · intro entry member sink
    have safe := (proof.audit entry member).2
    simp only [Effect.accepts, Bool.and_eq_true, Bool.not_eq_true'] at safe
    simpa [sink] using safe.2
  · intro closed returnsCopy
    obtain ⟨other, consumed, runs, advances, journal, total⟩ :=
      linear_must_total_conservation typing state closed returnsCopy
    have same : other = result := Except.ok.inj (runs.symm.trans proof.runs)
    subst other
    exact ⟨consumed, advances, journal, total⟩

/-- A closed compile verifies `output = []` and `ty.copyable = true`, delivering
    unconditional obligation conservation alongside type, effect, secret, and erasure soundness. -/
theorem compile_closed_sound
    (compiled : compileClosed budget expr = .ok (ty, erased))
    (state : StateTyped store ledger []) :
    ∃ result consumed, eval expr store ledger = .ok result ∧
      result.value.type = ty ∧ result.value.Valid ∧
      result.store.context = [] ∧ result.store.Valid ∧
      evalErased erased store.erase = .ok (result.value.erase, result.trace) ∧
      (∀ event ∈ result.trace, event.effect ∈ budget) ∧
      (∀ entry ∈ result.audit, entry.effect.isSink = true → entry.argument.type.secret = false) ∧
      ledger.next ≤ result.ledger.next ∧
      result.ledger.spent = consumed ++ ledger.spent ∧
      (∀ id, consumed.count id =
        if id < ledger.next then Store.owns id store
        else if id < result.ledger.next then 1 else 0) ∧
      (∀ id, ledger.next ≤ id → id < result.ledger.next → consumed.count id = 1) := by
  simp only [compileClosed, Check.bind_eq_ok, Check.require_ok, exists_const, pure_except,
    Except.ok.injEq, Prod.mk.injEq] at compiled
  obtain ⟨⟨_, _, _⟩, checked, rfl, copy, rfl, rfl⟩ := compiled
  simp only [compileChecked, Check.bind_eq_ok, pure_except, Except.ok.injEq,
    Prod.mk.injEq] at checked
  obtain ⟨⟨_, _⟩, accepted, rfl, rfl, rfl⟩ := checked
  have typing := check_sound accepted
  obtain ⟨result, proof⟩ := sound_eval typing state.context_eq state.valid state.balanced
  have closed : Context.NoLiveMust [] := fun _ h => nomatch h
  obtain ⟨other, consumed, runs, advances, journal, total⟩ :=
    linear_must_total_conservation typing state closed copy
  have same : other = result := Except.ok.inj (runs.symm.trans proof.runs)
  subst other
  refine ⟨result, consumed, proof.runs, proof.typed, proof.valueValid, proof.context_eq,
    proof.storeValid, proof.erasedEval, ?_, ?_, advances, journal, total, ?_⟩
  · intro event member
    obtain ⟨entry, found, rfl⟩ := List.mem_map.mp member
    exact (proof.audit entry found).1
  · intro entry member sink
    have safe := (proof.audit entry member).2
    simp only [Effect.accepts, Bool.and_eq_true, Bool.not_eq_true'] at safe
    simpa [sink] using safe.2
  · intro id fresh alloc
    simpa [show ¬ id < ledger.next by omega, alloc] using total id

end SAL
