import SAL.Safety
import SAL.HostReadProof

/-! Phase F1 models a terminating, first-order expression core with wrapping I64
units and ordered host observations. -/

namespace SAL

/-- Big-step progress and preservation, including ownership of a returned obligation. -/
theorem type_soundness (typing : HasType budget input expr ty output)
    (state : StateTyped store ledger input) :
    ∃ result, eval expr store ledger = .ok result ∧
      result.value.type = ty ∧ result.value.Valid ∧
      result.store.context = output ∧ result.store.Valid ∧
      result.ledger.Balanced result.store (hold (fun _ => 0) result.value) := by
  obtain ⟨result, proof⟩ := sound_eval typing state.context_eq state.valid state.balanced
  exact ⟨result, proof.runs, proof.typed, proof.valueValid, proof.context_eq, proof.storeValid,
    proof.balanced⟩

theorem effect_soundness (typing : HasType budget input expr ty output)
    (state : StateTyped store ledger input) :
    ∃ result, eval expr store ledger = .ok result ∧
      ∀ event ∈ result.trace, event.effect ∈ budget := by
  obtain ⟨result, proof⟩ := sound_eval typing state.context_eq state.valid state.balanced
  refine ⟨result, proof.runs, ?_⟩
  intro event member
  obtain ⟨entry, found, rfl⟩ := List.mem_map.mp member
  exact (proof.audit entry found).1

/-- A pure expression is host-independent across arbitrary host oracles and initial host
    states: `evalHost` returns the exact same value, store, and ledger as `eval`, emits an
    empty trace, and leaves both host states untouched (see also `pure_hostExpr_determinism`). -/
theorem pure_determinism (typing : HasType [] input expr ty output)
    (state : StateTyped store ledger input)
    (host₁ host₂ : HostEnv) (h₁ h₂ : Nat) :
    ∃ result r₁ r₂,
      eval expr store ledger = .ok result ∧
      evalHost host₁ h₁ expr store ledger = .ok r₁ ∧
      evalHost host₂ h₂ expr store ledger = .ok r₂ ∧
      r₁.value = result.value ∧ r₁.store = result.store ∧ r₁.ledger = result.ledger ∧
      r₁.value = r₂.value ∧ r₁.store = r₂.store ∧ r₁.ledger = r₂.ledger ∧
      result.trace = [] ∧ r₁.trace = [] ∧ r₂.trace = [] ∧
      r₁.hostState = h₁ ∧ r₂.hostState = h₂ := by
  obtain ⟨result, proof⟩ := sound_eval typing state.context_eq state.valid state.balanced
  have auditEmpty : result.audit = [] := by
    cases audit : result.audit with
    | nil => rfl
    | cons entry _ =>
      have impossible := (proof.audit entry (audit ▸ List.mem_cons_self)).1
      simp at impossible
  have hRun₁ := evalHost_of_eval_pure host₁ h₁ proof.runs auditEmpty
  have hRun₂ := evalHost_of_eval_pure host₂ h₂ proof.runs auditEmpty
  exact ⟨result, _, _, proof.runs, hRun₁, hRun₂, rfl, rfl, rfl, rfl, rfl, rfl,
    by simp [Result.trace, auditEmpty], rfl, rfl, rfl, rfl⟩

/-- This is a direct sink-payload property. The audit retains the source value's label. -/
theorem secret_sink_nonflow (typing : HasType budget input expr ty output)
    (state : StateTyped store ledger input) :
    ∃ result, eval expr store ledger = .ok result ∧
      ∀ entry ∈ result.audit, entry.effect.isSink = true → entry.argument.type.secret = false := by
  obtain ⟨result, proof⟩ := sound_eval typing state.context_eq state.valid state.balanced
  refine ⟨result, proof.runs, ?_⟩
  intro entry member sink
  have allowed := (proof.audit entry member).2
  cases tagged : entry.argument.type.secret
  · rfl
  · simp [Effect.accepts, sink, tagged] at allowed

/-- Total obligation accounting: pre-existing live and freshly allocated IDs are
    consumed once; already-spent and unallocated IDs are never consumed. -/
theorem linear_must_total_conservation (typing : HasType budget input expr ty output)
    (state : StateTyped store ledger input) (closed : output.NoLiveMust)
    (returnsCopy : ty.copyable = true) :
    ∃ result consumed, eval expr store ledger = .ok result ∧
      ledger.next ≤ result.ledger.next ∧ result.ledger.spent = consumed ++ ledger.spent ∧
      ∀ id, consumed.count id =
        if id < ledger.next then Store.owns id store
        else if id < result.ledger.next then 1 else 0 := by
  obtain ⟨result, proof⟩ := sound_eval typing state.context_eq state.valid state.balanced
  obtain ⟨advances, consumed, journal⟩ := proof.ledgerExtends
  refine ⟨result, consumed, proof.runs, advances, journal, fun id => ?_⟩
  have previous := state.balanced id
  have final := proof.balanced id
  have noSlot := Store.closed_owns (proof.context_eq ▸ closed) id
  have noReturn := result.value.owns_eq_zero (proof.typed ▸ returnsCopy) id
  simp [hold, noSlot, noReturn, journal, List.count_append] at previous final
  by_cases hOld : id < ledger.next
  · have hAlloc : id < result.ledger.next := Nat.lt_of_lt_of_le hOld advances
    simp [hOld, hAlloc] at previous final ⊢; omega
  · by_cases hAlloc : id < result.ledger.next
    all_goals simp [hOld, hAlloc] at previous final ⊢; omega

/-- Fresh-allocation specialization of `linear_must_total_conservation`. -/
theorem linear_must_conservation (typing : HasType budget input expr ty output)
    (state : StateTyped store ledger input) (closed : output.NoLiveMust)
    (returnsCopy : ty.copyable = true) :
    ∃ result consumed, eval expr store ledger = .ok result ∧
      ledger.next ≤ result.ledger.next ∧ result.ledger.spent = consumed ++ ledger.spent ∧
      ∀ id, ledger.next ≤ id → id < result.ledger.next → consumed.count id = 1 := by
  obtain ⟨result, consumed, runs, advances, journal, total⟩ :=
    linear_must_total_conservation typing state closed returnsCopy
  refine ⟨result, consumed, runs, advances, journal, fun id fresh alloc => ?_⟩
  simpa [show ¬ id < ledger.next by omega, alloc] using total id

/-- The target evaluator produces the same machine value and ordered host events. -/
theorem erasure_preserves_semantics (typing : HasType budget input expr ty output)
    (state : StateTyped store ledger input) :
    ∃ result, eval expr store ledger = .ok result ∧
      evalErased (erase expr) store.erase = .ok (result.value.erase, result.trace) := by
  obtain ⟨result, proof⟩ := sound_eval typing state.context_eq state.valid state.balanced
  exact ⟨result, proof.runs, proof.erasedEval⟩

end SAL
