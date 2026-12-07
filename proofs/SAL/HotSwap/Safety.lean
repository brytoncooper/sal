import SAL.HotSwap.Steps
import SAL.HotSwap.CallProof
import SAL.HotSwap.SwapProof
import SAL.HotSwap.RollbackProof
import SAL.HotSwap.RetireProof

namespace SAL.HotSwap

private theorem step_preserves (wellFormed : WellFormed state) (step : SwapStep state next) :
    WellFormed next ∧ (mustLedger state).Perm (mustLedger next) ∧
    (∀ id ∈ state.freedCodes, id ∈ next.freedCodes) := by
  cases step with
  | enter success =>
    obtain ⟨valid, conserved, freedEq⟩ := enterCall_preserves wellFormed success
    exact ⟨valid, conserved, fun id freed => freedEq ▸ freed⟩
  | finish success =>
    obtain ⟨valid, conserved, freedEq⟩ := finishCall_preserves wellFormed success
    exact ⟨valid, conserved, fun id freed => freedEq ▸ freed⟩
  | swap success =>
    obtain ⟨valid, hMust, hFreed⟩ := applySwap_preserves wellFormed success
    exact ⟨valid, hMust ▸ List.Perm.refl _, fun _ freed => hFreed ▸ freed⟩
  | retire success =>
    exact retireCode_preserves wellFormed success

theorem steps_preserve (wellFormed : WellFormed initial) (steps : SwapSteps initial next) :
    WellFormed next ∧ (mustLedger initial).Perm (mustLedger next) ∧
    (∀ id ∈ initial.freedCodes, id ∈ next.freedCodes) := by
  induction steps with
  | refl => exact ⟨wellFormed, List.Perm.refl _, fun _ freed => freed⟩
  | tail _ step induction =>
    obtain ⟨valid, conserved, freed⟩ := step_preserves induction.1 step
    exact ⟨valid, induction.2.1.trans conserved, fun id member => freed id (induction.2.2 id member)⟩

theorem hotswap_epoch_code_safety (wellFormed : WellFormed initial)
    (steps : SwapSteps initial next) :
    CodeSafe next ∧
    (∀ id ∈ initial.freedCodes, id ∈ next.freedCodes) ∧
    (∀ id ∈ next.freedCodes,
      retireCode next id = .error .doubleFreeCode ∧ executeCode next id = .error .codeUseAfterFree) := by
  obtain ⟨valid, _, monotonic⟩ := steps_preserve wellFormed steps
  exact ⟨valid.codeSafe, monotonic, fun _ freed => ⟨retireCode_doubleFree freed, executeCode_freed freed⟩⟩

theorem hotswap_must_conservation (wellFormed : WellFormed initial)
    (steps : SwapSteps initial next) :
    (mustLedger next).Nodup ∧
    ∀ id, (mustLedger next).count id = if id ∈ mustLedger initial then 1 else 0 := by
  obtain ⟨valid, ledger, _⟩ := steps_preserve wellFormed steps
  exact ⟨valid.mustUnique, fun id => (ledger.count_eq id).symm.trans wellFormed.mustUnique.count⟩

end SAL.HotSwap
