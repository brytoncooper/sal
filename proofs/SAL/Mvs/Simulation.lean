import SAL.Mvs.Steps

namespace SAL.Mvs

structure Simulation (heap : Heap) (slots : List Cell) (program : Program) (post : Post) where
  returned : Bool
  finalHeap : Heap
  finalSlots : List Cell
  heapEval : evalHeap program (heap, slots.map Cell.ref) =
    .ok ⟨returned, finalHeap, finalSlots.map Cell.ref⟩
  valueEval : evalValue program (slots.map Cell.value) =
    .ok ⟨returned, (), finalSlots.map Cell.value⟩
  accounts : Accounts finalHeap finalSlots
  postHolds : post returned (finalSlots.map Cell.type)

theorem simulate (h : Accounts heap slots)
    (typed : WellTyped (slots.map Cell.type) program post) :
    Nonempty (Simulation heap slots program post) := by
  induction program generalizing heap slots post with
  | done =>
    exact ⟨⟨false, heap, slots, rfl, rfl, h, typed⟩⟩
  | bind initial body ih =>
    obtain ⟨_, initialType, bodyType⟩ := typed
    obtain ⟨entered⟩ := init_step h initialType
    rw [← entered.types] at bodyType
    obtain ⟨bodyResult⟩ := ih entered.accounts bodyType
    obtain ⟨_, exitType, postHolds⟩ := bodyResult.postHolds
    obtain ⟨exited⟩ := at_step bodyResult.accounts exitType
    refine ⟨⟨bodyResult.returned, exited.heap, exited.cells, ?_, ?_, exited.accounts, ?_⟩⟩
    · have bodyEval := bodyResult.heapEval
      simp only [evalHeap] at bodyEval
      simp [evalHeap, Backend.eval, entered.heapEq, bodyEval, exited.heapEq]
    · change valueBackend.eval (.bind initial body) _ = _
      have bodyEval := bodyResult.valueEval
      simp [evalValue] at bodyEval
      simp [Backend.eval, entered.valueEq, bodyEval, exited.valueEq]
    · simpa only [exited.types] using postHolds
  | call args next ih =>
    obtain ⟨legal, _, argsType, nextType⟩ := typed
    obtain ⟨entered⟩ := args_step h legal argsType
    rw [← entered.types] at nextType
    obtain ⟨rest⟩ := ih entered.accounts nextType
    exact ⟨⟨rest.returned, rest.finalHeap, rest.finalSlots,
      by simpa [evalHeap, Backend.eval, entered.heapEq] using rest.heapEval,
      by simpa [evalValue, Backend.eval, entered.valueEq] using rest.valueEval,
      rest.accounts, rest.postHolds⟩⟩
  | branch root yes no ihYes ihNo =>
    obtain ⟨conditionType, yesType, noType⟩ := typed
    obtain ⟨flag, heapFlag, valueFlag⟩ := condition_step (heap := heap) conditionType
    cases flag with
    | false =>
      obtain ⟨rest⟩ := ihNo h noType
      exact ⟨⟨rest.returned, rest.finalHeap, rest.finalSlots,
        by simpa [evalHeap, Backend.eval, heapFlag] using rest.heapEval,
        by simpa [evalValue, Backend.eval, valueFlag] using rest.valueEval,
        rest.accounts, rest.postHolds⟩⟩
    | true =>
      obtain ⟨rest⟩ := ihYes h yesType
      exact ⟨⟨rest.returned, rest.finalHeap, rest.finalSlots,
        by simpa [evalHeap, Backend.eval, heapFlag] using rest.heapEval,
        by simpa [evalValue, Backend.eval, valueFlag] using rest.valueEval,
        rest.accounts, rest.postHolds⟩⟩
  | ret root =>
    obtain ⟨_, exitType, postHolds⟩ := typed
    obtain ⟨exited⟩ := at_step h exitType
    exact ⟨⟨true, exited.heap, exited.cells,
      by simp [evalHeap, Backend.eval, exited.heapEq],
      by simp [evalValue, Backend.eval, exited.valueEq],
      exited.accounts, by simpa only [exited.types] using postHolds⟩⟩

end SAL.Mvs
