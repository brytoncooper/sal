import SAL.Mvs.Frames

namespace SAL.Mvs

theorem init_step (h : Accounts heap slots)
    (typed : typeInit initial (slots.map Cell.type) = some result) :
    Nonempty (StepResult (heapBackend.init initial (heap, slots.map Cell.ref))
      (valueBackend.init initial ((), slots.map Cell.value)) result) := by
  cases initial with
  | copy root => exact at_step h typed
  | take root => exact at_step h typed
  | literal value =>
    change some (some value.value.type :: slots.map Cell.type) = some result at typed
    injection typed with eq
    subst result
    cases value with
    | scalar value =>
      exact ⟨⟨heap, .scalar value :: slots, rfl, rfl, h.neutral (by simp [Cell.claim]),
        rfl⟩⟩
    | buffer payload =>
      exact ⟨⟨_, .buffer heap.next payload :: slots, rfl, rfl, h.newBuffer payload, rfl⟩⟩
    | must payload =>
      exact ⟨⟨_, .must heap.next payload :: slots, rfl, rfl, h.newMust payload, rfl⟩⟩

theorem applyArgs_step (h : Accounts heap slots)
    (typed : typeArgs args (slots.map Cell.type) = some result) :
    Nonempty (StepResult (heapBackend.applyArgs args (heap, slots.map Cell.ref))
      (valueBackend.applyArgs args ((), slots.map Cell.value)) result) := by
  induction args generalizing heap slots with
  | nil =>
    change some (slots.map Cell.type) = some result at typed
    exact ⟨⟨heap, slots, rfl, rfl, h, Option.some.inj typed⟩⟩
  | cons arg rest ih =>
    cases argType : typeAt (.action arg.action) arg.root (slots.map Cell.type) with
    | none => simp [typeArgs, argType] at typed
    | some updated =>
      obtain ⟨first⟩ := at_step h argType
      have restType : typeArgs rest (first.cells.map Cell.type) = some result := by
        simpa [typeArgs, argType, first.types] using typed
      obtain ⟨remaining⟩ := ih first.accounts restType
      exact ⟨⟨remaining.heap, remaining.cells,
        by simp [Backend.applyArgs, first.heapEq, remaining.heapEq],
        by simp [Backend.applyArgs, first.valueEq, remaining.valueEq],
        remaining.accounts, remaining.types⟩⟩

theorem args_step (h : Accounts heap slots) (legal : exclusive args = true)
    (typed : typeArgs args (slots.map Cell.type) = some result) :
    Nonempty (StepResult (heapBackend.args args (heap, slots.map Cell.ref))
      (valueBackend.args args ((), slots.map Cell.value)) result) := by
  obtain ⟨step⟩ := applyArgs_step h typed
  exact ⟨⟨step.heap, step.cells,
    by simp [Backend.args, legal, step.heapEq],
    by simp [Backend.args, legal, step.valueEq],
    step.accounts, step.types⟩⟩

theorem condition_step {slots : List Cell}
    (typed : (slots.map Cell.type)[root]? = some (some .bool)) :
    ∃ flag, heapBackend.condition root (heap, slots.map Cell.ref) = .ok flag ∧
      valueBackend.condition root ((), slots.map Cell.value) = .ok flag := by
  rw [List.getElem?_map] at typed
  cases found : slots[root]? with
  | none => simp [found] at typed
  | some cell =>
    have cellType : cell.type = some .bool := by simpa [found] using typed
    cases cell <;> simp [Cell.type, Cell.value, Value.type] at cellType
    rename_i value
    cases value <;> simp [Scalar.type] at cellType
    rename_i flag
    exact ⟨flag, by simp [Backend.condition, found, heapBackend, Cell.ref, Heap.observe] <;> rfl,
      by simp [Backend.condition, found, valueBackend, Cell.value]⟩

end SAL.Mvs
