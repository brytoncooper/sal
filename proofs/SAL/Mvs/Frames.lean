import SAL.Mvs.LocalProof

namespace SAL.Mvs

theorem splitSlot_map (f : α → β) (slots : List α) (root : Nat) :
    splitSlot (slots.map f) root =
      (splitSlot slots root).map (fun (before, cell, after) =>
        (before.map f, f cell, after.map f)) := by
  induction slots generalizing root with
  | nil => rfl
  | cons head tail ih =>
    cases root with
    | zero => rfl
    | succ root =>
      simp only [List.map_cons, splitSlot, ih]
      cases splitSlot tail root <;> rfl

theorem splitSlot_lookup (slots : List α) (root : Nat) :
    (splitSlot slots root).map (fun (_, cell, _) => cell) = slots[root]? := by
  induction slots generalizing root with
  | nil => cases root <;> rfl
  | cons head tail ih =>
    cases root with
    | zero => rfl
    | succ root =>
      simp only [splitSlot, List.getElem?_cons_succ, ← ih]
      cases splitSlot tail root <;> rfl

theorem splitSlot_frame {slots : List α}
    (found : splitSlot slots root = some (before, cell, after)) :
    slots = before ++ cell :: after := by
  induction slots generalizing root before with
  | nil => cases root <;> contradiction
  | cons head tail ih =>
    cases root with
    | zero =>
      simp [splitSlot] at found
      obtain ⟨rfl, rfl, rfl⟩ := found
      rfl
    | succ root =>
      cases h : splitSlot tail root with
      | none => simp [splitSlot, h] at found
      | some focused =>
        obtain ⟨left, value, right⟩ := focused
        simp [splitSlot, h] at found
        obtain ⟨rfl, rfl, rfl⟩ := found
        exact congrArg (head :: ·) (ih h)

structure StepResult (heapStep : Raises (Heap × Store Ref))
    (valueStep : Raises (Unit × Store Value)) (context : Context) where
  heap : Heap
  cells : List Cell
  heapEq : heapStep = .ok (heap, cells.map Cell.ref)
  valueEq : valueStep = .ok ((), cells.map Cell.value)
  accounts : Accounts heap cells
  types : cells.map Cell.type = context

theorem at_step (h : Accounts heap slots)
    (typed : typeAt op root (slots.map Cell.type) = some result) :
    Nonempty (StepResult (heapBackend.at op root (heap, slots.map Cell.ref))
      (valueBackend.at op root ((), slots.map Cell.value)) result) := by
  cases found : splitSlot slots root with
  | none => simp [typeAt, splitSlot_map, found] at typed
  | some focused =>
    obtain ⟨before, cell, after⟩ := focused
    have whole := splitSlot_frame found
    have acct : Accounts heap (cell :: (before ++ after)) :=
      h.perm (whole ▸ List.perm_middle)
    cases step : typeSlot op cell.type with
    | none => simp [typeAt, splitSlot_map, found, step] at typed
    | some effect =>
      obtain ⟨replacement, pushed⟩ := effect
      have resultEq : pushed ++ before.map Cell.type ++ replacement ++ after.map Cell.type =
          result := by simpa [typeAt, splitSlot_map, found, step] using typed
      obtain ⟨localStep⟩ := slot_step acct step
      refine ⟨⟨localStep.updated, localStep.pushCells ++ before ++ localStep.replaceCells ++ after,
        ?_, ?_, ?_, ?_⟩⟩
      · simp [Backend.at, atRoot, splitSlot_map, found, heapBackend, localStep.heapStep]
      · simp [Backend.at, atRoot, splitSlot_map, found, valueBackend, localStep.valueStep]
      · apply localStep.accounts.perm
        have swapped := (List.perm_append_comm (l₁ := localStep.replaceCells) (l₂ := before))
        simpa only [List.append_assoc] using (swapped.append_right after).append_left
          localStep.pushCells
      · simpa [List.map_append, localStep.replaceTypes, localStep.pushTypes] using resultEq

end SAL.Mvs
