import SAL.Mvs.Isolation
import SAL.Mvs.Typing

namespace SAL.Mvs

def Cell.type (cell : Cell) : Option Ty := cell.value.map Value.type

@[simp] theorem Scalar.type_ne_must (s : Scalar) : s.type ≠ .must := by cases s <;> simp [Scalar.type]
@[simp] theorem Scalar.type_ne_buffer (s : Scalar) : s.type ≠ .buffer := by cases s <;> simp [Scalar.type]

@[simp] theorem raises_map_ok (f : α → β) (value : α) :
    f <$> (Except.ok value : Raises α) = Except.ok (f value) := rfl

@[simp] theorem raises_bind_ok (value : α) (next : α → Raises β) :
    (Except.ok value >>= next) = next value := rfl

structure LocalResult (op : SlotOp) (heap : Heap) (cell : Cell) (frame : List Cell)
    (replacement pushed : Context) where
  updated : Heap
  replaceCells : List Cell
  pushCells : List Cell
  heapStep : heapSlot op heap cell.ref =
    .ok ⟨updated, replaceCells.map Cell.ref, pushCells.map Cell.ref⟩
  valueStep : valueSlot op () cell.value =
    .ok ⟨(), replaceCells.map Cell.value, pushCells.map Cell.value⟩
  accounts : Accounts updated (pushCells ++ replaceCells ++ frame)
  replaceTypes : replaceCells.map Cell.type = replacement
  pushTypes : pushCells.map Cell.type = pushed

theorem slot_step (h : Accounts heap (cell :: frame))
    (typed : typeSlot op cell.type = some (replacement, pushed)) :
    Nonempty (LocalResult op heap cell frame replacement pushed) := by
  have observed := h.observe
  cases op with
  | take =>
    have active : cell ≠ .moved := by
      intro e
      subst cell
      contradiction
    have shape : typeSlot .take cell.type = some ([none], [cell.type]) := by
      cases cell <;> simp_all [Cell.type, Cell.value, typeSlot]
    rw [shape] at typed
    obtain ⟨rfl, rfl⟩ := Option.some.inj typed
    refine ⟨⟨heap, [.moved], [cell], ?_, ?_, h.neutral (fun key => ?_), rfl, rfl⟩⟩
    · cases cell <;> simp_all [heapSlot, Cell.ref, Cell.value]
    · cases cell <;> simp_all [valueSlot, Cell.value]
    · simp [Cell.claim]
  | copy =>
    cases cell <;> simp [Cell.type, Cell.value, Value.type, typeSlot] at typed
    · obtain ⟨rfl, rfl⟩ := typed
      rename_i value
      refine ⟨⟨heap, [.scalar value], [.scalar value], rfl, rfl,
        h.neutral (fun key => ?_), rfl, rfl⟩⟩
      simp [Cell.claim]
    · obtain ⟨rfl, rfl⟩ := typed
      obtain ⟨updated, step, acct⟩ := h.retainBuffer
      exact ⟨⟨updated, [_], [_], by simp [heapSlot, Cell.ref, step], rfl, acct, rfl, rfl⟩⟩
  | drop =>
    cases cell <;> simp [Cell.type, Cell.value, Value.type, typeSlot] at typed
    · obtain ⟨rfl, rfl⟩ := typed
      exact ⟨⟨heap, [], [], rfl, rfl, h.neutral (by simp [Cell.claim]), rfl, rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := typed
      exact ⟨⟨heap, [], [], rfl, rfl, h.neutral (by simp [Cell.claim]), rfl, rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := typed
      obtain ⟨updated, step, acct⟩ := h.releaseBuffer
      exact ⟨⟨updated, [], [], by simp [heapSlot, heapDrop, Cell.ref, step],
        rfl, acct, rfl, rfl⟩⟩
  | action action =>
    cases action with
    | read =>
      cases cell <;> simp [Cell.type, Cell.value, Value.type, typeSlot] at typed
      all_goals
        obtain ⟨rfl, rfl⟩ := typed
        refine ⟨⟨heap, [_], [], ?_, rfl, h, rfl, rfl⟩⟩
        simp [Cell.ref, Cell.value] at observed
        simp [heapSlot, Cell.ref, observed]
    | edit payload =>
      cases cell <;> simp [Cell.type, Cell.value, Value.type, typeSlot] at typed
      obtain ⟨rfl, rfl⟩ := typed
      obtain ⟨updated, target, step, acct⟩ := h.edit payload
      exact ⟨⟨updated, [.buffer target payload], [], by simp [heapSlot, Cell.ref, step],
        rfl, acct, rfl, rfl⟩⟩
    | take =>
      cases cell <;> simp [Cell.type, Cell.value, Value.type, typeSlot] at typed
      · obtain ⟨rfl, rfl⟩ := typed
        exact ⟨⟨heap, [.moved], [], rfl, rfl, h.neutral (by simp [Cell.claim]), rfl, rfl⟩⟩
      · obtain ⟨rfl, rfl⟩ := typed
        obtain ⟨updated, step, acct⟩ := h.releaseBuffer
        exact ⟨⟨updated, [.moved], [], by simp [heapSlot, Cell.ref, step], rfl,
          acct.neutral (by simp [Cell.claim]), rfl, rfl⟩⟩
      · obtain ⟨rfl, rfl⟩ := typed
        obtain ⟨step, acct⟩ := h.consumeMust
        exact ⟨⟨_, [.moved], [], by simp [heapSlot, Cell.ref, step], rfl,
          acct.neutral (by simp [Cell.claim]), rfl, rfl⟩⟩

end SAL.Mvs
