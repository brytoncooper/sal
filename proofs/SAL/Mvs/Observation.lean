import SAL.Mvs.Simulation

namespace SAL.Mvs

def observeCell (heap : Heap) : Option Ref → Raises (Option Value)
  | none => .ok none
  | some ref => some <$> heap.observe ref

def observeStore (heap : Heap) (slots : Store Ref) : Raises (Store Value) :=
  slots.mapM (observeCell heap)

theorem Accounts.observe_cell (h : Accounts heap slots) (member : cell ∈ slots) :
    observeCell heap cell.ref = .ok cell.value := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem member
  have observed := (h.perm List.perm_middle).observe
  cases cell <;> simp [observeCell, Cell.ref, Cell.value] at observed ⊢
  all_goals simp [observed]

theorem observe_cells {slots : List Cell}
    (h : ∀ cell ∈ slots, observeCell heap cell.ref = .ok cell.value) :
    observeStore heap (slots.map Cell.ref) = .ok (slots.map Cell.value) := by
  induction slots with
  | nil => rfl
  | cons cell slots ih =>
    have head := h cell (by simp)
    have tail := ih (fun c member => h c (List.mem_cons_of_mem _ member))
    simp [observeStore, List.mapM_cons] at tail ⊢
    simp [head, tail]

theorem Accounts.observe_store (h : Accounts heap slots) :
    observeStore heap (slots.map Cell.ref) = .ok (slots.map Cell.value) :=
  observe_cells (fun _ => h.observe_cell)

def Ref.pointsTo (key : Nat) : Ref → Bool
  | .buffer id | .must id => id == key
  | .scalar _ => false

def liveReferences (slots : Store Ref) (key : Nat) : Nat :=
  slots.countP (fun cell => (cell.map (Ref.pointsTo key)).getD false)

theorem claims_length (slots : List Cell) (key : Nat) :
    (claims key slots).length = liveReferences (slots.map Cell.ref) key := by
  induction slots with
  | nil => rfl
  | cons cell slots ih =>
    simp [liveReferences] at ih
    cases cell with
    | moved | scalar =>
      simp [Cell.claim, liveReferences, Cell.ref, Ref.pointsTo, ih]
    | buffer id data | must id data =>
      by_cases equal : id = key <;>
        simp [Cell.claim, liveReferences, Cell.ref, Ref.pointsTo, equal, ih,
          Nat.add_comm]

theorem Accounts.refcount (h : Accounts heap slots) (key : Nat) :
    liveReferences (slots.map Cell.ref) key = (heap.blocks[key]?.map Block.rc).getD 0 := by
  rw [← claims_length, h.exactClaims key]
  cases found : heap.blocks[key]? with
  | none => rfl
  | some block => cases block <;> simp [blockClaims, Block.claims, Block.rc]

theorem Accounts.noBlocks (h : Accounts heap slots) (empty : ∀ key, claims key slots = []) :
    heap.blocks = ∅ := by
  apply Std.ExtTreeMap.ext_getElem?
  intro key
  have e := (h.exactClaims key).symm.trans (empty key)
  cases found : heap.blocks[key]? with
  | none => simp
  | some block =>
    cases block <;> simp [found, blockClaims, Block.claims] at e

theorem claims_closed (typed : ClosedPost returned (slots.map Cell.type)) :
    ∀ key, claims key slots = [] := by
  intro key
  cases returned with
  | false =>
    change slots.map Cell.type = [] at typed
    simp [List.map_eq_nil_iff.mp typed, claims]
  | true =>
    change slots.map Cell.type = [some .int] ∨ slots.map Cell.type = [some .bool] at typed
    rcases typed with typed | typed
    all_goals
      obtain ⟨cell, rest, rfl, cellType, restType⟩ := List.map_eq_cons_iff.mp typed
      have gone := List.map_eq_nil_iff.mp restType
      subst rest
      cases cell <;> simp [Cell.type, Cell.value, Value.type] at cellType
      simp [Cell.claim, claims]

end SAL.Mvs
