import SAL.Mvs.Accounts

namespace SAL.Mvs

theorem Accounts.buffer {id : Nat} (h : Accounts heap (.buffer id payload :: slots)) :
    ∃ extra, heap.blocks[id]? = some (.buffer extra payload) ∧
      claims id slots = List.replicate extra (.buffer payload) := by
  have hc := h.exactClaims id
  cases hb : heap.blocks[id]? with
  | none => simp [Cell.claim, hb, blockClaims] at hc
  | some b =>
    cases b with
    | must data => simp [Cell.claim, hb, blockClaims, Block.claims] at hc
    | buffer extra data =>
      simp [Cell.claim, hb, blockClaims, Block.claims, List.replicate_succ] at hc
      obtain ⟨rfl, htail⟩ := hc
      exact ⟨extra, rfl, htail⟩

theorem Accounts.must {id : Nat} (h : Accounts heap (.must id payload :: slots)) :
    heap.blocks[id]? = some (.must payload) ∧ claims id slots = [] := by
  have hc := h.exactClaims id
  cases hb : heap.blocks[id]? with
  | none => simp [Cell.claim, hb, blockClaims] at hc
  | some b =>
    cases b with
    | buffer extra data =>
      simp [Cell.claim, hb, blockClaims, Block.claims, List.replicate_succ] at hc
    | must data =>
      simp [Cell.claim, hb, blockClaims, Block.claims] at hc
      obtain ⟨rfl, htail⟩ := hc
      exact ⟨rfl, htail⟩

theorem Accounts.live {id : Nat} (h : Accounts heap slots) (found : heap.blocks[id]? = some block) :
    id < heap.next := by
  by_cases lt : id < heap.next
  · exact lt
  · have ge : heap.next ≤ id := by omega
    simp [h.fresh id ge] at found

theorem Accounts.observe (h : Accounts heap (cell :: slots)) :
    cell.ref.map heap.observe = cell.value.map Except.ok := by
  cases cell with
  | moved => rfl
  | scalar => rfl
  | buffer id data =>
    obtain ⟨_, found, _⟩ := h.buffer
    simp [Cell.ref, Cell.value, Heap.observe, found]
  | must id data =>
    simp [Cell.ref, Cell.value, Heap.observe, h.must.1]

theorem Accounts.newBuffer (h : Accounts heap slots) (payload : Payload) :
    Accounts (heap.allocate (.buffer 0 payload)) (.buffer heap.next payload :: slots) := by
  apply h.allocate
  · simp [Cell.claim, Block.claims, h.exactClaims, h.fresh _ (Nat.le_refl _), blockClaims]
  · intro key different
    simp [Cell.claim, different]

theorem Accounts.newMust (h : Accounts heap slots) (payload : Payload) :
    Accounts (heap.allocate (.must payload)) (.must heap.next payload :: slots) := by
  apply h.allocate
  · simp [Cell.claim, Block.claims, h.exactClaims, h.fresh _ (Nat.le_refl _), blockClaims]
  · intro key different
    simp [Cell.claim, different]

theorem Accounts.neutral (h : Accounts heap slots)
    (same : ∀ key, claims key other = claims key slots) :
    Accounts heap other :=
  ⟨fun key => (same key).trans (h.exactClaims key), h.fresh⟩

theorem Accounts.retainBuffer {id : Nat} (h : Accounts heap (.buffer id data :: slots)) :
    ∃ updated, heap.retain id = .ok updated ∧
      Accounts updated (.buffer id data :: .buffer id data :: slots) := by
  obtain ⟨extra, found, tail⟩ := h.buffer
  refine ⟨heap.put id (some (.buffer (extra + 1) data)), by simp [Heap.retain, found], h.put (h.live found) ?_ ?_⟩
  · simp [Cell.claim, tail, blockClaims, Block.claims, List.replicate_succ]
  · intro key different
    simp [Cell.claim, different]

theorem Accounts.consumeMust {id : Nat} (h : Accounts heap (.must id data :: slots)) :
    heap.consume id = .ok (heap.put id none) ∧ Accounts (heap.put id none) slots := by
  obtain ⟨found, tail⟩ := h.must
  refine ⟨by simp [Heap.consume, found], h.put (h.live found) tail ?_⟩
  intro key different
  simp [Cell.claim, different]

theorem Accounts.releaseBuffer {id : Nat} (h : Accounts heap (.buffer id data :: slots)) :
    ∃ updated, heap.releaseBuffer id = .ok updated ∧ Accounts updated slots := by
  obtain ⟨extra, found, tail⟩ := h.buffer
  have rest : ∀ key, id ≠ key → claims key slots = claims key (.buffer id data :: slots) := by
    intro key different
    simp [Cell.claim, different]
  cases extra with
  | zero => exact ⟨heap.put id none, by simp [Heap.releaseBuffer, found], h.put (h.live found) tail rest⟩
  | succ extra =>
    exact ⟨heap.put id (some (.buffer extra data)), by simp [Heap.releaseBuffer, found],
      h.put (h.live found) tail rest⟩

end SAL.Mvs
