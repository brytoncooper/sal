import SAL.Mvs.Resources

namespace SAL.Mvs

/-- Two-branch CoW postcondition: unique ownership (`otherRefs = 0`, i.e. `rc = 1`)
    mutates in place with zero allocation; shared ownership (`otherRefs = k + 1`,
    i.e. `rc > 1`) allocates a fresh clone and decrements the shared block. -/
def IsolateSpec (heap isolated : Heap) (id target : Nat)
    (payload : Payload) (otherRefs : Nat) : Prop :=
  (otherRefs = 0 → target = id ∧ isolated = heap ∧ isolated.next = heap.next) ∧
  (∀ k, otherRefs = k + 1 →
    target = heap.next ∧ target ≠ id ∧ isolated.next = heap.next + 1 ∧
    isolated.blocks[id]? = some (.buffer k payload))

/-- Isolation keeps the old payload, with exactly one reference at the
    target. Only the physical owner of that reference can write there. -/
theorem Accounts.isolate {id : Nat} (h : Accounts heap (.buffer id old :: frame)) :
    ∃ isolated target, heap.isolate id = .ok (isolated, target) ∧
      Accounts isolated (.buffer target old :: frame) ∧
      isolated.blocks[target]? = some (.buffer 0 old) ∧ claims target frame = [] ∧
      IsolateSpec heap isolated id target old (claims id frame).length := by
  obtain ⟨extra, found, tail⟩ := h.buffer
  cases extra with
  | zero =>
    refine ⟨heap, id, by simp [Heap.isolate, found], h, found, tail, ?_⟩
    exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun k hk => by simp [tail] at hk⟩
  | succ extra =>
    let released := heap.put id (some (.buffer extra old))
    have rest : Accounts released frame := by
      apply h.put (h.live found) tail
      intro key different
      simp [Cell.claim, different]
    let isolated := released.allocate (.buffer 0 old)
    have account : Accounts isolated (.buffer heap.next old :: frame) := rest.newBuffer old
    have lookup : isolated.blocks[heap.next]? = some (.buffer 0 old) := by
      simp [isolated, released, Heap.put]
    have empty : claims heap.next frame = [] := by
      have fresh : released.blocks[heap.next]? = none := rest.fresh _ (Nat.le_refl released.next)
      simpa [fresh, blockClaims] using rest.exactClaims heap.next
    have ne : heap.next ≠ id := Nat.ne_of_gt (h.live found)
    have shared : isolated.blocks[id]? = some (.buffer extra old) := by
      simp [isolated, released, Heap.put, ne]
    refine ⟨isolated, heap.next, by simp [Heap.isolate, found, isolated, released],
      account, lookup, empty, ?_⟩
    refine ⟨fun h0 => by simp [tail] at h0, fun k hk => ?_⟩
    have eq : extra = k := by simpa [tail] using hk
    subst eq
    exact ⟨rfl, ne, rfl, shared⟩

theorem Accounts.edit {id : Nat} (h : Accounts heap (.buffer id old :: frame))
    (payload : Payload) :
    ∃ updated target, heap.edit id payload = .ok (updated, target) ∧
      Accounts updated (.buffer target payload :: frame) := by
  obtain ⟨isolated, target, isolatedEq, account, found, empty, _⟩ := h.isolate
  refine ⟨isolated.put target (some (.buffer 0 payload)), target, ?_,
    account.put (account.live found) ?_ ?_⟩
  · simp [Heap.edit, isolatedEq] <;> rfl
  · simp [Cell.claim, empty, blockClaims, Block.claims]
  · intro key different
    simp [Cell.claim, different]

end SAL.Mvs
