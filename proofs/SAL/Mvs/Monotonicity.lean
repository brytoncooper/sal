import SAL.Mvs.Accounts

namespace SAL.Mvs

/-- Monotonicity and immutability of heap evolution: the allocator watermark
    never decreases, freed/unused IDs below `next` are never reused, and live
    `.must` blocks never change payload or kind. -/
structure HeapEvolves (before after : Heap) : Prop where
  nextMono : before.next ≤ after.next
  noReuse : ∀ id, id < before.next →
    before.blocks[id]? = none → after.blocks[id]? = none
  mustImmutable : ∀ id payload block, id < before.next →
    before.blocks[id]? = some (.must payload) →
    after.blocks[id]? = some block →
    block = .must payload

theorem HeapEvolves.refl (h : Heap) : HeapEvolves h h :=
  ⟨Nat.le_refl _, fun _ _ hn => hn, fun _ _ _ _ h1 h2 => Option.some.inj (h2.symm.trans h1)⟩

theorem HeapEvolves.trans (h12 : HeapEvolves h1 h2) (h23 : HeapEvolves h2 h3) :
    HeapEvolves h1 h3 := by
  refine ⟨Nat.le_trans h12.nextMono h23.nextMono, fun id lt hnone =>
    h23.noReuse id (Nat.lt_of_lt_of_le lt h12.nextMono) (h12.noReuse id lt hnone),
    fun id payload block lt h1m h3b => ?_⟩
  cases h2b : h2.blocks[id]? with
  | none =>
    have := h23.noReuse id (Nat.lt_of_lt_of_le lt h12.nextMono) h2b
    simp [this] at h3b
  | some mid =>
    have eq := h12.mustImmutable id payload mid lt h1m h2b
    subst eq
    exact h23.mustImmutable id payload block (Nat.lt_of_lt_of_le lt h12.nextMono) h2b h3b

theorem HeapEvolves.allocate (h : Heap) (b : Block) : HeapEvolves h (h.allocate b) := by
  refine ⟨Nat.le_succ _, fun id lt hnone => ?_, fun id payload block lt hm hb => ?_⟩
  · have ne : h.next ≠ id := Nat.ne_of_gt lt
    simpa [ne] using hnone
  · have ne : h.next ≠ id := Nat.ne_of_gt lt
    simp [ne, hm] at hb
    exact hb.symm

theorem HeapEvolves.erase (h : Heap) (id : Nat) : HeapEvolves h (h.put id none) := by
  refine ⟨Nat.le_refl _, fun k _ hnone => ?_, fun k payload block _ hm hb => ?_⟩
  · by_cases e : id = k <;> simp [e, hnone]
  · by_cases e : id = k
    · simp [e] at hb
    · simp [e, hm] at hb
      exact hb.symm

theorem HeapEvolves.updateBuffer (h : Heap) {id e : Nat} {p : Payload}
    (buf : h.blocks[id]? = some (.buffer e p)) (b : Block) :
    HeapEvolves h (h.put id (some b)) := by
  refine ⟨Nat.le_refl _, fun k _ hnone => ?_, fun k payload block _ hm hb => ?_⟩
  · have ne : id ≠ k := fun eq => by subst eq; simp [buf] at hnone
    simpa [ne] using hnone
  · have ne : id ≠ k := fun eq => by subst eq; simp [buf] at hm
    simp [ne, hm] at hb
    exact hb.symm

theorem except_bind_ok {x : Raises α} {f : α → Raises β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem releaseBuffer_evolves {id : Nat} (h : Heap.releaseBuffer heap id = .ok heap') :
    HeapEvolves heap heap' := by
  unfold Heap.releaseBuffer at h
  rcases hb : heap.blocks[id]? with _ | ⟨extra, p⟩ | _
  · simp [hb] at h
  · cases extra with
    | zero => simp [hb] at h; subst h; exact HeapEvolves.erase heap id
    | succ extra => simp [hb] at h; subst h; exact HeapEvolves.updateBuffer heap hb _
  · simp [hb] at h

theorem consume_evolves {id : Nat} (h : Heap.consume heap id = .ok heap') :
    HeapEvolves heap heap' := by
  unfold Heap.consume at h
  rcases hb : heap.blocks[id]? with _ | ⟨_, _⟩ | _ <;> simp [hb] at h
  subst h; exact HeapEvolves.erase heap id

theorem retain_evolves {id : Nat} (h : Heap.retain heap id = .ok heap') :
    HeapEvolves heap heap' := by
  unfold Heap.retain at h
  rcases hb : heap.blocks[id]? with _ | ⟨_, _⟩ | _ <;> simp [hb] at h
  subst h; exact HeapEvolves.updateBuffer heap hb _

theorem isolate_evolves {id : Nat} (h : Heap.isolate heap id = .ok (heap', target)) :
    HeapEvolves heap heap' ∧ ∃ e p, heap'.blocks[target]? = some (.buffer e p) := by
  unfold Heap.isolate at h
  rcases hb : heap.blocks[id]? with _ | ⟨extra, p⟩ | _
  · simp [hb] at h
  · cases extra with
    | zero =>
      simp [hb] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨HeapEvolves.refl heap, 0, p, hb⟩
    | succ extra =>
      simp [hb] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨(HeapEvolves.updateBuffer heap hb _).trans (HeapEvolves.allocate _ _),
        0, p, by simp [Heap.put]⟩
  · simp [hb] at h

end SAL.Mvs
