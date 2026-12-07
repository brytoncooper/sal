import SAL.Mvs.Monotonicity

namespace SAL.Mvs

theorem edit_evolves {id : Nat} (h : Heap.edit heap id payload = .ok (heap', target)) :
    HeapEvolves heap heap' := by
  unfold Heap.edit at h
  obtain ⟨⟨isolated, tgt⟩, iso, rest⟩ := except_bind_ok h
  obtain ⟨hIso, _, _, buf⟩ := isolate_evolves iso
  have eq : isolated.put tgt (some (.buffer 0 payload)) = heap' := by
    simpa using congrArg Prod.fst (Except.ok.inj rest)
  subst eq
  exact hIso.trans (HeapEvolves.updateBuffer isolated buf _)

theorem heapLiteral_evolves (heap : Heap) (lit : Literal) :
    HeapEvolves heap (heapLiteral heap lit).1 := by
  cases lit <;> first | exact HeapEvolves.refl heap | exact HeapEvolves.allocate heap _

theorem heapDrop_evolves (h : heapDrop heap cell = .ok change) :
    HeapEvolves heap change.heap := by
  rcases cell with _ | ⟨_ | id | _⟩
  · cases h; exact HeapEvolves.refl heap
  · cases h; exact HeapEvolves.refl heap
  · obtain ⟨_, rel, rest⟩ := except_bind_ok h; cases rest; exact releaseBuffer_evolves rel
  · cases h

theorem heapSlot_evolves (h : heapSlot op heap cell = .ok change) :
    HeapEvolves heap change.heap := by
  cases op with
  | drop => exact heapDrop_evolves h
  | take =>
    cases cell with
    | none => cases h
    | some _ => obtain ⟨_, _, rest⟩ := except_bind_ok h; cases rest; exact HeapEvolves.refl heap
  | copy =>
    rcases cell with _ | ⟨_ | id | _⟩
    · cases h
    · cases h; exact HeapEvolves.refl heap
    · obtain ⟨_, ret, rest⟩ := except_bind_ok h; cases rest; exact retain_evolves ret
    · cases h
  | action act =>
    cases act with
    | read =>
      cases cell with
      | none => cases h
      | some _ => obtain ⟨_, _, rest⟩ := except_bind_ok h; cases rest; exact HeapEvolves.refl heap
    | edit payload =>
      rcases cell with _ | ⟨_ | id | _⟩ <;> try cases h
      obtain ⟨⟨_, _⟩, ed, rest⟩ := except_bind_ok h; cases rest; exact edit_evolves ed
    | take =>
      rcases cell with _ | ⟨_ | id | id⟩
      · cases h
      · cases h; exact HeapEvolves.refl heap
      · obtain ⟨_, rel, rest⟩ := except_bind_ok h; cases rest; exact releaseBuffer_evolves rel
      · obtain ⟨_, cons, rest⟩ := except_bind_ok h; cases rest; exact consume_evolves cons

theorem heapAt_evolves (h : heapBackend.at op root state = .ok state') :
    HeapEvolves state.1 state'.1 := by
  unfold Backend.at atRoot at h
  cases hs : splitSlot state.2 root with
  | none => simp [hs, throw, throwThe, MonadExceptOf.throw] at h
  | some focused =>
    simp only [hs] at h
    obtain ⟨_, step, rest⟩ := except_bind_ok h
    cases rest; exact heapSlot_evolves step

theorem heapInit_evolves (h : heapBackend.init initial state = .ok state') :
    HeapEvolves state.1 state'.1 := by
  cases initial with
  | literal lit => cases h; exact heapLiteral_evolves state.1 lit
  | copy _ | take _ => exact heapAt_evolves h

theorem heapApplyArgs_evolves (h : heapBackend.applyArgs args state = .ok state') :
    HeapEvolves state.1 state'.1 := by
  induction args generalizing state with
  | nil => cases h; exact HeapEvolves.refl _
  | cons _ _ ih =>
    obtain ⟨_, step, tail⟩ := except_bind_ok h
    exact (heapAt_evolves step).trans (ih tail)

theorem heapArgs_evolves (h : heapBackend.args args state = .ok state') :
    HeapEvolves state.1 state'.1 := by
  unfold Backend.args at h
  by_cases ex : exclusive args = true
  · simp [ex] at h; exact heapApplyArgs_evolves h
  · simp [ex] at h; cases h

theorem evalHeap_evolves (h : evalHeap program state = .ok outcome) :
    HeapEvolves state.1 outcome.state.1 := by
  induction program generalizing state outcome with
  | done => cases h; exact HeapEvolves.refl _
  | ret _ => obtain ⟨_, step, rest⟩ := except_bind_ok h; cases rest; exact heapAt_evolves step
  | call _ _ ih =>
    obtain ⟨_, step, tail⟩ := except_bind_ok h
    exact (heapArgs_evolves step).trans (ih tail)
  | bind _ _ ih =>
    obtain ⟨_, step1, r1⟩ := except_bind_ok h
    obtain ⟨_, step2, r2⟩ := except_bind_ok r1
    obtain ⟨_, step3, r3⟩ := except_bind_ok r2
    cases r3
    exact ((heapInit_evolves step1).trans (ih step2)).trans (heapAt_evolves step3)
  | branch _ _ _ ihYes ihNo =>
    obtain ⟨flag, _, rest⟩ := except_bind_ok h
    cases flag with
    | true => exact ihYes rest
    | false => exact ihNo rest

end SAL.Mvs
