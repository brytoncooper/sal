import SAL.Mvs.Exclusivity
import SAL.Mvs.EvalMono

namespace SAL.Mvs

theorem splitSlot_at_separator (before after : List α) (cell : α) :
    splitSlot (before ++ cell :: after) before.length = some (before, cell, after) := by
  induction before with
  | nil => rfl
  | cons head tail ih => simp [splitSlot, ih]

structure MustTransfer (heap : Heap) (before after : List Cell) (id : Nat) (payload : Payload) :
    Prop where
  takeMoves :
    heapBackend.init (.take before.length)
      (heap, (before ++ .must id payload :: after).map Cell.ref) =
      .ok (heap, (.must id payload :: (before ++ .moved :: after)).map Cell.ref)
  returnMoves :
    evalHeap (.ret before.length) (heap, (before ++ .must id payload :: after).map Cell.ref) =
      .ok ⟨true, heap, (.must id payload :: (before ++ .moved :: after)).map Cell.ref⟩
  payloadPreserved : heap.blocks[id]? = some (.must payload)
  transferred : Accounts heap (.must id payload :: (before ++ .moved :: after))
  consumeOnce :
    evalHeap (.call [⟨0, .take⟩] .done)
      (heap, (.must id payload :: (before ++ .moved :: after)).map Cell.ref) =
      .ok ⟨false, heap.put id none, (.moved :: (before ++ .moved :: after)).map Cell.ref⟩
  consumed : Accounts (heap.put id none) (.moved :: (before ++ .moved :: after))
  released : (heap.put id none).blocks[id]? = none
  noSecondFree : (heap.put id none).consume id = .error .doubleFree
  noReadAfterFree : (heap.put id none).observe (.must id) = .error .useAfterFree

theorem must_transfer {id : Nat} (h : Accounts heap (before ++ .must id payload :: after)) :
    MustTransfer heap before after id payload := by
  have account : Accounts heap (.must id payload :: (before ++ after)) :=
    h.perm List.perm_middle
  have found := account.must.1
  have whole : Accounts heap (.must id payload :: (before ++ .moved :: after)) :=
    account.neutral (fun key => by
      rw [claims_cons, claims_cons]
      congr 1
      unfold claims
      rw [List.filterMap_append, List.filterMap_append]
      rfl)
  have move := splitSlot_at_separator before after (.must id payload)
  have moved :
      heapBackend.at .take before.length (heap, (before ++ .must id payload :: after).map Cell.ref)
      = .ok (heap, (.must id payload :: (before ++ .moved :: after)).map Cell.ref) := by
    simp only [Backend.at, atRoot, splitSlot_map, move, Option.map_some]
    simp [heapBackend, heapSlot, Cell.ref, Heap.observe, found]
  obtain ⟨free, remaining⟩ := whole.consumeMust
  refine ⟨moved, ?_, found, whole, ?_, remaining.neutral (by simp [Cell.claim]), ?_, ?_, ?_⟩
  · rw [evalHeap, Backend.eval, moved]
    rfl
  · have step :
        heapBackend.at (.action .take) 0
          (heap, (.must id payload :: (before ++ .moved :: after)).map Cell.ref) =
        .ok (heap.put id none, (.moved :: (before ++ .moved :: after)).map Cell.ref) := by
      simp [Backend.at, atRoot, splitSlot, heapBackend, heapSlot, Cell.ref, free]
    have legal : exclusive [⟨0, .take⟩] = true := rfl
    simp only [evalHeap, Backend.eval, Backend.args, Backend.applyArgs, legal,
      Bool.not_true, Bool.false_eq_true, ite_false, step, raises_bind_ok]
    rfl
  · simp
  · simp [Heap.consume]
  · simp [Heap.observe]

/-- If an input slot holds a `.must id origPayload`, no step in `evalHeap` can
    ever mutate its payload or reuse its block ID for another block. -/
theorem must_payload_preserved {id : Nat} (h : Accounts heap slots)
    (member : .must id origPayload ∈ slots)
    (executed : evalHeap program (heap, slots.map Cell.ref) = .ok outcome)
    (stillLive : outcome.state.1.blocks[id]? = some b) :
    b = .must origPayload := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem member
  have found : heap.blocks[id]? = some (.must origPayload) := (h.perm List.perm_middle).must.1
  exact (evalHeap_evolves executed).mustImmutable id origPayload b (h.live found) found stillLive

/-- A must returned by a whole typed program remains available to its caller,
    including after unwinding any number of lexical frames, with monotonic heap evolution. -/
theorem returned_must {id : Nat} (h : Accounts heap slots)
    (typed : WellTyped (slots.map Cell.type) program post)
    (returned : evalHeap program (heap, slots.map Cell.ref) =
      .ok ⟨true, finalHeap, some (.must id) :: rest⟩) :
    HeapEvolves heap finalHeap ∧
      ∃ payload frame, rest = frame.map Cell.ref ∧ MustTransfer finalHeap [] frame id payload := by
  obtain ⟨run⟩ := simulate h typed
  have same := Except.ok.inj (run.heapEval.symm.trans returned)
  have stores : run.finalSlots.map Cell.ref = some (.must id) :: rest :=
    congrArg (fun (out : Outcome Heap Ref) => out.state.2) same
  have heaps : run.finalHeap = finalHeap :=
    congrArg (fun (out : Outcome Heap Ref) => out.state.1) same
  obtain ⟨head, frame, slotsEq, headEq, restEq⟩ := List.map_eq_cons_iff.mp stores
  cases head with
  | moved | scalar | buffer => simp [Cell.ref] at headEq
  | must owner payload =>
    simp [Cell.ref] at headEq; subst owner
    have accounts := run.accounts; rw [heaps, slotsEq] at accounts
    exact ⟨evalHeap_evolves returned, payload, frame, restEq.symm,
      must_transfer (before := []) accounts⟩

/-- Returning an input `.must id origPayload` transfers the exact original payload. -/
theorem returned_input_must {id : Nat} (h : Accounts heap slots)
    (member : .must id origPayload ∈ slots)
    (typed : WellTyped (slots.map Cell.type) program post)
    (returned : evalHeap program (heap, slots.map Cell.ref) =
      .ok ⟨true, finalHeap, some (.must id) :: rest⟩) :
    ∃ frame, rest = frame.map Cell.ref ∧ MustTransfer finalHeap [] frame id origPayload := by
  obtain ⟨_, payload, frame, restEq, transfer⟩ := returned_must h typed returned
  cases must_payload_preserved h member returned transfer.payloadPreserved
  exact ⟨frame, restEq, transfer⟩

end SAL.Mvs
