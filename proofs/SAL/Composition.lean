import SAL.SoundResult

namespace SAL

attribute [local simp] bind_ok map_ok pure_except

theorem soundLet (ihFirst : SoundStep budget input init ty middle frame)
    (ihSecond : SoundStep budget (some ty :: middle) expr result (slot :: output) frame)
    (leave : slot.all Ty.copyable = true) :
    SoundStep budget input (.letIn init expr) result output frame := by
  intro store ledger types valid balanced
  obtain ⟨first, left⟩ := ihFirst types valid balanced
  have extendedValid : Store.Valid (some first.value :: first.store) := by
    intro value member
    rcases List.mem_cons.mp member with same | inTail
    · cases same
      exact left.valueValid
    · exact left.storeValid value inTail
  have extendedBalance : first.ledger.Balanced (some first.value :: first.store) frame := by
    intro id
    have h := left.balanced id
    simpa [hold, Store.owns, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using h
  obtain ⟨second, right⟩ := ihSecond
    (by simp [Store.context, left.typed, ← left.context_eq]) extendedValid extendedBalance
  obtain ⟨rest, top, splitStore, popped, restTypes, restValid, restOwns⟩ :=
    Store.leave_typed right.context_eq right.storeValid leave
  refine ⟨(({ second with store := rest } : Result).prepend first.audit), ?_, right.typed,
    right.valueValid, restTypes, restValid, ?_, left.audit.append right.audit, ?_, ?_,
    left.ledgerExtends.trans right.ledgerExtends⟩
  · simp [eval, left.runs, right.runs, popped]
  · intro id
    exact restOwns id ▸ right.balanced id
  · have stores := right.erasedStore
    rw [splitStore] at stores
    simp [Store.erase] at stores
    exact stores.2.trans left.erasedStore
  · have runs := right.erasedEval
    change evalErased _ (first.value.erase :: first.store.erase) = _ at runs
    rw [left.erasedStore] at runs
    simp [erase, evalErased, left.erasedEval, runs, Result.prepend, Result.trace]

theorem soundIte (ihTest : SoundStep budget input testExpr .bool middle frame)
    (ihYes : SoundStep budget middle yes ty output frame)
    (ihNo : SoundStep budget middle no ty output frame) :
    SoundStep budget input (.ite testExpr yes no) ty output frame := by
  intro store ledger types valid balanced
  obtain ⟨test, checked⟩ := ihTest types valid balanced
  obtain ⟨bit, flag⟩ := Value.bool_of_type checked.typed
  have continued : test.ledger.Balanced test.store frame := by
    have h := checked.balanced
    rwa [hold_copy (checked.typed ▸ (rfl : Ty.bool.copyable = true))] at h
  cases bit
  case false =>
    obtain ⟨chosen, branch⟩ := ihNo checked.context_eq checked.storeValid continued
    refine ⟨chosen.prepend test.audit, ?_, branch.typed, branch.valueValid, branch.context_eq,
      branch.storeValid, branch.balanced, checked.audit.append branch.audit,
      branch.erasedStore.trans checked.erasedStore, ?_, checked.ledgerExtends.trans branch.ledgerExtends⟩
    · simp [eval, checked.runs, flag, branch.runs]
    · have runs := branch.erasedEval
      rw [checked.erasedStore] at runs
      simp [erase, evalErased, checked.erasedEval, flag, Value.erase, runs,
        Result.prepend, Result.trace]
  case true =>
    obtain ⟨chosen, branch⟩ := ihYes checked.context_eq checked.storeValid continued
    refine ⟨chosen.prepend test.audit, ?_, branch.typed, branch.valueValid, branch.context_eq,
      branch.storeValid, branch.balanced, checked.audit.append branch.audit,
      branch.erasedStore.trans checked.erasedStore, ?_, checked.ledgerExtends.trans branch.ledgerExtends⟩
    · simp [eval, checked.runs, flag, branch.runs]
    · have runs := branch.erasedEval
      rw [checked.erasedStore] at runs
      simp [erase, evalErased, checked.erasedEval, flag, Value.erase, runs,
        Result.prepend, Result.trace]

end SAL
