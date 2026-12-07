import SAL.Composition

namespace SAL

private theorem literal_balance {ledger : Ledger} (balanced : ledger.Balanced store frame)
    (copy : (Value.type value).copyable = true) :
    ledger.Balanced store (hold frame value) := by
  rwa [hold_copy copy]

private theorem observe_ok (safe : effect.accepts (Value.type value) = true) :
    observe effect value = .ok ⟨effect, value⟩ := by
  simp only [Effect.accepts, Bool.and_eq_true, Bool.not_eq_true'] at safe
  simp [observe, safe.1, safe.2]

attribute [local simp] bind_ok map_ok pure_except

theorem sound_eval (typing : HasType budget input expr ty output)
    (types : Store.context store = input) (valid : Store.Valid store)
    (balanced : Ledger.Balanced ledger store frame) :
    ∃ result, SoundResult budget output ty frame expr store ledger result := by
  induction typing generalizing store ledger with
  | @number _ _ kind value =>
    exact ⟨⟨.number kind value, store, ledger, []⟩, rfl, rfl, .inl kind.copyable, types, valid,
      literal_balance balanced kind.copyable, by simp [AuditSafe], rfl, rfl, .refl ledger⟩
  | bool =>
    exact ⟨⟨.bool _, store, ledger, []⟩, rfl, rfl, .inl rfl, types, valid,
      literal_balance balanced rfl, by simp [AuditSafe], rfl, rfl, .refl ledger⟩
  | unit =>
    exact ⟨⟨.unit, store, ledger, []⟩, rfl, rfl, .inl rfl, types, valid,
      balanced, by simp [AuditSafe], rfl, rfl, .refl ledger⟩
  | @read _ slot _ _ found copy =>
    obtain ⟨value, raw, tag⟩ := Store.lookup_typed (types ▸ found)
    have canCopy : value.type.copyable = true := tag ▸ copy
    exact ⟨⟨value, store, ledger, []⟩, by simp [eval, lookup, raw, canCopy], tag,
      .inl canCopy, types, valid, literal_balance balanced canCopy,
      by simp [AuditSafe], rfl, by simp [erase, evalErased, Store.erased_lookup raw, Result.trace], .refl ledger⟩
  | @take _ slot _ name found =>
    obtain ⟨value, raw, tag⟩ := Store.lookup_typed (types ▸ found)
    obtain ⟨ticket, rfl⟩ := Value.resource_of_type tag
    exact ⟨⟨.resource name ticket, store.set slot none, ledger, []⟩,
      by simp [eval, lookup, raw], rfl, .inr ⟨name, ticket, rfl⟩,
      by rw [Store.context_set_none, types], Store.valid_set_none valid,
      ledger.take_balanced balanced raw, by simp [AuditSafe], Store.erased_take raw, rfl, .refl ledger⟩
  | @newMust _ _ name =>
    exact ⟨⟨.resource name ledger.next, store, { ledger with next := ledger.next + 1 }, []⟩,
      rfl, rfl, .inr ⟨name, ledger.next, rfl⟩, types, valid, ledger.allocate_balanced balanced,
      by simp [AuditSafe], rfl, rfl, ⟨Nat.le_succ _, [], rfl⟩⟩
  | consume _ ih =>
    obtain ⟨result, step⟩ := ih types valid balanced
    obtain ⟨ticket, resource⟩ := Value.resource_of_type step.typed
    have owned := step.balanced
    rw [resource] at owned
    obtain ⟨after, consumed, accounted, advances⟩ := Ledger.consume_balanced owned
    refine ⟨{ result with value := .unit, ledger := after }, ?_, rfl, .inl rfl,
      step.context_eq, step.storeValid, accounted, step.audit, step.erasedStore, ?_, step.ledgerExtends.trans advances⟩
    · simp [eval, step.runs, resource, consumed]
    · simp [erase, evalErased, step.erasedEval, Result.trace, Value.erase]
  | letIn _ _ leave ihFirst ihSecond =>
    exact soundLet ihFirst ihSecond leave types valid balanced
  | ite _ _ _ ihTest ihYes ihNo =>
    exact soundIte ihTest ihYes ihNo types valid balanced
  | @add _ _ _ _ _ _ kind _ _ ihLeft ihRight =>
    obtain ⟨first, left⟩ := ihLeft types valid balanced
    obtain ⟨lhs, leftNumber⟩ := Value.number_of_type left.typed
    have continued : first.ledger.Balanced first.store frame := by
      have h := left.balanced
      rwa [hold_copy (left.typed ▸ kind.copyable)] at h
    obtain ⟨second, right⟩ := ihRight left.context_eq left.storeValid continued
    obtain ⟨rhs, rightNumber⟩ := Value.number_of_type right.typed
    have account : second.ledger.Balanced second.store frame := by
      have h := right.balanced
      rwa [hold_copy (right.typed ▸ kind.copyable)] at h
    refine ⟨(({ second with value := .number kind (lhs + rhs) } : Result).prepend first.audit),
      ?_, rfl, .inl kind.copyable, right.context_eq, right.storeValid,
      literal_balance account kind.copyable, left.audit.append right.audit,
      right.erasedStore.trans left.erasedStore, ?_, left.ledgerExtends.trans right.ledgerExtends⟩
    · simp [eval, left.runs, right.runs, leftNumber, rightNumber, readNumber]
    · have runs := right.erasedEval
      rw [left.erasedStore] at runs
      simp [erase, evalErased, left.erasedEval, runs, leftNumber, rightNumber, Value.erase,
        Result.prepend, Result.trace]
  | secret _ copy ih =>
    obtain ⟨result, step⟩ := ih types valid balanced
    have canCopy : result.value.type.copyable = true := step.typed ▸ copy
    refine ⟨{ result with value := .secret result.value }, ?_, congrArg Ty.secretTy step.typed,
      .inl canCopy, step.context_eq, step.storeValid, step.balanced, step.audit, step.erasedStore,
      step.erasedEval, step.ledgerExtends⟩
    simp [eval, step.runs, canCopy]
  | @emit _ _ _ _ _ effect _ allowed safe ih =>
    obtain ⟨result, step⟩ := ih types valid balanced
    have accepts : effect.accepts result.value.type = true := step.typed ▸ safe
    have canCopy : result.value.type.copyable = true :=
      (by simpa only [Effect.accepts, Bool.and_eq_true] using accepts :
        result.value.type.copyable = true ∧ _).1
    have accounted := step.balanced
    rw [hold_copy canCopy] at accounted
    refine ⟨{ result with value := .unit, audit := result.audit ++ [⟨effect, result.value⟩] },
      ?_, rfl, .inl rfl, step.context_eq, step.storeValid, accounted, ?_, step.erasedStore, ?_, step.ledgerExtends⟩
    · simp [eval, step.runs, observe_ok accepts]
    · exact step.audit.append (by simpa [AuditSafe] using And.intro allowed accepts)
    · simp [erase, evalErased, step.erasedEval, Result.trace, Observation.event, Value.erase]
  | budget _ subset ih =>
    obtain ⟨result, step⟩ := ih types valid balanced
    refine ⟨result, step.runs, step.typed, step.valueValid, step.context_eq, step.storeValid,
      step.balanced, ?_, step.erasedStore, step.erasedEval, step.ledgerExtends⟩
    intro entry member
    exact ⟨subset _ (step.audit entry member).1, (step.audit entry member).2⟩

end SAL
