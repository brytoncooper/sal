import SAL.Safety

namespace SAL

private theorem bind_eq_ok_fault {action : Except Fault α} {next : α → Except Fault β} :
    Bind.bind action next = .ok result ↔ ∃ value, action = .ok value ∧ next value = .ok result := by
  cases action
  all_goals simp [Bind.bind, Except.bind]

private theorem pure_eq_ok_fault (x : α) : (pure x : Except Fault α) = .ok x := rfl
private theorem throw_eq_err (e : Fault) : (throw e : Except Fault α) = .error e := rfl

/-- `evalHost` agrees with `eval` on value, store, ledger, and audit for every `HostEnv`
    (since `.emit` always returns `.unit`), and leaves `hostState` untouched when `audit = []`. -/
theorem evalHost_of_eval (host : HostEnv) (hostState : Nat) {expr : Expr} {store : Store}
    {ledger : Ledger} {result : Result} (runs : eval expr store ledger = .ok result) :
    ∃ finalHost, evalHost host hostState expr store ledger =
      .ok ⟨result.value, result.store, result.ledger, result.audit, finalHost⟩ ∧
      (result.audit = [] → finalHost = hostState) := by
  induction expr generalizing store ledger result hostState with
  | number | bool | unit | newMust => cases runs; exact ⟨hostState, rfl, fun _ => rfl⟩
  | read slot =>
    simp only [eval, evalHost, bind_eq_ok_fault] at runs ⊢
    obtain ⟨v, hLookup, hCopy⟩ := runs
    by_cases hc : v.type.copyable = true
    · simp only [hc, ↓reduceIte, pure_eq_ok_fault, Except.ok.injEq] at hCopy; subst hCopy
      exact ⟨hostState, ⟨v, hLookup, by simp [hc, pure_eq_ok_fault]⟩, fun _ => rfl⟩
    · simp [hc, throw_eq_err] at hCopy
  | take slot =>
    simp only [eval, evalHost, bind_eq_ok_fault] at runs ⊢
    obtain ⟨v, hLookup, hTake⟩ := runs
    cases v with
    | resource _ _ =>
      simp only [pure_eq_ok_fault, Except.ok.injEq] at hTake; subst hTake
      exact ⟨hostState, ⟨_, hLookup, rfl⟩, fun _ => rfl⟩
    | _ => simp [throw_eq_err] at hTake
  | consume _ ih =>
    simp only [eval, evalHost, bind_eq_ok_fault] at runs ⊢
    obtain ⟨r, hEval, hRes⟩ := runs
    cases hv : r.value with
    | resource _ _ =>
      simp only [hv, bind_eq_ok_fault, pure_eq_ok_fault, Except.ok.injEq] at hRes
      obtain ⟨l', hConsume, hEq⟩ := hRes; obtain ⟨fh, hRun, hPure⟩ := ih hostState hEval; subst hEq
      exact ⟨fh, ⟨_, hRun, by simp only [hv, bind_eq_ok_fault, pure_eq_ok_fault, Except.ok.injEq]; exact ⟨l', hConsume, rfl⟩⟩, hPure⟩
    | _ => simp [hv, throw_eq_err] at hRes
  | letIn _ _ ihRhs ihBody =>
    simp only [eval, evalHost, bind_eq_ok_fault] at runs ⊢
    obtain ⟨r1, h1, r2, h2, rest, hLeave, hEq⟩ := runs
    simp only [pure_eq_ok_fault, Except.ok.injEq] at hEq
    obtain ⟨fh1, hRun1, hPure1⟩ := ihRhs hostState h1; obtain ⟨fh2, hRun2, hPure2⟩ := ihBody fh1 h2; subst hEq
    refine ⟨fh2, ⟨_, hRun1, _, hRun2, rest, hLeave, rfl⟩, fun hAud => ?_⟩
    have ⟨ha1, ha2⟩ : r1.audit = [] ∧ r2.audit = [] := by simpa [Result.prepend] using hAud
    rw [hPure2 ha2, hPure1 ha1]
  | ite _ _ _ ihCond ihYes ihNo =>
    simp only [eval, evalHost, bind_eq_ok_fault] at runs ⊢
    obtain ⟨r1, h1, hBranch⟩ := runs; obtain ⟨fh1, hRun1, hPure1⟩ := ihCond hostState h1
    cases hv : r1.value with
    | bool b =>
      cases b with
      | false =>
        simp only [hv, bind_eq_ok_fault, pure_eq_ok_fault, Except.ok.injEq] at hBranch
        obtain ⟨r2, h2, hEq⟩ := hBranch; obtain ⟨fh2, hRun2, hPure2⟩ := ihNo fh1 h2; subst hEq
        refine ⟨fh2, ⟨_, hRun1, by simp only [hv, bind_eq_ok_fault, pure_eq_ok_fault, Except.ok.injEq]; exact ⟨_, hRun2, rfl⟩⟩, fun hAud => ?_⟩
        have ⟨ha1, ha2⟩ : r1.audit = [] ∧ r2.audit = [] := by simpa [Result.prepend] using hAud
        rw [hPure2 ha2, hPure1 ha1]
      | true =>
        simp only [hv, bind_eq_ok_fault, pure_eq_ok_fault, Except.ok.injEq] at hBranch
        obtain ⟨r2, h2, hEq⟩ := hBranch; obtain ⟨fh2, hRun2, hPure2⟩ := ihYes fh1 h2; subst hEq
        refine ⟨fh2, ⟨_, hRun1, by simp only [hv, bind_eq_ok_fault, pure_eq_ok_fault, Except.ok.injEq]; exact ⟨_, hRun2, rfl⟩⟩, fun hAud => ?_⟩
        have ⟨ha1, ha2⟩ : r1.audit = [] ∧ r2.audit = [] := by simpa [Result.prepend] using hAud
        rw [hPure2 ha2, hPure1 ha1]
    | _ => simp [hv, throw_eq_err] at hBranch
  | add _ _ _ ihLeft ihRight =>
    simp only [eval, evalHost, bind_eq_ok_fault] at runs ⊢
    obtain ⟨r1, h1, lhs, hLhs, r2, h2, rhs, hRhs, hEq⟩ := runs
    simp only [pure_eq_ok_fault, Except.ok.injEq] at hEq
    obtain ⟨fh1, hRun1, hPure1⟩ := ihLeft hostState h1; obtain ⟨fh2, hRun2, hPure2⟩ := ihRight fh1 h2; subst hEq
    refine ⟨fh2, ⟨_, hRun1, lhs, hLhs, _, hRun2, rhs, hRhs, rfl⟩, fun hAud => ?_⟩
    have ⟨ha1, ha2⟩ : r1.audit = [] ∧ r2.audit = [] := by simpa [Result.prepend] using hAud
    rw [hPure2 ha2, hPure1 ha1]
  | secret _ ih =>
    simp only [eval, evalHost, bind_eq_ok_fault] at runs ⊢
    obtain ⟨r, h1, hCopy⟩ := runs
    by_cases hc : r.value.type.copyable = true
    · simp only [hc, ↓reduceIte, pure_eq_ok_fault, Except.ok.injEq] at hCopy
      obtain ⟨fh, hRun, hPure⟩ := ih hostState h1; subst hCopy
      exact ⟨fh, ⟨_, hRun, by simp [hc, pure_eq_ok_fault]⟩, hPure⟩
    · simp [hc, throw_eq_err] at hCopy
  | emit effect _ ih =>
    simp only [eval, evalHost, bind_eq_ok_fault, pure_eq_ok_fault, Except.ok.injEq] at runs ⊢
    obtain ⟨r, h1, entry, hObs, hEq⟩ := runs; obtain ⟨fh, hRun, _⟩ := ih hostState h1; subst hEq
    exact ⟨host.step effect r.value.erase fh, ⟨_, hRun, entry, hObs, rfl⟩, by simp⟩
  | budget _ _ ih => exact ih hostState runs

/-- Pure `eval` (`result.audit = []`) agrees with `evalHost` and leaves `hostState` untouched. -/
theorem evalHost_of_eval_pure (host : HostEnv) (hostState : Nat) {expr : Expr} {store : Store}
    {ledger : Ledger} {result : Result} (runs : eval expr store ledger = .ok result)
    (pureAudit : result.audit = []) :
    evalHost host hostState expr store ledger =
      .ok ⟨result.value, result.store, result.ledger, [], hostState⟩ := by
  obtain ⟨fh, hRun, hPure⟩ := evalHost_of_eval host hostState runs
  rw [hPure pureAudit, pureAudit] at hRun; exact hRun

/-- Unconditional type preservation and linear ownership soundness for `evalHost` under every
    `HostEnv` (including effectful `.emit`, which always returns `.unit`). -/
theorem evalHost_type_sound (typing : HasType budget input expr ty output)
    (state : StateTyped store ledger input) (host : HostEnv) (h : Nat) :
    ∃ r, evalHost host h expr store ledger = .ok r ∧
      r.value.type = ty ∧ r.value.Valid ∧ r.store.context = output ∧ r.store.Valid ∧
      r.ledger.Balanced r.store (hold (fun _ => 0) r.value) ∧ AuditSafe budget r.audit := by
  obtain ⟨result, proof⟩ := sound_eval typing state.context_eq state.valid state.balanced
  obtain ⟨fh, hRun, _⟩ := evalHost_of_eval host h proof.runs
  exact ⟨_, hRun, proof.typed, proof.valueValid, proof.context_eq, proof.storeValid, proof.balanced, proof.audit⟩

end SAL
