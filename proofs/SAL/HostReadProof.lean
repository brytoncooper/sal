import SAL.HostRead

namespace SAL

attribute [local simp] bind_ok map_ok pure_except

/-- Strict type preservation, linear ownership, and audit safety for `evalHostExpr` across EVERY `HostEnv`. -/
theorem evalHostExpr_type_sound (typing : HostHasType budget input expr ty output)
    (state : StateTyped store ledger input) (host : HostEnv) (h : Nat) :
    ∃ r, evalHostExpr host h expr store ledger = .ok r ∧
      r.value.type = ty ∧ r.value.Valid ∧ r.store.context = output ∧ r.store.Valid ∧
      r.ledger.Balanced r.store (hold (fun _ => 0) r.value) ∧ AuditSafe budget r.audit :=
  evalHostExpr_sound_frame typing state.context_eq state.valid state.balanced host h

/-- Positive witness: a well-typed impure `.hostRead .io : .i64` evaluates under two
    `HostEnv` oracles to strictly different well-typed `Int64` values while preserving types. -/
theorem impure_hostRead_host_dependent :
    ∃ (host₁ host₂ : HostEnv) (r₁ r₂ : HostResult),
      HostHasType [.io] [] (.hostRead .io) .i64 [] ∧
      evalHostExpr host₁ 0 (.hostRead .io) [] {} = .ok r₁ ∧
      evalHostExpr host₂ 0 (.hostRead .io) [] {} = .ok r₂ ∧
      r₁.value.type = .i64 ∧ r₂.value.type = .i64 ∧
      r₁.value = .number .plain 1 ∧ r₂.value = .number .plain 2 ∧ r₁.value ≠ r₂.value := by
  refine ⟨⟨fun _ _ h => h, fun _ _ => 1⟩, ⟨fun _ _ h => h, fun _ _ => 2⟩, _, _,
    .hostRead (by simp), rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro h; injection h with _ hVal; exact absurd hVal (by decide)

private theorem evalHostExpr_pure_frame (typing : HostHasType budget input expr ty output)
    (hEmpty : ∀ e, e ∉ budget) (types : Store.context store = input) (valid : Store.Valid store)
    (balanced : Ledger.Balanced ledger store frame) (host₁ host₂ : HostEnv) (h₁ h₂ : Nat) :
    ∃ v s l,
      evalHostExpr host₁ h₁ expr store ledger = .ok ⟨v, s, l, [], h₁⟩ ∧
      evalHostExpr host₂ h₂ expr store ledger = .ok ⟨v, s, l, [], h₂⟩ ∧
      v.type = ty ∧ v.Valid ∧ s.context = output ∧ s.Valid ∧ l.Balanced s (hold frame v) := by
  induction typing generalizing store ledger with
  | ofExpr hTy =>
    obtain ⟨res, proof⟩ := sound_eval hTy types valid balanced
    have hAud : res.audit = [] := by
      cases ha : res.audit with
      | nil => rfl
      | cons e _ => exact (hEmpty e.effect (proof.audit e (ha ▸ List.mem_cons_self)).1).elim
    exact ⟨res.value, res.store, res.ledger,
      evalHost_of_eval_pure host₁ h₁ proof.runs hAud, evalHost_of_eval_pure host₂ h₂ proof.runs hAud,
      proof.typed, proof.valueValid, proof.context_eq, proof.storeValid, proof.balanced⟩
  | hostRead allowed => exact (hEmpty _ allowed).elim
  | letIn _ _ leave ihRhs ihBody =>
    obtain ⟨v1, s1, l1, h1a, h1b, hTy1, hVal1, hCtx1, hSVal1, hBal1⟩ := ihRhs hEmpty types valid balanced
    have extV : Store.Valid (some v1 :: s1) := fun v m =>
      (List.mem_cons.mp m).elim (fun e => (Option.some.inj e) ▸ hVal1) (hSVal1 v)
    have extB : l1.Balanced (some v1 :: s1) frame := fun id => by
      simpa [hold, Store.owns, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using hBal1 id
    obtain ⟨v2, s2, l2, h2a, h2b, hTy2, hVal2, hCtx2, hSVal2, hBal2⟩ :=
      ihBody hEmpty (by simp [Store.context, hTy1, ← hCtx1]) extV extB
    obtain ⟨rest, _, _, pop, rCtx, rVal, rOwns⟩ := Store.leave_typed hCtx2 hSVal2 leave
    exact ⟨v2, rest, l2, by simp [evalHostExpr, h1a, h2a, pop, HostResult.prepend],
      by simp [evalHostExpr, h1b, h2b, pop, HostResult.prepend], hTy2, hVal2, rCtx, rVal,
      fun id => rOwns id ▸ hBal2 id⟩
  | ite _ _ _ ihCond ihYes ihNo =>
    obtain ⟨v1, s1, l1, h1a, h1b, hTy1, _, hCtx1, hSVal1, hBal1⟩ := ihCond hEmpty types valid balanced
    obtain ⟨b, rfl⟩ := Value.bool_of_type hTy1
    have cont : l1.Balanced s1 frame := by rwa [hold_copy (rfl : (Value.type (.bool b)).copyable = true)] at hBal1
    cases b with
    | false =>
      obtain ⟨v2, s2, l2, h2a, h2b, hTy2, hVal2, hCtx2, hSVal2, hBal2⟩ := ihNo hEmpty hCtx1 hSVal1 cont
      exact ⟨v2, s2, l2, by simp [evalHostExpr, h1a, h2a, HostResult.prepend],
        by simp [evalHostExpr, h1b, h2b, HostResult.prepend], hTy2, hVal2, hCtx2, hSVal2, hBal2⟩
    | true =>
      obtain ⟨v2, s2, l2, h2a, h2b, hTy2, hVal2, hCtx2, hSVal2, hBal2⟩ := ihYes hEmpty hCtx1 hSVal1 cont
      exact ⟨v2, s2, l2, by simp [evalHostExpr, h1a, h2a, HostResult.prepend],
        by simp [evalHostExpr, h1b, h2b, HostResult.prepend], hTy2, hVal2, hCtx2, hSVal2, hBal2⟩
  | @add _ _ _ _ _ _ kind _ _ ihL ihR =>
    obtain ⟨v1, s1, l1, h1a, h1b, hTy1, _, hCtx1, hSVal1, hBal1⟩ := ihL hEmpty types valid balanced
    obtain ⟨lhs, rfl⟩ := Value.number_of_type hTy1
    have cont : l1.Balanced s1 frame := by rwa [hold_copy (value := .number kind lhs) kind.copyable] at hBal1
    obtain ⟨v2, s2, l2, h2a, h2b, hTy2, _, hCtx2, hSVal2, hBal2⟩ := ihR hEmpty hCtx1 hSVal1 cont
    obtain ⟨rhs, rfl⟩ := Value.number_of_type hTy2
    have bal : l2.Balanced s2 frame := by rwa [hold_copy (value := .number kind rhs) kind.copyable] at hBal2
    exact ⟨.number kind (lhs + rhs), s2, l2,
      by simp [evalHostExpr, h1a, h2a, readNumber, HostResult.prepend],
      by simp [evalHostExpr, h1b, h2b, readNumber, HostResult.prepend],
      rfl, .inl kind.copyable, hCtx2, hSVal2, by simpa [hold_copy (value := .number kind (lhs + rhs)) kind.copyable] using bal⟩
  | budget _ sub ih => exact ih (fun e he => hEmpty e (sub e he)) types valid balanced

/-- Any pure `HostExpr` (`HostHasType [] input expr ty output`) is completely host-independent:
    under any two host oracles and initial host states, `evalHostExpr` produces the exact same
    value, store, and ledger, emits an empty trace, and leaves both host states untouched. -/
theorem pure_hostExpr_determinism (typing : HostHasType [] input expr ty output)
    (state : StateTyped store ledger input) (host₁ host₂ : HostEnv) (h₁ h₂ : Nat) :
    ∃ r₁ r₂,
      evalHostExpr host₁ h₁ expr store ledger = .ok r₁ ∧ evalHostExpr host₂ h₂ expr store ledger = .ok r₂ ∧
      r₁.value = r₂.value ∧ r₁.store = r₂.store ∧ r₁.ledger = r₂.ledger ∧
      r₁.trace = [] ∧ r₂.trace = [] ∧ r₁.hostState = h₁ ∧ r₂.hostState = h₂ := by
  obtain ⟨v, s, l, hRun₁, hRun₂, _⟩ :=
    evalHostExpr_pure_frame typing (by simp) state.context_eq state.valid state.balanced host₁ host₂ h₁ h₂
  exact ⟨_, _, hRun₁, hRun₂, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every pure core `Expr` lifts via `HostExpr.ofExpr` to a pure `HostExpr` satisfying
    `pure_hostExpr_determinism`. -/
theorem pure_expr_hostExpr_determinism (typing : HasType [] input expr ty output)
    (state : StateTyped store ledger input) (host₁ host₂ : HostEnv) (h₁ h₂ : Nat) :
    ∃ r₁ r₂,
      evalHostExpr host₁ h₁ (.ofExpr expr) store ledger = .ok r₁ ∧
      evalHostExpr host₂ h₂ (.ofExpr expr) store ledger = .ok r₂ ∧
      r₁.value = r₂.value ∧ r₁.store = r₂.store ∧ r₁.ledger = r₂.ledger ∧
      r₁.trace = [] ∧ r₂.trace = [] ∧ r₁.hostState = h₁ ∧ r₂.hostState = h₂ :=
  pure_hostExpr_determinism (.ofExpr typing) state host₁ host₂ h₁ h₂

end SAL
