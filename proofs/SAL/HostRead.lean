import SAL.HostEvalProof

namespace SAL

/-- Typed host-read extension over core `Expr`: lifts every `Expr` via `.ofExpr`, adds
    statically typed `.hostRead effect : .i64`, and supports typed composition (`letIn`, `ite`,
    `add`, `budget`) so host-read values participate in ordinary computations. -/
inductive HostExpr where
  | ofExpr (expr : Expr)
  | hostRead (effect : Effect)
  | letIn (rhs body : HostExpr)
  | ite (condition yes no : HostExpr)
  | add (kind : NumberKind) (left right : HostExpr)
  | budget (allowed : Budget) (body : HostExpr)
  deriving Repr

inductive HostHasType : Budget → Context → HostExpr → Ty → Context → Prop where
  | ofExpr (typing : HasType budget input expr ty output) :
      HostHasType budget input (.ofExpr expr) ty output
  | hostRead (allowed : effect ∈ budget) :
      HostHasType budget context (.hostRead effect) .i64 context
  | letIn (rhs : HostHasType budget input init ty middle)
      (body : HostHasType budget (some ty :: middle) expr result (slot :: output))
      (leave : slot.all Ty.copyable = true) :
      HostHasType budget input (.letIn init expr) result output
  | ite (condition : HostHasType budget input testExpr .bool middle)
      (yes : HostHasType budget middle left ty output) (no : HostHasType budget middle right ty output) :
      HostHasType budget input (.ite testExpr left right) ty output
  | add (left : HostHasType budget input lhs kind.type middle)
      (right : HostHasType budget middle rhs kind.type output) :
      HostHasType budget input (.add kind lhs rhs) kind.type output
  | budget (body : HostHasType allowed input expr ty output) (subset : allowed.Within budget) :
      HostHasType budget input (.budget allowed expr) ty output

/-- Host-coupled evaluator for `HostExpr`. `.hostRead` queries `host.read : Effect → Nat → Int64`
    and always yields `.number .plain _ : .i64`, making forged tokens or type confusion impossible. -/
def evalHostExpr (host : HostEnv) (hostState : Nat) (expr : HostExpr) (store : Store)
    (ledger : Ledger) : Except Fault HostResult :=
  match expr with
  | .ofExpr inner => evalHost host hostState inner store ledger
  | .hostRead effect =>
      .ok ⟨.number .plain (host.read effect hostState), store, ledger, [⟨effect, .unit⟩],
        host.step effect .unit hostState⟩
  | .letIn rhs body => do
      let first ← evalHostExpr host hostState rhs store ledger
      let second ← evalHostExpr host first.hostState body (some first.value :: first.store) first.ledger
      let rest ← leaveScope second.store
      pure (({ second with store := rest } : HostResult).prepend first.audit)
  | .ite condition yes no => do
      let first ← evalHostExpr host hostState condition store ledger
      match first.value with
      | .bool true => return (← evalHostExpr host first.hostState yes first.store first.ledger).prepend first.audit
      | .bool false => return (← evalHostExpr host first.hostState no first.store first.ledger).prepend first.audit
      | _ => throw .wrongType
  | .add kind left right => do
      let first ← evalHostExpr host hostState left store ledger
      let lhs ← readNumber kind first.value
      let second ← evalHostExpr host first.hostState right first.store first.ledger
      let rhs ← readNumber kind second.value
      pure (({ second with value := .number kind (lhs + rhs) } : HostResult).prepend first.audit)
  | .budget _ body => evalHostExpr host hostState body store ledger

attribute [local simp] bind_ok map_ok pure_except

theorem evalHostExpr_sound_frame (typing : HostHasType budget input expr ty output)
    (types : Store.context store = input) (valid : Store.Valid store)
    (balanced : Ledger.Balanced ledger store frame) (host : HostEnv) (h : Nat) :
    ∃ r, evalHostExpr host h expr store ledger = .ok r ∧
      r.value.type = ty ∧ r.value.Valid ∧ r.store.context = output ∧ r.store.Valid ∧
      r.ledger.Balanced r.store (hold frame r.value) ∧ AuditSafe budget r.audit := by
  induction typing generalizing store ledger h with
  | ofExpr hTy =>
    obtain ⟨res, proof⟩ := sound_eval hTy types valid balanced
    obtain ⟨fh, hRun, _⟩ := evalHost_of_eval host h proof.runs
    exact ⟨_, hRun, proof.typed, proof.valueValid, proof.context_eq, proof.storeValid, proof.balanced, proof.audit⟩
  | hostRead allowed =>
    exact ⟨_, rfl, rfl, .inl rfl, types, valid, by rwa [hold_copy rfl],
      by simpa [AuditSafe, Effect.accepts, Value.type, Ty.copyable, Ty.secret] using allowed⟩
  | letIn _ _ leave ihRhs ihBody =>
    obtain ⟨r1, hRun1, hTy1, hVal1, hCtx1, hSVal1, hBal1, hAud1⟩ := ihRhs types valid balanced h
    have extV : Store.Valid (some r1.value :: r1.store) := fun v m =>
      (List.mem_cons.mp m).elim (fun e => (Option.some.inj e) ▸ hVal1) (hSVal1 v)
    have extB : r1.ledger.Balanced (some r1.value :: r1.store) frame := fun id => by
      simpa [hold, Store.owns, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using hBal1 id
    obtain ⟨r2, hRun2, hTy2, hVal2, hCtx2, hSVal2, hBal2, hAud2⟩ :=
      ihBody (by simp [Store.context, hTy1, ← hCtx1]) extV extB r1.hostState
    obtain ⟨rest, _, _, pop, rCtx, rVal, rOwns⟩ := Store.leave_typed hCtx2 hSVal2 leave
    exact ⟨(({ r2 with store := rest } : HostResult).prepend r1.audit), by simp [evalHostExpr, hRun1, hRun2, pop],
      hTy2, hVal2, rCtx, rVal, fun id => rOwns id ▸ hBal2 id, hAud1.append hAud2⟩
  | ite _ _ _ ihCond ihYes ihNo =>
    obtain ⟨r1, hRun1, hTy1, _, hCtx1, hSVal1, hBal1, hAud1⟩ := ihCond types valid balanced h
    obtain ⟨b, hb⟩ := Value.bool_of_type hTy1
    have cont : r1.ledger.Balanced r1.store frame := by rwa [hold_copy (hTy1 ▸ (rfl : Ty.bool.copyable = true))] at hBal1
    cases b with
    | false =>
      obtain ⟨r2, hRun2, hTy2, hVal2, hCtx2, hSVal2, hBal2, hAud2⟩ := ihNo hCtx1 hSVal1 cont r1.hostState
      exact ⟨r2.prepend r1.audit, by simp [evalHostExpr, hRun1, hb, hRun2], hTy2, hVal2, hCtx2, hSVal2, hBal2, hAud1.append hAud2⟩
    | true =>
      obtain ⟨r2, hRun2, hTy2, hVal2, hCtx2, hSVal2, hBal2, hAud2⟩ := ihYes hCtx1 hSVal1 cont r1.hostState
      exact ⟨r2.prepend r1.audit, by simp [evalHostExpr, hRun1, hb, hRun2], hTy2, hVal2, hCtx2, hSVal2, hBal2, hAud1.append hAud2⟩
  | @add _ _ _ _ _ _ kind _ _ ihL ihR =>
    obtain ⟨r1, hRun1, hTy1, _, hCtx1, hSVal1, hBal1, hAud1⟩ := ihL types valid balanced h
    obtain ⟨lhs, hLhs⟩ := Value.number_of_type hTy1
    have cont : r1.ledger.Balanced r1.store frame := by rwa [hold_copy (hTy1 ▸ kind.copyable)] at hBal1
    obtain ⟨r2, hRun2, hTy2, _, hCtx2, hSVal2, hBal2, hAud2⟩ := ihR hCtx1 hSVal1 cont r1.hostState
    obtain ⟨rhs, hRhs⟩ := Value.number_of_type hTy2
    have bal : r2.ledger.Balanced r2.store frame := by rwa [hold_copy (hTy2 ▸ kind.copyable)] at hBal2
    exact ⟨(({ r2 with value := .number kind (lhs + rhs) } : HostResult).prepend r1.audit),
      by simp [evalHostExpr, hRun1, hLhs, hRun2, hRhs, readNumber], rfl, .inl kind.copyable,
      hCtx2, hSVal2, by simpa [HostResult.prepend, hold_copy (value := .number kind (lhs + rhs)) kind.copyable] using bal, hAud1.append hAud2⟩
  | budget _ sub ih =>
    obtain ⟨r, hRun, hTy, hVal, hCtx, hSVal, hBal, hAud⟩ := ih types valid balanced h
    exact ⟨r, hRun, hTy, hVal, hCtx, hSVal, hBal, fun e m => ⟨sub _ (hAud e m).1, (hAud e m).2⟩⟩

end SAL
