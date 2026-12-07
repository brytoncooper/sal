import SAL.Calls.Syntax

namespace SAL.Calls

abbrev ContractEnv := Sace.SymId → Option SymContract

inductive CallCheckError where
  | paramMoved | notCopyable (ty : Ty) | notMust (ty : Ty)
  | typeMismatch (expected actual : Ty) | branchTypeMismatch (yes no : Ty)
  | branchParamMismatch (yes no : Bool) | effectDenied (eff : Effect)
  | secretAtSink (eff : Effect) | unknownCallee (callee : Sace.SymId)
  | calleeBudgetExceeds (callee : Sace.SymId) | unconsumedParam
  deriving DecidableEq, Repr

def budgetSubset (sub sup : Budget) : Bool :=
  sub.all fun e => decide (e ∈ sup)

theorem budgetSubset_within {sub sup : Budget} (h : budgetSubset sub sup = true) :
    Budget.Within sub sup :=
  fun e hMem => of_decide_eq_true (List.all_eq_true.mp h e hMem)

/-- Executable type, effect-budget, secret-sink, and linear-param checker for `CallExpr`. -/
def checkCallExpr (env : ContractEnv) (budget : Budget) (paramTy : Ty) (paramLive : Bool) :
    CallExpr → Except CallCheckError (Ty × Bool)
  | .unit => .ok (.unit, paramLive)
  | .bool _ => .ok (.bool, paramLive)
  | .number kind _ => .ok (kind.type, paramLive)
  | .param =>
    if !paramLive then .error .paramMoved
    else if paramTy.copyable then .ok (paramTy, true)
    else .ok (paramTy, false)
  | .add kind lhs rhs => do
    let (tyL, live1) ← checkCallExpr env budget paramTy paramLive lhs
    if tyL ≠ kind.type then .error (.typeMismatch kind.type tyL)
    else do
      let (tyR, live2) ← checkCallExpr env budget paramTy live1 rhs
      if tyR ≠ kind.type then .error (.typeMismatch kind.type tyR)
      else .ok (kind.type, live2)
  | .ite cond yes no => do
    let (tyC, live1) ← checkCallExpr env budget paramTy paramLive cond
    if tyC ≠ .bool then .error (.typeMismatch .bool tyC)
    else do
      let (tyY, liveY) ← checkCallExpr env budget paramTy live1 yes
      let (tyN, liveN) ← checkCallExpr env budget paramTy live1 no
      if tyY ≠ tyN then .error (.branchTypeMismatch tyY tyN)
      else if liveY ≠ liveN then .error (.branchParamMismatch liveY liveN)
      else .ok (tyY, liveY)
  | .secret inner => do
    let (ty, live1) ← checkCallExpr env budget paramTy paramLive inner
    if !ty.copyable then .error (.notCopyable ty)
    else .ok (.secretTy ty, live1)
  | .newMust name => .ok (.mustTy name, paramLive)
  | .consume target => do
    let (ty, live1) ← checkCallExpr env budget paramTy paramLive target
    match ty with
    | .mustTy _ => .ok (.unit, live1)
    | _ => .error (.notMust ty)
  | .emit eff arg => do
    let (ty, live1) ← checkCallExpr env budget paramTy paramLive arg
    if !(eff ∈ budget) then .error (.effectDenied eff)
    else if eff.isSink && ty.secret then .error (.secretAtSink eff)
    else if !ty.copyable then .error (.notCopyable ty)
    else .ok (.unit, live1)
  | .callSym callee arg =>
    match env callee with
    | none => .error (.unknownCallee callee)
    | some calleeC => do
      let (argTy, live1) ← checkCallExpr env budget paramTy paramLive arg
      if argTy ≠ calleeC.paramTy then .error (.typeMismatch calleeC.paramTy argTy)
      else if !budgetSubset calleeC.budget budget then .error (.calleeBudgetExceeds callee)
      else .ok (calleeC.retTy, live1)

/-- Checks a symbol body against its `SymContract`, requiring linear parameters to be moved. -/
def checkSymBody (env : ContractEnv) (c : SymContract) (body : CallExpr) :
    Except CallCheckError Unit := do
  let (ty, paramLiveAfter) ← checkCallExpr env c.budget c.paramTy true body
  if ty ≠ c.retTy then .error (.typeMismatch c.retTy ty)
  else if !c.paramTy.copyable && paramLiveAfter then .error .unconsumedParam
  else .ok ()

theorem checkCallExpr_congr_env {env₁ env₂ : ContractEnv} {budget : Budget} {paramTy : Ty}
    {expr : CallExpr} (hAgree : ∀ t ∈ expr.refs, env₁ t = env₂ t) :
    ∀ {paramLive : Bool},
      checkCallExpr env₁ budget paramTy paramLive expr =
        checkCallExpr env₂ budget paramTy paramLive expr := by
  induction expr with
  | unit | bool _ | number _ _ | param | newMust _ => intro _; rfl
  | add kind lhs rhs ihL ihR =>
    intro live
    rw [checkCallExpr, checkCallExpr, ihL (fun t ht => hAgree t (List.mem_append_left _ ht))]
    cases checkCallExpr env₂ budget paramTy live lhs with
    | error _ => rfl
    | ok r =>
      have hR := ihR (fun t ht => hAgree t (List.mem_append_right _ ht)) (paramLive := r.2)
      simp only [bind, Except.bind, hR]
  | ite cond yes no ihC ihY ihN =>
    intro live
    rw [checkCallExpr, checkCallExpr,
      ihC (fun t ht => hAgree t (List.mem_append_left _ (List.mem_append_left _ ht)))]
    cases checkCallExpr env₂ budget paramTy live cond with
    | error _ => rfl
    | ok rc =>
      have hY := ihY (fun t ht => hAgree t (List.mem_append_left _ (List.mem_append_right _ ht)))
        (paramLive := rc.2)
      have hN := ihN (fun t ht => hAgree t (List.mem_append_right _ ht)) (paramLive := rc.2)
      simp only [bind, Except.bind, hY, hN]
  | secret inner ih | consume inner ih | emit _ inner ih =>
    intro live; simp only [checkCallExpr, ih hAgree (paramLive := live)]
  | callSym callee arg ihA =>
    intro live
    have hEq := hAgree callee List.mem_cons_self
    have hA := ihA (fun t ht => hAgree t (List.mem_cons_of_mem _ ht)) (paramLive := live)
    simp only [checkCallExpr, hEq, hA]

end SAL.Calls
