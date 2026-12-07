import SAL.Choice.MatchTyping

namespace SAL.Choice

private theorem evalArms_selected (decls : Decls) (env : Bindings Val) (tag : Nat)
    (payload : Val) (arms : Arms) {arm : Arm} (selected : selectArm arms tag = some arm) :
    evalArms decls env tag payload arms = eval decls ((arm.2.1, payload) :: env) arm.2.2 := by
  cases arms with
  | nil => simp [selectArm, Arms.toList] at selected
  | cons armTag binder body rest =>
    by_cases same : armTag = tag
    · have equal : (armTag, binder, body) = arm := by
        simpa [selectArm, Arms.toList, same] using selected
      subst arm
      simp [evalArms, same]
    · have restSelected : selectArm rest tag = some arm := by
        simpa [selectArm, Arms.toList, same] using selected
      rw [evalArms]
      simp only [beq_iff_eq, same, ↓reduceIte]
      exact evalArms_selected decls env tag payload rest restSelected
termination_by structural arms

theorem eval_match_selected {decls : Decls} {env : Bindings Val} {choice : String}
    {scrutinee : Expr} {arms : Arms} {value payload : Val} {tag : Nat} {variant : Variant}
    {arm : Arm} (scrutineeResult : eval decls env scrutinee = .ok value)
    (resolved : resolve decls choice value = .ok (tag, payload, variant))
    (selected : selectArm arms tag = some arm) :
    eval decls env (.matchChoice choice scrutinee arms) =
      eval decls ((arm.2.1, payload) :: env) arm.2.2 := by
  rw [eval]
  simp only [scrutineeResult, resolved, Bind.bind, Except.bind]
  exact evalArms_selected decls env tag payload arms selected

theorem eval_typed {decls : Decls} {ctx : Bindings Ty} {expr : Expr} {ty : Ty}
    (typed : HasType decls ctx expr ty) {env : Bindings Val} (envTyped : EnvTyped decls ctx env) :
    ∃ value, eval decls env expr = .ok value ∧ value.typeOf? decls = some ty := by
  induction typed generalizing env with
  | literal typed => exact ⟨_, by rw [eval], typed⟩
  | slot found =>
    obtain ⟨value, stored, typed⟩ := envTyped _ _ found
    exact ⟨value, by rw [eval]; simp [stored], typed⟩
  | matchChoice declared _ covered _ _ scrutineeIH armIH =>
    obtain ⟨value, evaluated, valueTyped⟩ := scrutineeIH envTyped
    obtain ⟨tag, payload, variant, resolved, variantAtTag, payloadTyped⟩ :=
      resolve_typed declared valueTyped
    obtain ⟨arm, selected, tagEq, member⟩ := selectArm_covered covered variantAtTag
    obtain ⟨result, bodyResult, resultTyped⟩ :=
      armIH arm member variant (tagEq ▸ variantAtTag) (envTyped.bind arm.2.1 payloadTyped)
    exact ⟨result, (eval_match_selected evaluated resolved selected).trans bodyResult, resultTyped⟩

/-- The valid scrutinee selects a declared arm, binds its typed payload, and evaluates successfully. -/
theorem exhaustive_match_progress {decls : Decls} {ctx : Bindings Ty} {env : Bindings Val}
    {choice : String} {decl : ChoiceDecl} {scrutinee : Expr} {arms : Arms} {ty : Ty}
    (typed : HasType decls ctx (.matchChoice choice scrutinee arms) ty)
    (envTyped : EnvTyped decls ctx env) (declared : lookup decls choice = some decl) :
    ∃ value tag payload variant arm result,
      eval decls env scrutinee = .ok value ∧
      resolve decls choice value = .ok (tag, payload, variant) ∧
      decl.variants[tag]? = some variant ∧
      selectArm arms tag = some arm ∧ arm.1 = tag ∧ arm ∈ arms.toList ∧
      payload.typeOf? decls = some variant.payloadTy ∧
      lookup ((arm.2.1, payload) :: env) arm.2.1 = some payload ∧
      eval decls ((arm.2.1, payload) :: env) arm.2.2 = .ok result ∧
      eval decls env (.matchChoice choice scrutinee arms) = .ok result ∧
      result.typeOf? decls = some ty := by
  cases typed with
  | matchChoice declared' scrutineeTyped covered _ armsTyped =>
    have sameDecl := Option.some.inj (declared'.symm.trans declared)
    subst decl
    obtain ⟨value, evaluated, valueTyped⟩ := eval_typed scrutineeTyped envTyped
    obtain ⟨tag, payload, variant, resolved, variantAtTag, payloadTyped⟩ :=
      resolve_typed declared valueTyped
    obtain ⟨arm, selected, tagEq, member⟩ := selectArm_covered covered variantAtTag
    obtain ⟨result, bodyResult, resultTyped⟩ := eval_typed
      (armsTyped arm member variant (tagEq ▸ variantAtTag)) (envTyped.bind arm.2.1 payloadTyped)
    exact ⟨value, tag, payload, variant, arm, result, evaluated, resolved, variantAtTag,
      selected, tagEq, member, payloadTyped, by simp [lookup], bodyResult,
      (eval_match_selected evaluated resolved selected).trans bodyResult, resultTyped⟩

end SAL.Choice
