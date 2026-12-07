import SAL.Choice.MatchModel

namespace SAL.Choice

inductive HasType (decls : Decls) : Bindings Ty → Expr → Ty → Prop where
  | literal : value.typeOf? decls = some ty → HasType decls ctx (.literal value) ty
  | slot : lookup ctx name = some ty → HasType decls ctx (.slot name) ty
  | matchChoice :
      lookup decls choice = some decl →
      HasType decls ctx scrutinee (.choice choice) →
      exhaustive decl arms = true →
      (∀ arm ∈ arms.toList, arm.1 < decl.variants.length) →
      (∀ arm ∈ arms.toList, ∀ variant, decl.variants[arm.1]? = some variant →
        HasType decls ((arm.2.1, variant.payloadTy) :: ctx) arm.2.2 ty) →
      HasType decls ctx (.matchChoice choice scrutinee arms) ty

def EnvTyped (decls : Decls) (ctx : Bindings Ty) (env : Bindings Val) : Prop :=
  ∀ name ty, lookup ctx name = some ty →
    ∃ value, lookup env name = some value ∧ value.typeOf? decls = some ty

theorem EnvTyped.bind {decls : Decls} {ctx : Bindings Ty} {env : Bindings Val}
    (typed : EnvTyped decls ctx env) (binder : String) {payload : Val} {ty : Ty}
    (payloadTyped : payload.typeOf? decls = some ty) :
    EnvTyped decls ((binder, ty) :: ctx) ((binder, payload) :: env) := by
  intro name resultTy found
  by_cases same : binder = name
  · have equal : ty = resultTy := by simpa [lookup, same] using found
    exact ⟨payload, by simp [lookup, same], equal ▸ payloadTyped⟩
  · have lookupCons {α : Type} (rest : Bindings α) (value : α) :
        lookup ((binder, value) :: rest) name = lookup rest name := by
      simp [lookup, same]
    rw [lookupCons] at found ⊢
    exact typed name resultTy found

theorem resolve_typed {decls : Decls} {choice : String} {decl : ChoiceDecl} {value : Val}
    (declared : lookup decls choice = some decl)
    (typed : value.typeOf? decls = some (.choice choice)) :
    ∃ tag payload variant, resolve decls choice value = .ok (tag, payload, variant) ∧
      decl.variants[tag]? = some variant ∧ payload.typeOf? decls = some variant.payloadTy := by
  cases value with
  | unit => simp [Val.typeOf?] at typed
  | nat n => simp [Val.typeOf?] at typed
  | bool b => simp [Val.typeOf?] at typed
  | tagged actual tag payload =>
    cases found : variantAt decls actual tag with
    | none => simp [Val.typeOf?, found] at typed
    | some variant =>
      by_cases payloadTyped : payload.typeOf? decls = some variant.payloadTy
      · have same : actual = choice := by
          simpa [Val.typeOf?, found, payloadTyped] using typed
        subst actual
        exact ⟨tag, payload, variant, by simp [resolve, found, payloadTyped],
          by simpa [variantAt, declared] using found, payloadTyped⟩
      · simp [Val.typeOf?, found, payloadTyped] at typed

theorem selectArm_covered {decl : ChoiceDecl} {arms : Arms} {tag : Nat}
    {variant : Variant} (covered : exhaustive decl arms = true)
    (declared : decl.variants[tag]? = some variant) :
    ∃ arm, selectArm arms tag = some arm ∧ arm.1 = tag ∧ arm ∈ arms.toList := by
  have bound := of_getElem?_eq_some declared
  have present := List.all_eq_true.mp covered tag (List.mem_range.mpr bound)
  cases found : selectArm arms tag with
  | none => simp [found] at present
  | some arm =>
    have same : arm.1 == tag := List.find?_some (p := fun candidate : Arm => candidate.1 == tag) found
    exact ⟨arm, rfl, by simpa using same, List.mem_of_find?_eq_some found⟩

end SAL.Choice
