module sal_effect_poly_bug {
  import sal_closures_types.* from "./sal_closures_types"
  import sal_closures_machine.* from "./sal_closures_machine"
  import sal_closures_step.* from "./sal_closures_step"
  import sal_closures_invariants.* from "./sal_closures_invariants"

  // Planted bug: higher-order instantiation drops the callback's effect set.
  action step = stepWith({ ...noBugs, dropCbEffects: true })
}
