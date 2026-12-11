module sal_suspend_poly_bug {
  import sal_closures_types.* from "./sal_closures_types"
  import sal_closures_machine.* from "./sal_closures_machine"
  import sal_closures_step.* from "./sal_closures_step"
  import sal_closures_invariants.* from "./sal_closures_invariants"

  // Planted bug: higher-order instantiation drops the callback's `may_suspend` bit.
  action step = stepWith({ ...noBugs, dropCbSuspend: true })
}
