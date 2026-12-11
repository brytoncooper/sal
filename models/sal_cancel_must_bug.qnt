module sal_cancel_must_bug {
  import sal_closures_types.* from "./sal_closures_types"
  import sal_closures_machine.* from "./sal_closures_machine"
  import sal_closures_step.* from "./sal_closures_step"
  import sal_closures_invariants.* from "./sal_closures_invariants"

  // Planted bug: cancelling a task silently drops `must` resources it is sending or receiving.
  action step = stepWith({ ...noBugs, leakOnCancel: true })
}
