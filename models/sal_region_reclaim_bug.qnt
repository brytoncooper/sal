module sal_region_reclaim_bug {
  import sal_closures_types.* from "./sal_closures_types"
  import sal_closures_machine.* from "./sal_closures_machine"
  import sal_closures_step.* from "./sal_closures_step"
  import sal_closures_invariants.* from "./sal_closures_invariants"

  // Planted bug: reclamation frees regions by creating task instead of owning scope.
  action step = stepWith({ ...noBugs, reclaimByCreator: true })
}
