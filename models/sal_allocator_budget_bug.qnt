module sal_allocator_budget_bug {
  import sal_allocator_machine.* from "./sal_allocator_machine"
  import sal_allocator_invariants.* from "./sal_allocator_invariants"

  // A return that leaves the outermost frame forgets its scope-exit drops.
  action step = stepWithCleanup(true)
}
