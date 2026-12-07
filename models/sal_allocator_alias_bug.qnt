module sal_allocator_alias_bug {
  import sal_allocator_machine.* from "./sal_allocator_machine"
  import sal_allocator_invariants.* from "./sal_allocator_invariants"

  // Real nondeterministic allocator with borrow-disjointness checking disabled.
  action step = stepWith(false, true)
}
