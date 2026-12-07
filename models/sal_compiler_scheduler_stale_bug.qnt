module sal_compiler_scheduler_stale_bug {
  import sal_compiler_machine.* from "./sal_compiler_machine"
  import sal_compiler_invariants.* from "./sal_compiler_invariants"

  // Real nondeterministic scheduler with the stale-publish freshness guard disabled.
  action step = stepSchedulerWith(true, false)
}
