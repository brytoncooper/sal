module sal_compiler_dupwork_bug {
  import sal_compiler_machine.* from "./sal_compiler_machine"
  import sal_compiler_invariants.* from "./sal_compiler_invariants"

  // Real nondeterministic scheduler with claim-time cache-hit short-circuiting disabled.
  action step = stepScheduler(false, false, true)
}
