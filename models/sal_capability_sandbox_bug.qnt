module sal_capability_sandbox_bug {
  import sal_capability_types.* from "./sal_capability_types"
  import sal_capability_machine.* from "./sal_capability_machine"
  import sal_capability_invariants.* from "./sal_capability_invariants"

  // Real nondeterministic sandbox where privileged calls forget to remove used tokens from liveTokens.
  action step = stepSandboxWith(false)
}
