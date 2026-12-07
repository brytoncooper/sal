module sal_hotswap_rollback_bug {
  import sal_hotswap_machine.* from "./sal_hotswap_machine"
  import sal_hotswap_invariants.* from "./sal_hotswap_invariants"

  // The same nondeterministic model skips erasing the staged page on ABI-mismatch rollback.
  action step = stepHotSwapWith(false, true, false)
}
