module sal_hotswap_bug {
  import sal_hotswap_machine.* from "./sal_hotswap_machine"
  import sal_hotswap_invariants.* from "./sal_hotswap_invariants"

  // The same nondeterministic model omits the epoch-pin retirement guard.
  action step = stepHotSwapWith(true, false, false)
}
