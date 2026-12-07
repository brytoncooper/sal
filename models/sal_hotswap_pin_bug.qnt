module sal_hotswap_pin_bug {
  import sal_hotswap_machine.* from "./sal_hotswap_machine"
  import sal_hotswap_invariants.* from "./sal_hotswap_invariants"

  // The same nondeterministic model skips decrementing epochPins on call finish.
  action step = stepHotSwapWith(false, false, true)
}
