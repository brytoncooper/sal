module sal_dst_interleaving_bug {
  import sal_dst_machine.* from "./sal_dst_machine"
  import sal_dst_invariants.* from "./sal_dst_invariants"

  // The same nondeterministic model executes duplicate deliveries.
  action step = stepDstWith(true)
}
