module sal_solver_desync_bug {
  import sal_proof_cache_types.* from "./sal_proof_cache_types"
  import sal_proof_cache_machine.* from "./sal_proof_cache_machine"
  import sal_proof_cache_invariants.* from "./sal_proof_cache_invariants"

  // Planted bug: a timeout neither restarts the worker nor checks the echo marker.
  action step = stepWith({ ...noBugs, trustUnframed: true })
}
