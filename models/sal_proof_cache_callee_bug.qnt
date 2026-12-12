module sal_proof_cache_callee_bug {
  import sal_proof_cache_types.* from "./sal_proof_cache_types"
  import sal_proof_cache_machine.* from "./sal_proof_cache_machine"
  import sal_proof_cache_invariants.* from "./sal_proof_cache_invariants"

  // Planted bug: the cache key omits a transparent callee / spec helper body.
  action step = stepWith({ ...noBugs, keyOmitsCallee: true })
}
