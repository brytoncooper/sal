module sal_proof_cache_stale_bug {
  import sal_proof_cache_types.* from "./sal_proof_cache_types"
  import sal_proof_cache_machine.* from "./sal_proof_cache_machine"
  import sal_proof_cache_invariants.* from "./sal_proof_cache_invariants"

  // Planted bug: the cache key omits the function body, so an edit reuses a stale proof.
  action step = stepWith({ ...noBugs, keyOmitsBody: true })
}
