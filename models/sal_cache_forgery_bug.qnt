module sal_cache_forgery_bug {
  import sal_proof_cache_types.* from "./sal_proof_cache_types"
  import sal_proof_cache_machine.* from "./sal_proof_cache_machine"
  import sal_proof_cache_invariants.* from "./sal_proof_cache_invariants"

  // Planted bug: cache entries are trusted without verifying their HMAC tag.
  action step = stepWith({ ...noBugs, acceptForged: true })
}
