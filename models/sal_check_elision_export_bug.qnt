module sal_check_elision_export_bug {
  import sal_proof_cache_types.* from "./sal_proof_cache_types"
  import sal_proof_cache_machine.* from "./sal_proof_cache_machine"
  import sal_proof_cache_invariants.* from "./sal_proof_cache_invariants"

  // Planted bug: an exported function loses its `requires` check on internal proofs.
  action step = stepWith({ ...noBugs, elideExported: true })
}
