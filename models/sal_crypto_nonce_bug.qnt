module sal_crypto_nonce_bug {
  import sal_crypto_types.* from "./sal_crypto_types"
  import sal_crypto_machine.* from "./sal_crypto_machine"
  import sal_crypto_keyring.* from "./sal_crypto_keyring"
  import sal_crypto_invariants.* from "./sal_crypto_invariants"

  // Planted bug: sealing leaves the `EphemeralNonce` live, so it can be reused.
  action step = stepWith({ ...noBugs, reuseNonce: true })
}
