module sal_crypto_keyring_bug {
  import sal_crypto_types.* from "./sal_crypto_types"
  import sal_crypto_machine.* from "./sal_crypto_machine"
  import sal_crypto_keyring.* from "./sal_crypto_keyring"
  import sal_crypto_invariants.* from "./sal_crypto_invariants"

  // Planted bug: rotation destroys the previous key while messages sealed under it are in flight.
  action step = stepWith({ ...noBugs, rotateDropsPrevious: true })
}
