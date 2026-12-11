module sal_crypto_downgrade_bug {
  import sal_crypto_types.* from "./sal_crypto_types"
  import sal_crypto_machine.* from "./sal_crypto_machine"
  import sal_crypto_keyring.* from "./sal_crypto_keyring"
  import sal_crypto_invariants.* from "./sal_crypto_invariants"

  // Planted bug: `PostQuantumStrict` admits a classical `compat` suite.
  action step = stepWith({ ...noBugs, strictAcceptsCompat: true })
}
