module sal_crypto_policy {
  import sal_crypto_types.* from "./sal_crypto_types"
  import sal_crypto_machine.* from "./sal_crypto_machine"
  import sal_crypto_keyring.* from "./sal_crypto_keyring"
  import sal_crypto_invariants.* from "./sal_crypto_invariants"

  action step = stepWith(noBugs)

  action check(condition: bool): bool = all { assert(condition), crypto' = crypto }

  pure val classical = { kem: "X25519", sig: "Ed25519" }
  pure val hybridKemCompatSig = { kem: "X25519MLKEM768", sig: "Ed25519" }
  pure val hybrid = { kem: "X25519MLKEM768", sig: "ML-DSA-65" }

  run strictRejectsCompatTest =
    init.then(check(and {
      not(canHandshake(crypto, classical, noBugs)),
      not(canHandshake(crypto, hybridKemCompatSig, noBugs)),
      not(canHandshake(crypto, { kem: "X25519", sig: "ML-DSA-65" }, noBugs)),
    }))
      .then(handshake(hybrid, noBugs))
      .then(handshake({ kem: "ML-KEM-768", sig: "SLH-DSA" }, noBugs))
      .then(check(InvAll and crypto.accepted.length() == 2))

  run hybridPreferredCompatFallbackTest =
    init.then(setPolicy(HybridPreferred)).then(handshake(classical, noBugs))
      .then(setPolicy(PostQuantumStrict))
      .then(check(InvAll and not(canHandshake(crypto, classical, noBugs))))

  run nonceSingleUseTest =
    init.then(issueNonce).then(issueNonce).then(seal(1, noBugs))
      .then(check(InvAll and not(canSeal(crypto, 1)) and canSeal(crypto, 2)))
      .then(seal(2, noBugs))
      .then(check(InvAll and crypto.usedNonces == [1, 2] and crypto.liveNonces == Set()))

  run rotationKeepsInFlightDecryptableTest =
    init.then(issueNonce).then(issueNonce).then(seal(1, noBugs))
      .then(rotate(noBugs)).then(seal(2, noBugs)).then(rotate(noBugs))
      .then(check(and {
        InvAll, crypto.current == 2, crypto.previous == 1, crypto.retired == Set(0),
        not(canDestroy(crypto, 0)), canOpen(crypto, 1), canOpen(crypto, 2),
      }))
      .then(open(1))
      .then(check(InvAll and canDestroy(crypto, 0)))
      .then(destroyRetired(0)).then(open(2))
      .then(check(and {
        InvAll, crypto.destroyed == Set(0), crypto.inFlight == Set(),
        crypto.opened == [{ msg: 1, key: 0 }, { msg: 2, key: 1 }],
      }))

  run revocationNeverResurrectsTest =
    init.then(issueNonce).then(seal(1, noBugs)).then(rotate(noBugs))
      .then(revoke(0))
      .then(check(and {
        InvAll, crypto.previous == NO_KEY, crypto.revoked == Set(0),
        crypto.rejected == [1], not(canOpen(crypto, 1)),
      }))
      .then(rotate(noBugs)).then(rotate(noBugs))
      .then(check(InvAll and crypto.retired == Set(1) and not(0.in(decryptKeys(crypto)))))
}
