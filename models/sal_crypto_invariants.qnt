module sal_crypto_invariants {
  import sal_crypto_types.* from "./sal_crypto_types"
  import sal_crypto_machine.* from "./sal_crypto_machine"

  // `PostQuantumStrict` never admitted a classical-only / `compat` suite.
  val InvStrictNoDowngrade = crypto.accepted.foldl(true, (acc, h) =>
    acc and (h.policy == PostQuantumStrict implies isPostQuantum(h.suite)))

  // Every `EphemeralNonce` is sealed at most once and never stays live after use.
  val InvNonceSingleUse = and {
    crypto.usedNonces.foldl(true, (acc, n) => acc and countIn(crypto.usedNonces, n) == 1),
    crypto.usedNonces.foldl(true, (acc, n) => acc and not(n.in(crypto.liveNonces))),
    crypto.inFlight.map(m => m.nonce).size() == crypto.inFlight.size(),
  }

  // Rotation is atomic: the ring always has a fresh current key, every in-flight message
  // stays decryptable, and revoked/destroyed keys are never resurrected.
  val InvKeyRingAtomic = and {
    crypto.current == crypto.nextKey - 1,
    crypto.previous != crypto.current,
    crypto.previous == NO_KEY or crypto.previous < crypto.current,
    not(crypto.current.in(crypto.retired)),
    decryptKeys(crypto).intersect(crypto.revoked.union(crypto.destroyed)) == Set(),
    crypto.revoked.intersect(crypto.destroyed) == Set(),
    crypto.inFlight.forall(m => m.key.in(decryptKeys(crypto))),
  }

  val InvAll = and { InvStrictNoDowngrade, InvNonceSingleUse, InvKeyRingAtomic }
}
