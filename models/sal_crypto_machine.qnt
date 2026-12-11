module sal_crypto_machine {
  import sal_crypto_types.* from "./sal_crypto_types"

  var crypto: Crypto

  pure val initialCrypto: Crypto = {
    policy: PostQuantumStrict, accepted: [],
    nextNonce: 1, liveNonces: Set(), usedNonces: [],
    nextKey: 1, current: 0, previous: NO_KEY, retired: Set(), revoked: Set(), destroyed: Set(),
    nextMsg: 1, inFlight: Set(), opened: [], rejected: [],
  }

  action init = crypto' = initialCrypto

  // ---- CryptoPolicy negotiation ----

  action setPolicy(p: Policy): bool = crypto' = { ...crypto, policy: p }

  pure def canHandshake(c: Crypto, s: Suite, bugs: Bugs): bool =
    admissible(c.policy, s, bugs) and c.accepted.length() < MAX_HANDSHAKES

  action handshake(s: Suite, bugs: Bugs): bool = all {
    canHandshake(crypto, s, bugs),
    crypto' = { ...crypto, accepted: crypto.accepted.append({ policy: crypto.policy, suite: s }) },
  }

  // ---- Linear `must record EphemeralNonce` ----

  action issueNonce: bool = all {
    crypto.nextNonce <= MAX_NONCES,
    crypto' = {
      ...crypto,
      nextNonce: crypto.nextNonce + 1,
      liveNonces: crypto.liveNonces.union(Set(crypto.nextNonce)),
    },
  }

  // Sealing consumes the linear nonce: it leaves the live set forever.
  pure def canSeal(c: Crypto, n: int): bool = n.in(c.liveNonces) and c.nextMsg <= MAX_MSGS

  action seal(n: int, bugs: Bugs): bool = all {
    canSeal(crypto, n),
    crypto' = {
      ...crypto,
      nextMsg: crypto.nextMsg + 1,
      liveNonces: if (bugs.reuseNonce) crypto.liveNonces else crypto.liveNonces.exclude(Set(n)),
      usedNonces: crypto.usedNonces.append(n),
      inFlight: crypto.inFlight.union(Set({ msg: crypto.nextMsg, key: crypto.current, nonce: n })),
    },
  }
}
