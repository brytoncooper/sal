module sal_crypto_types {
  // Phase 1.0.1: post-quantum `CryptoPolicy`, atomic `KeyRing` rotation and
  // single-use `must record EphemeralNonce`.

  type Policy = PostQuantumStrict | HybridPreferred
  type Suite = { kem: str, sig: str }
  type Handshake = { policy: Policy, suite: Suite }
  type Sealed = { msg: int, key: int, nonce: int }
  type Opened = { msg: int, key: int }

  // Each flag disables exactly one safety mechanism; only planted bug models set them.
  type Bugs = { strictAcceptsCompat: bool, reuseNonce: bool, rotateDropsPrevious: bool }
  pure val noBugs: Bugs = { strictAcceptsCompat: false, reuseNonce: false, rotateDropsPrevious: false }

  type Crypto = {
    policy: Policy,
    accepted: List[Handshake],
    nextNonce: int, liveNonces: Set[int], usedNonces: List[int],
    nextKey: int, current: int, previous: int,
    retired: Set[int], revoked: Set[int], destroyed: Set[int],
    nextMsg: int, inFlight: Set[Sealed], opened: List[Opened], rejected: List[int],
  }

  pure val NO_KEY = -1
  pure val MAX_NONCES = 5
  pure val MAX_KEYS = 5
  pure val MAX_MSGS = 5
  pure val MAX_HANDSHAKES = 4

  // Key establishment needs ML-KEM, alone or in the `X25519MLKEM768` hybrid; signatures
  // need ML-DSA or SLH-DSA. Bare `X25519` / `Ed25519` are classical-only `compat` primitives.
  pure val pqKems = Set("ML-KEM-768", "X25519MLKEM768")
  pure val pqSigs = Set("ML-DSA-65", "SLH-DSA")
  pure val kems = pqKems.union(Set("X25519"))
  pure val sigs = pqSigs.union(Set("Ed25519"))
  pure val suites: Set[Suite] = tuples(kems, sigs).map(p => { kem: p._1, sig: p._2 })
  pure val policies = Set(PostQuantumStrict, HybridPreferred)

  pure def isPostQuantum(s: Suite): bool = s.kem.in(pqKems) and s.sig.in(pqSigs)

  // `HybridPreferred` offers `X25519MLKEM768` first but may fall back to classical compat;
  // `PostQuantumStrict` fails closed on any suite with a classical-only primitive.
  pure def admissible(p: Policy, s: Suite, bugs: Bugs): bool = match p {
    | PostQuantumStrict => isPostQuantum(s) or bugs.strictAcceptsCompat
    | HybridPreferred => true
  }

  pure def countIn(xs: List[int], x: int): int = xs.select(y => y == x).length()

  // Keys that may still decrypt/verify: current, previous, and drained-on-demand retired keys.
  pure def decryptKeys(c: Crypto): Set[int] =
    Set(c.current).union(if (c.previous == NO_KEY) Set() else Set(c.previous)).union(c.retired)
}
