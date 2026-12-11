module sal_crypto_keyring {
  import sal_crypto_types.* from "./sal_crypto_types"
  import sal_crypto_machine.* from "./sal_crypto_machine"

  // ---- KeyRing: atomic rotation, drain, revocation, decryption ----

  // Atomic rotation: current -> previous -> retired (decrypt-only until drained).
  action rotate(bugs: Bugs): bool = {
    val old = crypto.previous
    val keepOld = old != NO_KEY and not(bugs.rotateDropsPrevious)
    val dropOld = old != NO_KEY and bugs.rotateDropsPrevious
    all {
      crypto.nextKey < MAX_KEYS,
      crypto' = {
        ...crypto,
        nextKey: crypto.nextKey + 1,
        current: crypto.nextKey,
        previous: crypto.current,
        retired: if (keepOld) crypto.retired.union(Set(old)) else crypto.retired,
        destroyed: if (dropOld) crypto.destroyed.union(Set(old)) else crypto.destroyed,
      },
    }
  }

  // A retired key is destroyed only after every message sealed under it was opened.
  pure def canDestroy(c: Crypto, k: int): bool =
    k.in(c.retired) and not(c.inFlight.exists(m => m.key == k))

  action destroyRetired(k: int): bool = all {
    canDestroy(crypto, k),
    crypto' = {
      ...crypto,
      retired: crypto.retired.exclude(Set(k)),
      destroyed: crypto.destroyed.union(Set(k)),
    },
  }

  // Revoking a compromised non-current key purges (rejects) everything sealed under it.
  action revoke(k: int): bool = {
    val purged = crypto.inFlight.filter(m => m.key == k)
    all {
      k != crypto.current, k == crypto.previous or k.in(crypto.retired),
      crypto' = {
        ...crypto,
        previous: if (crypto.previous == k) NO_KEY else crypto.previous,
        retired: crypto.retired.exclude(Set(k)),
        revoked: crypto.revoked.union(Set(k)),
        inFlight: crypto.inFlight.exclude(purged),
        rejected: crypto.rejected.concat(purged.fold([], (acc, m) => acc.append(m.msg))),
      },
    }
  }

  pure def canOpen(c: Crypto, msgId: int): bool =
    c.inFlight.exists(m => m.msg == msgId and m.key.in(decryptKeys(c)))

  action open(msgId: int): bool = {
    val hit = crypto.inFlight.filter(m => m.msg == msgId)
    all {
      canOpen(crypto, msgId),
      crypto' = {
        ...crypto,
        inFlight: crypto.inFlight.exclude(hit),
        opened: crypto.opened.concat(hit.fold([], (acc, m) => acc.append({ msg: m.msg, key: m.key }))),
      },
    }
  }

  // Nondeterministic transition relation; each planted bug flips exactly one flag in `bugs`.
  action stepWith(bugs: Bugs): bool = {
    nondet p = policies.oneOf()
    nondet s = suites.oneOf()
    nondet n = 1.to(MAX_NONCES).oneOf()
    nondet k = 0.to(MAX_KEYS - 1).oneOf()
    nondet m = 1.to(MAX_MSGS).oneOf()
    any {
      setPolicy(p), handshake(s, bugs), issueNonce, seal(n, bugs),
      rotate(bugs), destroyRetired(k), revoke(k), open(m),
    }
  }
}
