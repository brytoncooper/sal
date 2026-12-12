//! The worth-authz kernel fixture (a self-contained port of `worth-sal/authz/kernel.sal`, pure
//! functions only) with its `ensures` contracts and `law`s, split into sections.

/// Records and choices of the authz kernel.
pub const TYPES: &str = r"record Rights
  builtin: UInt16
  custom: UInt64
end

record Tally
  allow: Rights
  deny: Rights
  conflict: Rights
end

choice FieldPolicy
  Open
  Sensitive
  Capability(slot: UInt32)
  Secret
end

record FieldBits
  disclosed: Bool
  revealable: Bool
  sealed: Bool
end

choice FieldAccess
  AccessWithheld
  AccessSealed
  AccessRevealable
  AccessObserved
end

choice FieldView
  ViewWithheld
  ViewPlain
  ViewRedacted
  ViewRevealable
  ViewUnsealed
  ViewMisplaced
end

choice PolicyFold
  Strictest(policy: FieldPolicy)
  Conflicted
end

choice Feed
  Admit(policy: FieldPolicy)
  Refuse
end

";

/// Rights bit sets: union algebra and bit bounds.
pub const RIGHTS: &str = r"-- ── rights ──

function readSensitiveBit() returns UInt16
  return 1
end

function revealBit() returns UInt16
  return 2
end

function emptyRights() returns Rights
  return Rights(builtin: 0, custom: 0)
end

function rightsUnion(a: Rights, b: Rights) returns Rights
  return Rights(builtin: a.builtin | b.builtin, custom: a.custom | b.custom)
end

function rightsNone(rights: Rights) returns Bool
  return rights.builtin == 0 and rights.custom == 0
end

function holdsBuiltin(rights: Rights, bit: UInt16) returns Bool
  return bit < 16 and ((rights.builtin >> bit) & 1) == 1
end

function holdsCustom(rights: Rights, slot: UInt32) returns Bool
  return slot < 64 and ((rights.custom >> (slot as UInt64)) & 1) == 1
end

law unionCommutes(a: Rights, b: Rights)
  ensures rightsUnion(a, b) == rightsUnion(b, a)
end

law unionAssociates(a: Rights, b: Rights, c: Rights)
  ensures rightsUnion(rightsUnion(a, b), c) == rightsUnion(a, rightsUnion(b, c))
end

law unionIdempotent(a: Rights)
  ensures rightsUnion(a, a) == a
end

law unionIdentity(a: Rights)
  ensures rightsUnion(a, emptyRights()) == a
  ensures rightsUnion(emptyRights(), a) == a
end

law emptyHoldsNone()
  ensures rightsNone(emptyRights())
end

law builtinBitBound(r: Rights, bit: UInt16)
  ensures holdsBuiltin(r, bit) implies bit < 16
end

law customSlotBound(r: Rights, slot: UInt32)
  ensures holdsCustom(r, slot) implies slot < 64
end

";

/// Separation-of-duty tally and quorum.
pub const TALLY: &str = r"-- ── tally ──

function tallyUnion(a: Tally, b: Tally) returns Tally
  return Tally(
    allow: rightsUnion(a.allow, b.allow),
    deny: rightsUnion(a.deny, b.deny),
    conflict: rightsUnion(a.conflict, b.conflict)
  )
end

function branchRowShare(branch: Tally) returns Tally
  ensures rightsNone(result.allow)
  return Tally(allow: emptyRights(), deny: branch.deny, conflict: branch.conflict)
end

function approvalHolds(allowed: Bool, separate: Bool, excluded: Option<Bool>) returns Option<Bool>
  if not allowed
    return Some(false)
  else if separate
    return excluded
  else
    return Some(true)
  end
end

function quorumTally(holding: UInt64, needed: UInt64, unknown: Bool) returns Option<Bool>
  if holding >= needed
    return Some(true)
  else if unknown
    return None
  else
    return Some(false)
  end
end

function decided(o: Option<Bool>, v: Bool) returns Bool
  return match o
    case Some(x)
      x == v
    case None
      false
  end
end

function undecided(o: Option<Bool>) returns Bool
  return match o
    case None
      true
    case Some(x)
      false
  end
end

law tallyUnionCommutes(a: Tally, b: Tally)
  ensures tallyUnion(a, b) == tallyUnion(b, a)
end

law branchShareSeparates(t: Tally)
  ensures branchRowShare(t).deny == t.deny and branchRowShare(t).conflict == t.conflict
  ensures rightsNone(tallyUnion(branchRowShare(t), branchRowShare(t)).allow)
end

law disallowedNeverApproves(separate: Bool, excluded: Option<Bool>)
  ensures decided(approvalHolds(false, separate, excluded), false)
end

law unseparatedApproves(excluded: Option<Bool>)
  ensures decided(approvalHolds(true, false, excluded), true)
end

law quorumReached(holding: UInt64, needed: UInt64, unknown: Bool)
  requires holding >= needed
  ensures decided(quorumTally(holding, needed, unknown), true)
end

law quorumUnknownOnlyWhenUnknown(holding: UInt64, needed: UInt64, unknown: Bool)
  ensures undecided(quorumTally(holding, needed, unknown)) implies (unknown and holding < needed)
end

";

/// Field disclosure bits and access.
pub const FIELD: &str = r"-- ── field ──

function fieldBits(policy: FieldPolicy, rights: Rights) returns FieldBits
  ensures (not result.revealable) or (result.disclosed and not result.sealed)
  ensures (not result.sealed) or result.disclosed
  return match policy
    case Open
      FieldBits(disclosed: true, revealable: false, sealed: false)
    case Sensitive
      FieldBits(disclosed: holdsBuiltin(rights, readSensitiveBit()), revealable: false, sealed: false)
    case Capability(slot)
      FieldBits(disclosed: holdsCustom(rights, slot), revealable: false, sealed: false)
    case Secret
      let mayReveal = holdsBuiltin(rights, revealBit())
      FieldBits(disclosed: true, revealable: mayReveal, sealed: not mayReveal)
  end
end

function fieldAccess(visible: Bool, bits: FieldBits) returns FieldAccess
  if not visible or not bits.disclosed
    return AccessWithheld
  else if bits.sealed
    return AccessSealed
  else if bits.revealable
    return AccessRevealable
  else
    return AccessObserved
  end
end

";

/// Field view resolution.
pub const VIEW: &str = r"function fieldView(access: FieldAccess, policy: FieldPolicy, sealedValue: Bool) returns FieldView
  return match access
    case AccessWithheld
      ViewWithheld
    case AccessSealed
      match policy
        case Secret
          if not sealedValue
            ViewUnsealed
          else
            ViewRedacted
          end
        else
          if sealedValue
            ViewMisplaced
          else
            ViewWithheld
          end
      end
    case AccessRevealable
      match policy
        case Secret
          if not sealedValue
            ViewUnsealed
          else
            ViewRevealable
          end
        else
          if sealedValue
            ViewMisplaced
          else
            ViewWithheld
          end
      end
    case AccessObserved
      match policy
        case Secret
          if not sealedValue
            ViewUnsealed
          else
            ViewRedacted
          end
        else
          if sealedValue
            ViewMisplaced
          else
            ViewPlain
          end
      end
  end
end

";

/// Disclosure invariants and capability non-interference.
pub const FIELD_LAWS: &str = r"law invisibleIsWithheld(bits: FieldBits)
  ensures fieldAccess(false, bits) == AccessWithheld
end

law withheldViewsNothing(policy: FieldPolicy, sealedValue: Bool)
  ensures fieldView(AccessWithheld, policy, sealedValue) == ViewWithheld
end

law sealedNeverObserved(policy: FieldPolicy, rights: Rights, visible: Bool)
  ensures fieldBits(policy, rights).sealed implies fieldAccess(visible, fieldBits(policy, rights)) == AccessSealed or fieldAccess(visible, fieldBits(policy, rights)) == AccessWithheld
end

law openAlwaysObservable(rights: Rights)
  ensures fieldAccess(true, fieldBits(Open, rights)) == AccessObserved
end

law capabilityNonInterference(slot: UInt32, visible: Bool, first: Rights, second: Rights)
  requires holdsCustom(first, slot) == holdsCustom(second, slot)
  ensures fieldAccess(visible, fieldBits(Capability(slot: slot), first)) == fieldAccess(visible, fieldBits(Capability(slot: slot), second))
end

law sensitiveNonInterference(visible: Bool, first: Rights, second: Rights)
  requires holdsBuiltin(first, readSensitiveBit()) == holdsBuiltin(second, readSensitiveBit())
  ensures fieldAccess(visible, fieldBits(Sensitive, first)) == fieldAccess(visible, fieldBits(Sensitive, second))
end

";

/// Policy fold: order independence of the strictest-policy fold.
pub const FOLD: &str = r"-- ── policy_fold ──

function stricter(left: PolicyFold, right: FieldPolicy) returns PolicyFold
  return match left
    case Conflicted
      Conflicted
    case Strictest(heldPolicy)
      match right
        case Secret
          Strictest(policy: Secret)
        case Open
          left
        case Sensitive
          match heldPolicy
            case Secret
              Strictest(policy: Secret)
            case Capability(slot)
              Conflicted
            else
              Strictest(policy: Sensitive)
          end
        case Capability(nextSlot)
          match heldPolicy
            case Secret
              Strictest(policy: Secret)
            case Sensitive
              Conflicted
            case Capability(heldSlot)
              if heldSlot == nextSlot
                left
              else
                Conflicted
              end
            case Open
              Strictest(policy: Capability(slot: nextSlot))
          end
      end
  end
end

function feed(fold: PolicyFold) returns Feed
  return match fold
    case Conflicted
      Refuse
    case Strictest(policy)
      match policy
        case Secret
          Refuse
        else
          Admit(policy: policy)
      end
  end
end

law foldOrderIndependent(f: PolicyFold, a: FieldPolicy, b: FieldPolicy)
  ensures feed(stricter(stricter(f, a), b)) == feed(stricter(stricter(f, b), a))
end

law secretAbsorbs(f: PolicyFold)
  ensures feed(stricter(f, Secret)) == Refuse
end

law conflictSticks(p: FieldPolicy)
  ensures stricter(Conflicted, p) == Conflicted
end

law openIsNeutral(f: PolicyFold)
  ensures stricter(f, Open) == f
end

";

/// Budget charging: overflow freedom and budget bound.
pub const BUDGET: &str = r"-- ── budget ──

function chargedWithin(o: Option<UInt64>, budget: UInt64) returns Bool
  return match o
    case Some(v)
      v <= budget
    case None
      true
  end
end

function chargeRoot(budget: UInt64) returns Option<UInt64>
  ensures chargedWithin(result, budget)
  if budget >= 1
    return Some(1)
  else
    return None
  end
end

function charge(budget: UInt64, charged: UInt64, cost: UInt64) returns Option<UInt64>
  requires charged <= budget
  ensures chargedWithin(result, budget)
  if cost <= budget - charged
    return Some(charged + cost)
  else
    return None
  end
end

law chargeStaysWithinBudget(budget: UInt64, charged: UInt64, cost: UInt64)
  requires charged <= budget
  ensures chargedWithin(charge(budget, charged, cost), budget)
end

law chargeAdmitsWhatFits(budget: UInt64, charged: UInt64, cost: UInt64)
  requires charged <= budget and cost <= budget - charged
  ensures not chargedWithin(charge(budget, charged, cost), 0) or charged + cost == 0
end
";

/// The whole fixture, in declaration order.
pub fn authz_source() -> String {
    [TYPES, RIGHTS, TALLY, FIELD, VIEW, FIELD_LAWS, FOLD, BUDGET].concat()
}
