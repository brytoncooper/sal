//! Verbatim copy of `worth-sal/authz/kernel.sal` (the native SAL port of Worth v2
//! `crates/worth-authz/src/kernel/`) without its `test` items, split into consts that each
//! stay under the 120-line symbol limit. [`kernel_source`] joins them in order.

mod adapters;

pub use adapters::{KERNEL_FOLD_BUDGET, KERNEL_ORACLES};

/// The whole kernel module source.
#[must_use]
pub fn kernel_source() -> String {
    [KERNEL_RIGHTS, KERNEL_TALLY_FIELD, KERNEL_VIEW, KERNEL_FOLD_BUDGET, KERNEL_ORACLES].concat()
}

pub const KERNEL_RIGHTS: &str = r#"-- Native SAL port of Worth v2 `crates/worth-authz/src/kernel/`
-- (rights.rs, tally.rs, field.rs, policy_fold.rs, budget.rs).
-- Pure `effects none` throughout, with checked arithmetic and contracts.

record Rights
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

-- ── rights.rs ───────────────────────────────────────────────────────────────

function readBit() returns UInt16
  return 0
end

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
"#;

pub const KERNEL_TALLY_FIELD: &str = r#"-- ── tally.rs ────────────────────────────────────────────────────────────────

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

-- ── field.rs ────────────────────────────────────────────────────────────────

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
"#;

pub const KERNEL_VIEW: &str = r#"function fieldView(access: FieldAccess, policy: FieldPolicy, sealedValue: Bool) returns FieldView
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

-- ── policy_fold.rs ──────────────────────────────────────────────────────────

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
"#;
