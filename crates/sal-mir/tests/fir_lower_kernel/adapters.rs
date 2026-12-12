//! Second half of the `kernel.sal` fixture (see the parent module).

pub const KERNEL_FOLD_BUDGET: &str = r#"function strictest(policies: Slice<FieldPolicy>) returns PolicyFold
  var fold: PolicyFold = Strictest(policy: Open)
  for i in 0..sliceLength(policies)
    fold = stricter(fold, sliceGet(policies, i))
  end
  return fold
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

-- ── budget.rs ───────────────────────────────────────────────────────────────

function chargeRoot(budget: UInt64) returns Option<UInt64>
  if budget >= 1
    return Some(1)
  else
    return None
  end
end

function charge(budget: UInt64, charged: UInt64, cost: UInt64) returns Option<UInt64>
  requires charged <= budget
  if cost <= budget - charged
    return Some(charged + cost)
  else
    return None
  end
end

-- ── Integer-ABI adapters for differential oracle & `--release` benchmarks ───

function decodePolicy(tag: Int, slot: Int) returns FieldPolicy
  return match tag
    case 0
      Open
    case 1
      Sensitive
    case 2
      Capability(slot: slot as UInt32)
    else
      Secret
  end
end

function encodeAccess(access: FieldAccess) returns Int
  return match access
    case AccessWithheld
      0
    case AccessSealed
      1
    case AccessRevealable
      2
    case AccessObserved
      3
  end
end

function encodeView(view: FieldView) returns Int
  return match view
    case ViewWithheld
      0
    case ViewPlain
      1
    case ViewRedacted
      2
    case ViewRevealable
      3
    case ViewUnsealed
      4
    case ViewMisplaced
      5
  end
end

function encodeFold(fold: PolicyFold) returns Int
  return match fold
    case Conflicted
      -1
    case Strictest(policy)
      match policy
        case Open
          0
        case Sensitive
          1
        case Secret
          2
        case Capability(slot)
          100 + (slot as Int)
      end
  end
end
"#;

pub const KERNEL_ORACLES: &str = r#"function encodeOptBool(opt: Option<Bool>) returns Int
  return match opt
    case None
      -1
    case Some(v)
      if v
        1
      else
        0
      end
  end
end

function oracleFieldPipeline(
  visible: Int,
  policyTag: Int,
  capSlot: Int,
  builtinMask: Int,
  customMask: UInt64,
  sealedValue: Int
) returns Int
  let rights = Rights(builtin: builtinMask as UInt16, custom: customMask)
  let policy = decodePolicy(policyTag, capSlot)
  let bits = fieldBits(policy, rights)
  let access = fieldAccess(visible != 0, bits)
  let view = fieldView(access, policy, sealedValue != 0)
  return encodeAccess(access) * 16 + encodeView(view)
end

function oraclePolicyPair(leftTag: Int, leftSlot: Int, rightTag: Int, rightSlot: Int) returns Int
  let left = if leftTag < 0
    Conflicted
  else
    Strictest(policy: decodePolicy(leftTag, leftSlot))
  end
  let folded = stricter(left, decodePolicy(rightTag, rightSlot))
  let fed = match feed(folded)
    case Refuse
      0
    case Admit(p)
      1
  end
  return encodeFold(folded) * 4 + fed
end

function oracleApprovalAndQuorum(
  allowed: Int,
  separate: Int,
  excludedTag: Int,
  holding: Int,
  needed: Int,
  unknown: Int
) returns Int
  let excluded: Option<Bool> = if excludedTag < 0
    None
  else
    Some(excludedTag != 0)
  end
  let a = encodeOptBool(approvalHolds(allowed != 0, separate != 0, excluded))
  let q = encodeOptBool(quorumTally(holding as UInt64, needed as UInt64, unknown != 0))
  return (a + 2) * 10 + (q + 2)
end

function oracleCharge(budget: Int, charged: Int, cost: Int) returns Int
  let res = charge(budget as UInt64, charged as UInt64, cost as UInt64)
  return match res
    case None
      -1
    case Some(v)
      v as Int
  end
end

function benchAuthzHotLoop(iterations: Int) returns Int
  var acc: Int = 0
  var t = Tally(
    allow: Rights(builtin: 3, custom: 5),
    deny: Rights(builtin: 0, custom: 0),
    conflict: Rights(builtin: 0, custom: 0)
  )
  let policies = [Open, Sensitive, Open, Sensitive, Open, Open, Sensitive, Open]
  for i in 0..iterations
    let stepRights = Rights(builtin: (i & 7) as UInt16, custom: ((i * 3) & 255) as UInt64)
    let incoming = Tally(allow: stepRights, deny: emptyRights(), conflict: emptyRights())
    t = tallyUnion(t, incoming)
    let shared = branchRowShare(t)
    let policy = decodePolicy(i & 3, (i >> 2) & 7)
    let bits = fieldBits(policy, t.allow)
    let access = fieldAccess((i & 15) != 0, bits)
    let view = fieldView(access, policy, (i & 1) != 0)
    let fold = strictest(asSlice(policies))
    let q = quorumTally((i & 7) as UInt64, 4, (i & 8) != 0)
    acc = acc + encodeView(view) + encodeFold(fold) + encodeOptBool(q) + (if rightsNone(shared.allow)
      1
    else
      0
    end)
  end
  return acc
end
"#;
