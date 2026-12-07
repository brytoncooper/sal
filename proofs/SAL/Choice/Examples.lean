import SAL.Choice.MatchProgress
import SAL.Choice.PoolGuarantees

namespace SAL.Choice

private def flag : ChoiceDecl := ⟨[⟨"Number", .nat⟩, ⟨"Bit", .bool⟩]⟩
private def declarations : Decls := [("Flag", flag)]

private def flagArms : Arms :=
  .cons 0 "payload" (.slot "payload") (.cons 1 "payload" (.literal (.nat 0)) .nil)

example : flag.tagOf "Bit" = some 1 := rfl
example : exhaustive flag flagArms = true := rfl
example : exhaustive flag .nil = false := rfl

example : eval declarations [("payload", .nat 1)]
    (.matchChoice "Flag" (.literal (.tagged "Flag" 0 (.nat 42))) flagArms) = .ok (.nat 42) := rfl

example : eval declarations []
    (.matchChoice "Flag" (.literal (.tagged "Flag" 0 (.nat 42))) .nil) =
    .error .nonExhaustiveMatch := rfl

example : eval declarations []
    (.matchChoice "Flag" (.literal (.tagged "Flag" 2 .unit)) flagArms) =
    .error .badVariantTag := rfl

example : eval declarations []
    (.matchChoice "Flag" (.literal (.tagged "Flag" 0 (.bool true))) flagArms) =
    .error .payloadTypeMismatch := rfl

example : eval declarations [] (.slot "missing") = .error .unknownSlot := rfl

private def empty : Pool Nat := Pool.empty 1
private def live : Pool Nat := ⟨1, [⟨0, some 7⟩], rfl⟩
private def released : Pool Nat := ⟨1, [⟨1, none⟩], rfl⟩
private def reused : Pool Nat := ⟨1, [⟨1, some 19⟩], rfl⟩
private def originalId : Id Nat := ⟨0, 0⟩
private def newId : Id Nat := ⟨0, 1⟩

example : empty.alloc 7 = .ok (live, originalId) := rfl
example : live.alloc 9 = .error .outOfMemory := rfl
example : live.allocState 9 = (live, .error .outOfMemory) := rfl
example : (Pool.empty (α := Nat) 0).alloc 9 = .error .outOfMemory := rfl
example : live.get ⟨1, 0⟩ = .error .outOfBounds := rfl
example : live.free originalId = .ok released := rfl
example : released.free originalId = .error .staleHandle := rfl
example : released.alloc 19 = .ok (reused, newId) := rfl
example : reused.get newId = .ok 19 := rfl
example : reused.get originalId = .error .staleHandle := rfl
example : reused.set originalId 8 = .error .staleHandle := rfl
example : reused.free originalId = .error .staleHandle := rfl

private def twoLive : Pool Nat := ⟨2, [⟨0, some 7⟩, ⟨0, some 9⟩], rfl⟩

example : (do
    let updated ← twoLive.set originalId 42
    let written ← updated.get originalId
    let neighbor ← updated.get ⟨1, 0⟩
    pure (written, neighbor)) = .ok (42, 9) := rfl

end SAL.Choice
