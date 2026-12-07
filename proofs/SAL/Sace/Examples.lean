import SAL.Sace.Locality
import SAL.Sace.Order
import SAL.Sace.Artifacts

namespace SAL.Sace

private def callee (result payload : Nat) : Symbol :=
  ⟨0, ⟨[], result, []⟩, ⟨result, [], [], [payload]⟩, []⟩

private def calling (id target : SymId) : Symbol :=
  ⟨id, ⟨[], 0, []⟩, ⟨0, [], [⟨target, [], 0⟩], []⟩, [target]⟩

private def fixture (result payload : Nat) : Repo :=
  Repo.fromSymbols [callee result payload, calling 1 0, calling 2 1]

example : (fixture 0 0).callers 0 = [1] := rfl
example : (fixture 0 0).callers 1 = [2] := rfl
example : (workSet (fixture 0 0) (fixture 0 7) [0]).toList = [0] := rfl
example : checkWorkSet (fixture 0 0) (fixture 0 7) [0] = true := rfl

-- The direct caller rejects the new return type. Its own caller stays outside the plan.
example : (workSet (fixture 0 0) (fixture 1 0) [0]).toList = [0, 1] := rfl
example : (fixture 1 0).checkAt 0 = true := rfl
example : (fixture 1 0).checkAt 1 = false := rfl
example : (fixture 1 0).checkAt 2 = true := rfl
example : checkWorkSet (fixture 0 0) (fixture 1 0) [0] = false := rfl

private def reordered : Repo :=
  Repo.fromSymbols [calling 2 1, callee 0 0, calling 1 0]

example : [0, 1, 2].map (fixture 0 0).checkAt = [0, 1, 2].map reordered.checkAt := rfl
example : [0, 1, 2].map reordered.checkAt = [true, true, true] := rfl
example : [0, 1, 2].map (fixture 0 0).callers = [0, 1, 2].map reordered.callers := rfl

-- Multi-step `Repo.applyEdit`: body edit preserves O(1) locality and updates `reverseIndex`
-- so a subsequent contract edit computes the exact impact set.
private def afterBodyEdit : Repo :=
  (fixture 0 0).applyEdit 0 (some (callee 0 7))

private def afterRetarget : Repo :=
  afterBodyEdit.applyEdit 2 (some (calling 2 0))

private def afterContractEdit : Repo :=
  afterRetarget.applyEdit 0 (some (callee 1 7))

example : (workSet (fixture 0 0) afterBodyEdit [0]).toList = [0] := rfl
example : checkWorkSet (fixture 0 0) afterBodyEdit [0] = true := rfl
example : afterRetarget.callers 0 = [1, 2] := rfl
example : afterRetarget.callers 1 = [] := rfl
example : (workSet afterRetarget afterContractEdit [0]).toList = [0, 1, 2] := rfl
example : checkWorkSet afterRetarget afterContractEdit [0] = false := rfl

-- Mis-keyed symbols do not expose contracts and fail `checkAt`.
private def miskeyedRepo : Repo :=
  (fixture 0 0).applyEdit 5 (some (callee 0 0))

example : miskeyedRepo.contracts 5 = none := rfl
example : miskeyedRepo.checkAt 5 = false := rfl

private def emitCode (key : ContentKey) : List Nat := key.body.code

example : compileCached emitCode (fun _ => none) (fixture 0 0) (callee 0 0) =
    (some [0], 1) := rfl

private def cachedCallee : Cache (List Nat) :=
  Cache.insert (fun _ => none) (contentKey (fixture 0 0).contracts (callee 0 0)) (some [0])

example : compileCached emitCode cachedCallee (fixture 0 0) (callee 0 0) =
    (some [0], 0) := rfl

example : compileCached emitCode cachedCallee (fixture 0 7) (callee 0 7) =
    (some [7], 1) := rfl

example : incrementalArtifacts emitCode cachedCallee (fullArtifacts emitCode (fixture 0 0))
    (fixture 0 0) (fixture 1 0) [0] 1 = none := rfl

end SAL.Sace
