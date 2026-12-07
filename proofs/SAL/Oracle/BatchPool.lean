import SAL.Choice.PoolSteps
import SAL.Oracle.BatchNumeric

namespace SAL.Oracle.Batch

open SAL.Choice

private def poolFault : PoolFault → String
  | .outOfMemory => "outOfMemory"
  | .outOfBounds => "outOfBounds"
  | .staleHandle => "staleHandle"

private def handleBase : Nat := 4294967296

private def parseHandle (token : String) : Except String (Choice.Id Int) := do
  let packed ← natToken token
  if packed > 9223372036854775807 then throw "invalidQuery"
  pure ⟨packed % handleBase, packed / handleBase⟩

private def poolAction (pool : Pool Int) (token : String) :
    Except String (Pool Int × String) := do
  match token.splitOn ":" with
  | ["alloc", value] =>
      let number ← intToken value
      if !Numeric.inRangeBool .i64 number then throw "outOfRange"
      let (next, id) ← (pool.alloc number).mapError poolFault
      pure (next, toString (id.generation * handleBase + id.index))
  | ["read", handle] =>
      let value ← (pool.get (← parseHandle handle)).mapError poolFault
      pure (pool, toString value)
  | ["free", handle] =>
      let next ← (pool.free (← parseHandle handle)).mapError poolFault
      pure (next, "1")
  | _ => throw "invalidQuery"

/-- Each line starts a fresh pool. Return the last action's result, or the first fault. -/
def poolQuery (capacity : String) (actions : List String) : Except String String := do
  let cap ← natToken capacity
  if cap > 65536 || actions.isEmpty then throw "invalidQuery"
  let (_, value) ← actions.foldlM (fun (pool, _) action => poolAction pool action)
    (Pool.empty cap, "")
  pure value

end SAL.Oracle.Batch
