import SAL.Oracle.BatchPool

/-!
Line protocol (space-separated, decimal integer tokens):
* `add|sub|mul|div|rem|eq|ne|lt|le|gt|ge x y`, `neg x`: signed 64-bit operands.
* `cast source target x`: widths i8/i16/i32/i64/u8/u16/u32/u64.
* `if 0|1 yes no`: choose one of two i64 values.
* `dadd|dsub|dmul|dcmp mantissa scale mantissa scale`: exact decimal operations.
* `dscaled|dscale|dtrunc mantissa scale`: stored pair, scale, or truncation toward zero.
* `pool capacity action ...`: actions are alloc:value, read:handle, or free:handle.
  Handles are nonnegative integers with generation in the high 32 bits and index in the low 32.
  Each line starts an empty pool and reports the first fault or last action's result.

Decimal values use mantissa,scale, comparisons use -1/0/1, and booleans use 0/1.
Each input line produces one OK:value or FAULT:kind line. Malformed lines yield invalidQuery.
-/

namespace SAL.Oracle.Batch

private def runLine (line : String) : String :=
  let tokens := (line.replace "\t" " ").trimAscii.toString.splitOn " " |>.filter (!·.isEmpty)
  let result := match tokens with
    | "pool" :: capacity :: actions => poolQuery capacity actions
    | _ => numeric tokens
  match result with
  | .ok value => s!"OK:{value}"
  | .error fault => s!"FAULT:{fault}"

end SAL.Oracle.Batch

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    stdout.putStrLn (SAL.Oracle.Batch.runLine line)
  stdout.flush
