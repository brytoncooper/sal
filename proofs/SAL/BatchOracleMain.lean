import SAL.Oracle.BatchPool
import SAL.Oracle.BatchCheckerProofs
import SAL.Oracle.BatchMustProofs
import SAL.Oracle.BatchPolicyProofs
import SAL.Oracle.BatchClosures
import SAL.Oracle.BatchSuspend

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

Static checkers (each answers `OK:1` or a fault; see the `SAL.Oracle.Batch*` modules):
* `mvs read|edit|take:<a.b.c> ...`: field-path aliasing; `take` moves a whole root variable.
  Faults `partialMove` (dotted `take`), `aliasConflict`.
* `must create|use|take|consume:<id> | drop_rval ...`: linear obligations, faults `unknownId`,
  `useAfterMove`, `doubleConsume`, `linearCopy`, `duplicateMust`, `unconsumedMust`.
* `secret 0|1 <sink>`: `Secret<T>` flow (sinks per `SAL.Effect.isSink`), fault `secretLeak`.
* `effect <caller_csv> <callee_csv>`: effect budget subset (`none` = empty), `effectViolation`.
* `policy strict|hybrid <kex> <sig>`: lone-offer `CryptoPolicy` check, `downgradeRejected`.
* `policy_list strict|hybrid <kex>:<sig> ...`: negotiation, `OK:<kex>:<sig>` or
  `downgradeRejected`.

Phase 1.1.3 closure and suspension models (`SAL.Oracle.BatchClosures`, `BatchLedger`,
`BatchSuspend`, bound to `SAL.Phase1.ClosuresModel` and `SAL.Phase1.SuspendPoly`):
* `capture <mode> <must> <mutable> <escapes> <aliasedEdit>`, `captures <mode>:<closure>:<loc> ...`:
  capture rules, faults `linearCapture`, `immutableEdit`, `aliasConflict`, `captureEscape`.
* `must_ledger <r> <action> ...`: `mustStep` replay, `OK:<holder code>` or `illegalTransfer`.
* `inst_sig <ho> <cb>`, `well_signed <caller> <ho> <cb>`: signature masks, faults
  `suspendViolation`, `effectViolation`.

Decimal values use mantissa,scale, comparisons use -1/0/1, and booleans use 0/1.
Each input line produces one OK:value or FAULT:kind line. Malformed lines yield invalidQuery.
-/

namespace SAL.Oracle.Batch

private def runLine (line : String) : String :=
  let tokens := (line.replace "\t" " ").trimAscii.toString.splitOn " " |>.filter (!·.isEmpty)
  let result := match tokens with
    | "pool" :: capacity :: actions => poolQuery capacity actions
    | "mvs" :: args => mvsQuery args
    | "must" :: ops => mustQuery ops
    | "secret" :: args => secretQuery args
    | "effect" :: args => effectQuery args
    | "policy" :: args => policyQuery args
    | "policy_list" :: args => policyListQuery args
    | "capture" :: args => captureQuery args
    | "captures" :: args => capturesQuery args
    | "must_ledger" :: args => mustLedgerQuery args
    | "inst_sig" :: args => instSigQuery args
    | "well_signed" :: args => wellSignedQuery args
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
