import SAL.CodegenRefinement

namespace SAL.Oracle

inductive ExpectedOutcome where
  | valid (ty : Ty) (value : MachineValue) (trace : List Event)
  | invalid (err : CheckError)
  deriving Repr

structure OracleCase where
  name : String
  budget : Budget
  input : Context := []
  expr : Expr
  expected : ExpectedOutcome

private def cents : NumberKind := .nominal "Cents"
private def millis : NumberKind := .nominal "Millis"
private def takeFinish : Expr := .consume (.take 0)
private def secret42 : Expr := .secret (.number .plain 42)
private def i64Max : Int64 := 9223372036854775807
private def i64Min : Int64 := -9223372036854775808

private def okCase (name : String) (budget : Budget) (expr : Expr)
    (ty : Ty) (val : MachineValue) (trace : List Event := []) : OracleCase :=
  { name, budget, expr, expected := .valid ty val trace }

private def errCase (name : String) (budget : Budget) (expr : Expr)
    (err : CheckError) (input : Context := []) : OracleCase :=
  { name, budget, input, expr, expected := .invalid err }

def cases : List OracleCase := [
  okCase "nominal_cents_add" []
    (.add cents (.number cents 10) (.number cents 32))
    (.unitTy "Cents" .i64) (.number 42),
  okCase "pure_arith" []
    (.add .plain (.number .plain 17) (.number .plain 25))
    .i64 (.number 42),
  okCase "pure_arith_wrap" []
    (.add .plain (.number .plain i64Max) (.number .plain 1))
    .i64 (.number i64Min),
  okCase "nested_let_ite" []
    (.letIn (.number .plain 10)
      (.letIn (.number .plain 32)
        (.ite (.bool true) (.add .plain (.read 1) (.read 0)) (.number .plain 0))))
    .i64 (.number 42),
  okCase "must_take_consume" []
    (.letIn (.newMust "Ticket") takeFinish)
    .unit .unit,
  okCase "must_ite_both_consume" []
    (.letIn (.newMust "Ticket") (.ite (.bool false) takeFinish takeFinish))
    .unit .unit,
  okCase "secret_no_sink" []
    (.letIn secret42 (.read 0))
    (.secretTy .i64) (.number 42),
  okCase "budget_narrow_emit" [.log, .io]
    (.budget [.io] (.emit .io (.number .plain 7)))
    .unit .unit [⟨.io, .number 7⟩],
  okCase "ordered_multi_event" [.io, .log]
    (.letIn (.emit .io (.number .plain 1))
      (.add .plain
        (.letIn (.emit .log (.number .plain 2)) (.number .plain 10))
        (.number .plain 32)))
    .i64 (.number 42) [⟨.io, .number 1⟩, ⟨.log, .number 2⟩],
  okCase "effectful_consume_discard" [.io]
    (.consume (.letIn (.emit .io (.number .plain 9)) (.newMust "Ticket")))
    .unit .unit [⟨.io, .number 9⟩],
  errCase "err_unit_mismatch" []
    (.add cents (.number cents 10) (.number millis 5))
    (.unitMismatch (.unitTy "Cents" .i64) (.unitTy "Millis" .i64)),
  errCase "err_secret_log" [.log] (.emit .log secret42) (.secretAtSink .log),
  errCase "err_secret_net" [.net] (.emit .net secret42) (.secretAtSink .net),
  errCase "err_secret_io" [.io] (.emit .io secret42) (.secretAtSink .io),
  errCase "err_secret_ffi" [.ffi]
    (.emit .ffi (.secret (.number .plain 7))) (.secretAtSink .ffi),
  errCase "err_unit_secret_log" [.log]
    (.emit .log (.read 0)) (.secretAtSink .log)
    [some (.unitTy "Usd" (.secretTy .i64))],
  errCase "err_pure_emit_io" []
    (.emit .io (.number .plain 1)) (.effectDenied .io),
  errCase "err_use_after_move" []
    (.letIn (.newMust "Ticket") (.letIn takeFinish (.take 1))) (.movedSlot 1),
  errCase "err_read_must" []
    (.letIn (.newMust "Ticket") (.read 0)) (.notCopyable (.mustTy "Ticket")),
  errCase "err_leaked_must" []
    (.letIn (.newMust "Ticket") .unit) .unconsumedMust,
  errCase "err_asym_ite_must" []
    (.letIn (.newMust "Ticket") (.ite (.bool true) takeFinish .unit))
    (.branchContextMismatch [none] [some (.mustTy "Ticket")])
]

end SAL.Oracle
