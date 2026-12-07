import SAL.Check.Algorithm

namespace SAL

private def psi : NumberKind := .nominal "Psi"
private def bar : NumberKind := .nominal "Bar"
private def finishTicket : Expr := .consume (.take 0)
private def secretValue : Expr := .secret (.bool true)

-- Pure nominal arithmetic preserves the source unit and erases its tag.
example : check [] [] (.budget [] (.add psi (.number psi 1) (.number psi 2))) =
    .ok (.unitTy "Psi" .i64, []) := rfl

example : compileChecked [] [] (.add psi (.number psi 1) (.number psi 2)) =
    .ok (.unitTy "Psi" .i64, [], .add (.number 1) (.number 2)) := rfl

example : check [] [] (.letIn (.newMust "Ticket") finishTicket) = .ok (.unit, []) := rfl

example : check [] [] (.letIn (.newMust "Ticket") (.ite (.bool false) finishTicket finishTicket)) =
    .ok (.unit, []) := rfl

example : check [] [] (.letIn secretValue (.read 0)) = .ok (.secretTy .bool, []) := rfl

example : check [.log, .io] [] (.budget [.io] (.budget [] (.bool true))) = .ok (.bool, []) := rfl

example : check [.log, .io] [] (.budget [.io] (.emit .io .unit)) = .ok (.unit, []) := rfl

example : check [] [] (.read 0) = .error (.unknownSlot 0) := rfl

example : check [] [] (.letIn (.newMust "Ticket") (.letIn finishTicket (.take 1))) =
    .error (.movedSlot 1) := rfl

example : check [] [] (.letIn (.newMust "Ticket") (.read 0)) =
    .error (.notCopyable (.mustTy "Ticket")) := rfl

example : check [] [] (.consume (.bool true)) = .error (.notMust .bool) := rfl

example : check [] [some .unit] (.take 0) = .error (.notMust .unit) := rfl

example : check [] [] (.ite (.bool true) .unit (.bool false)) =
    .error (.branchTypeMismatch .unit .bool) := rfl

example : check [] [] (.letIn (.newMust "Ticket") (.ite (.bool true) finishTicket .unit)) =
    .error (.branchContextMismatch [none] [some (.mustTy "Ticket")]) := rfl

example : check [] [] (.letIn (.newMust "Ticket") .unit) = .error .unconsumedMust := rfl

example : check [] [] (.ite .unit .unit .unit) = .error (.typeMismatch .bool .unit) := rfl

example : check [] [] (.add psi (.number psi 1) (.number bar 2)) =
    .error (.unitMismatch (.unitTy "Psi" .i64) (.unitTy "Bar" .i64)) := rfl

example : check [] [] (.emit .log .unit) = .error (.effectDenied .log) := rfl

example : check [.log] [] (.emit .log secretValue) = .error (.secretAtSink .log) := rfl

example : check [.net] [] (.emit .net secretValue) = .error (.secretAtSink .net) := rfl

example : check [.io] [] (.emit .io secretValue) = .error (.secretAtSink .io) := rfl

example : check [.ffi] [] (.emit .ffi secretValue) = .error (.secretAtSink .ffi) := rfl

example : check [.hw] [] (.emit .hw secretValue) = .error (.secretAtSink .hw) := rfl

example : check [.alloc] [] (.emit .alloc secretValue) = .ok (.unit, []) := rfl

example : check [.log] [some (.unitTy "Usd" (.secretTy .i64))] (.emit .log (.read 0)) =
    .error (.secretAtSink .log) := rfl

example : check [.log] [] (.budget [.io] .unit) = .error (.budgetExceedsCaller [.io] [.log]) := rfl

example : compileChecked [] [] (.emit .log .unit) = .error (.effectDenied .log) := rfl

example : compileClosed [] (.letIn (.newMust "Ticket") finishTicket) =
    .ok (.unit, .letIn .unit (.discard .unit)) := rfl

example : compileClosed [] (.newMust "Ticket") = .error .unconsumedMust := rfl

end SAL
