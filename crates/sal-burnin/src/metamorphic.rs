//! Metamorphic execution checks for generated SAL programs.

use crate::gen_ast::{
    AstExpr, AstProgram, AstStmt, AstType, CmpOp, FnDef, IntOp, generate_ast_program,
    render_ast_program,
};
use crate::rng::Rng;
use crate::sal_interp::{EvalOutcome, EvalValue, eval_checked_module};
use sal_codegen::wasm::run_wasm_with_runtime;
use sal_codegen::{JitError, WasmError, compile_module_native, compile_module_wasm};
use sal_core::{Module, check_module, parse_module};

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum BackendOutcome {
    Value(i64),
    Trap(String),
}

pub(crate) fn checked(source: &str) -> Result<Module, String> {
    let module = parse_module(source).map_err(|error| error.to_string())?;
    check_module(&module).map_err(|error| format!("{:?}", error.diagnostics))?;
    Ok(module)
}

pub(crate) fn jit_outcome(result: Result<i64, JitError>) -> Result<BackendOutcome, String> {
    match result {
        Ok(value) => Ok(BackendOutcome::Value(value)),
        Err(JitError::RuntimeTrap { message, .. }) => Ok(BackendOutcome::Trap(message)),
        Err(error) => Err(error.to_string()),
    }
}

pub(crate) fn wasm_outcome(result: Result<i64, WasmError>) -> Result<BackendOutcome, String> {
    match result {
        Ok(value) => Ok(BackendOutcome::Value(value)),
        Err(WasmError::Trap { message, .. }) => Ok(BackendOutcome::Trap(message)),
        Err(error) => Err(error.to_string()),
    }
}

/// The compiled ABIs expose a generic arithmetic trap. Preserve its diagnostic
/// for comparisons within each backend and compare exact typed faults in the interpreter.
pub(crate) fn compare_int(expected: &EvalOutcome, actual: &BackendOutcome) -> Result<(), String> {
    use crate::sal_interp::SalFault;
    match (expected, actual) {
        (EvalOutcome::Value(EvalValue::Int(left)), BackendOutcome::Value(right))
            if left == right =>
        {
            Ok(())
        }
        (
            EvalOutcome::Fault(SalFault::Overflow | SalFault::DivByZero | SalFault::CastOverflow),
            BackendOutcome::Trap(_),
        ) => Ok(()),
        _ => Err(format!("interpreter {expected:?}, backend {actual:?}")),
    }
}

#[derive(Debug, PartialEq)]
struct Execution {
    interpreter: EvalOutcome,
    jit: BackendOutcome,
    wasm: BackendOutcome,
}

fn execute(program: &AstProgram) -> Result<Execution, String> {
    let source = render_ast_program(program);
    let result = (|| {
        let module = checked(&source)?;
        let interpreter = eval_checked_module(&module, "entry", 100_000)?;
        let native =
            compile_module_native(&module).map_err(|error| format!("JIT compile: {error}"))?;
        let binary =
            compile_module_wasm(&module).map_err(|error| format!("WASM compile: {error}"))?;
        let jit = jit_outcome(native.call_i64("entry", &[]))?;
        let wasm = wasm_outcome(run_wasm_with_runtime(&binary.bytes, "entry", &[]))?;
        compare_int(&interpreter, &jit).map_err(|error| format!("JIT: {error}"))?;
        compare_int(&interpreter, &wasm).map_err(|error| format!("WASM: {error}"))?;
        Ok(Execution {
            interpreter,
            jit,
            wasm,
        })
    })();
    result.map_err(|error: String| format!("{error}\n{source}"))
}

fn seed_binding(program: &mut AstProgram) -> Result<&mut AstExpr, String> {
    match program.entry.body.first_mut() {
        Some(AstStmt::Let {
            rhs,
            ty: AstType::Int,
            ..
        }) => Ok(rhs),
        _ => Err("generator entry lacks its initial Int binding".into()),
    }
}

fn int_bin(op: IntOp, left: AstExpr, right: AstExpr) -> AstExpr {
    AstExpr::IntBin(op, Box::new(left), Box::new(right))
}

fn inject_unreachable(program: &mut AstProgram) -> Result<(), String> {
    let numerator = seed_binding(program)?.clone();
    let denominator = "metamorphicDenominator".to_string();
    program.entry.body.insert(
        0,
        AstStmt::If {
            cond: AstExpr::BoolLit(false),
            then_body: vec![
                AstStmt::Let {
                    name: denominator.clone(),
                    mutable: false,
                    ty: AstType::Int,
                    rhs: AstExpr::IntLit(0),
                },
                AstStmt::Return(Some(int_bin(
                    IntOp::Div,
                    numerator,
                    AstExpr::Var(denominator),
                ))),
            ],
            else_body: Vec::new(),
        },
    );
    Ok(())
}

fn outline(program: &mut AstProgram) -> Result<(), String> {
    let fn_idx = program.helpers.len();
    let call = AstExpr::Call {
        fn_idx,
        args: Vec::new(),
    };
    let body = if program.entry.alloc_effect {
        // An effect-free initializer can be outlined even if entry has effects.
        let expression = std::mem::replace(seed_binding(program)?, call);
        vec![AstStmt::Return(Some(expression))]
    } else {
        std::mem::replace(&mut program.entry.body, vec![AstStmt::Return(Some(call))])
    };
    program.helpers.push(FnDef {
        name: "metamorphicOutlined".into(),
        params: Vec::new(),
        ret: Some(AstType::Int),
        alloc_effect: false,
        body,
    });
    Ok(())
}

fn add_branch(program: &mut AstProgram) -> Result<(), String> {
    let Some(AstStmt::Let {
        name,
        mutable: true,
        ty: AstType::Int,
        ..
    }) = program.entry.body.first()
    else {
        return Err("generator entry lacks its mutable accumulator".into());
    };
    let name = name.clone();
    let initial = AstExpr::Var(name.clone());
    let assign = |value| AstStmt::Assign {
        place: crate::gen_ast::Place {
            root: name.clone(),
            fields: Vec::new(),
        },
        rhs: value,
    };
    program.entry.body.insert(
        1,
        AstStmt::If {
            cond: AstExpr::IntCmp(
                CmpOp::Le,
                Box::new(initial.clone()),
                Box::new(AstExpr::IntLit(5)),
            ),
            then_body: vec![assign(int_bin(
                IntOp::Add,
                initial.clone(),
                AstExpr::IntLit(1),
            ))],
            else_body: vec![assign(int_bin(IntOp::Sub, initial, AstExpr::IntLit(1)))],
        },
    );
    Ok(())
}

fn invert_branches(body: &mut [AstStmt]) {
    for statement in body {
        match statement {
            AstStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                *cond = AstExpr::BoolNot(Box::new(cond.clone()));
                std::mem::swap(then_body, else_body);
                invert_branches(then_body);
                invert_branches(else_body);
            }
            AstStmt::While { body, .. } => invert_branches(body),
            AstStmt::MatchChoice { arms, .. } => {
                for arm in arms {
                    invert_branches(&mut arm.body);
                }
            }
            AstStmt::MatchInt {
                arms, else_body, ..
            } => {
                for (_, body) in arms {
                    invert_branches(body);
                }
                invert_branches(else_body);
            }
            _ => {}
        }
    }
}

fn wrap_returns(body: &mut Vec<AstStmt>) {
    let mut statements = Vec::with_capacity(body.len());
    for mut statement in std::mem::take(body) {
        match &mut statement {
            AstStmt::Return(Some(value)) => {
                let name = "metamorphicResult".to_string();
                let original = std::mem::replace(value, AstExpr::Var(name.clone()));
                statements.push(AstStmt::Let {
                    name,
                    mutable: false,
                    ty: AstType::Int,
                    rhs: int_bin(
                        IntOp::Mul,
                        int_bin(IntOp::Add, original, AstExpr::IntLit(0)),
                        AstExpr::IntLit(1),
                    ),
                });
            }
            AstStmt::If {
                then_body,
                else_body,
                ..
            } => {
                wrap_returns(then_body);
                wrap_returns(else_body);
            }
            AstStmt::While { body, .. } => wrap_returns(body),
            AstStmt::MatchChoice { arms, .. } => {
                for arm in arms {
                    wrap_returns(&mut arm.body);
                }
            }
            AstStmt::MatchInt {
                arms, else_body, ..
            } => {
                for (_, body) in arms {
                    wrap_returns(body);
                }
                wrap_returns(else_body);
            }
            _ => {}
        }
        statements.push(statement);
    }
    *body = statements;
}

fn verify_variants(original: &AstProgram) -> Result<(), String> {
    type Transformation = fn(&mut AstProgram) -> Result<(), String>;
    let baseline = execute(original).map_err(|error| format!("original: {error}"))?;
    let invert = |program: &mut AstProgram| {
        invert_branches(&mut program.entry.body);
        Ok(())
    };
    let wrap = |program: &mut AstProgram| {
        wrap_returns(&mut program.entry.body);
        Ok(())
    };

    let variants: [(&str, Transformation); 4] = [
        ("dead code", inject_unreachable),
        ("outline", outline),
        ("branch inversion", invert),
        ("identity", wrap),
    ];
    for (variant, transform) in variants {
        let mut mutated = original.clone();
        transform(&mut mutated)?;
        let observed = execute(&mutated).map_err(|error| format!("{variant}: {error}"))?;
        if observed != baseline {
            return Err(format!(
                "{variant}: original {baseline:?}, mutated {observed:?}\n{}",
                render_ast_program(&mutated)
            ));
        }
    }
    Ok(())
}

/// Check all four transformations for each seeded generated program.
///
/// # Errors
/// Returns a reproducible seed, stage, and source on invalid generation,
/// compilation failure, or an outcome mismatch.
pub fn run_metamorphic_batch(seed: u64, count: usize) -> Result<usize, String> {
    let mut seeds = Rng::new(seed);
    for index in 0..count {
        let case_seed = seeds.next_u64();
        let mut program = generate_ast_program(&mut Rng::new(case_seed), case_seed, index % 2 == 1);
        add_branch(&mut program)?;
        verify_variants(&program).map_err(|error| {
            format!("metamorphic case {index}, seed {case_seed:#018x}: {error}")
        })?;
    }
    Ok(count)
}
