//! Seeded numeric samples compared against the executable Lean specification.

use crate::lean_oracle::{LeanBatchOracle, LeanOracleResult};
use crate::rng::Rng;
use crate::sal_interp::{EvalOutcome, EvalValue, SalFault, eval_sal_int_entry};

// @sace-calls integer_sample
// @sace-calls decimal_sample
// @sace-calls interpreter_verdict
/// Compare generated integer and exact Decimal128 expressions with the Lean batch oracle.
/// Returns the number of checked samples, or zero when no default oracle binary is installed.
///
/// # Errors
/// Returns a setup, execution, or parity failure with the relevant query and seed.
pub fn run_lean_numeric_parity_sample(seed: u64, count: usize) -> Result<usize, String> {
    let oracle = match LeanBatchOracle::discover() {
        Ok(oracle) => oracle,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound
            && std::env::var_os("SAL_LEAN_ORACLE_BIN").is_none() => return Ok(0),
        Err(error) => return Err(error.to_string()),
    };
    let mut rng = Rng::new(seed);
    for start in (0..count).step_by(256) {
        let batch = (start..count.min(start.saturating_add(256))).map(|index| {
            if index.is_multiple_of(2) {
                integer_sample(&mut rng, index / 2)
            } else {
                decimal_sample(&mut rng, index / 2)
            }
        }).collect::<Vec<_>>();
        let queries = batch.iter().map(|(query, _)| query).collect::<Vec<_>>();
        let verdicts = oracle.run_batch(&queries).map_err(|error| error.to_string())?;
        for ((query, source), lean) in batch.iter().zip(verdicts) {
            let context = || format!("seed {seed:#x}, Lean query `{query}`");
            let actual = interpreter_verdict(source).map_err(|error| format!("{}: {error}", context()))?;
            if actual != lean {
                return Err(format!("{}: expected {lean:?}, interpreter gave {actual:?}", context()));
            }
        }
    }
    Ok(count)
}

fn integer_sample(rng: &mut Rng, index: usize) -> (String, String) {
    let (op, symbol) = [("add", "+"), ("sub", "-"), ("mul", "*"), ("div", "/")][index % 4];
    let x = rng.next_u64().cast_signed();
    let y = match index % 7 {
        0 => 0,
        1 => i64::MAX,
        _ => rng.range_i64(-100, 101),
    };
    let source = format!("function entry() returns Int do let left: Int = {x}\n let right: Int = {y}\n return left {symbol} right end");
    (format!("{op} {x} {y}"), source)
}

fn decimal_sample(rng: &mut Rng, index: usize) -> (String, String) {
    let (op, symbol) = [("dadd", "+"), ("dsub", "-"), ("dmul", "*")][index % 3];
    let x = rng.range_i64(-1_000_000, 1_000_001);
    let y = rng.range_i64(-1_000_000, 1_000_001);
    let s = rng.range(8);
    let t = rng.range(8);
    let source = format!("function entry() returns Decimal do return decimalFromScaled({x}, {s}) {symbol} decimalFromScaled({y}, {t}) end");
    (format!("{op} {x} {s} {y} {t}"), source)
}

fn interpreter_verdict(source: &str) -> Result<LeanOracleResult, String> {
    Ok(match eval_sal_int_entry(source)? {
        EvalOutcome::Value(EvalValue::Int(value)) => LeanOracleResult::Value(value.to_string()),
        EvalOutcome::Value(EvalValue::Decimal(mantissa, scale)) => LeanOracleResult::Value(format!("{mantissa},{scale}")),
        EvalOutcome::Fault(SalFault::Overflow) => LeanOracleResult::Fault("overflow".to_string()),
        EvalOutcome::Fault(SalFault::DivByZero) => LeanOracleResult::Fault("divByZero".to_string()),
        other => return Err(format!("unexpected interpreter outcome {other:?}")),
    })
}
