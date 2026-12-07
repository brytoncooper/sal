//! Seeded exact `Decimal128` programs with an independently computed expectation.

use super::{HeapAstCase, HeapAstFamily};
use crate::rng::Rng;

/// `a * 10^-2 (+|-|*) b * 10^-3`, returned as `mantissa * 100 + scale` after
/// trailing-zero normalization.
pub(super) fn gen_decimal_case(rng: &mut Rng, seed: u64) -> HeapAstCase {
    let first = rng.range_i64(-1_000, 1_001);
    let second = rng.range_i64(-1_000, 1_001);
    let (symbol, mut mantissa, mut scale) = match rng.range(3) {
        0 => ("+", first * 10 + second, 3),
        1 => ("-", first * 10 - second, 3),
        _ => ("*", first * second, 5),
    };
    while scale > 0 && mantissa % 10 == 0 {
        mantissa /= 10;
        scale -= 1;
    }
    let source = format!("function entry() returns Int do\n  let result: Decimal = decimalFromScaled({first}, 2) {symbol} decimalFromScaled({second}, 3)\n  return decimalMantissa(result) * 100 + decimalScale(result)\nend\n");
    HeapAstCase {
        seed, family: HeapAstFamily::Decimal, source, entry_args: Vec::new(), expected: mantissa * 100 + scale,
        expected_stale: false, wasm_supported: true,
    }
}
