use sal_core::numeric::{
    ArithError, DEC_MAX_COEFF, DEC_MAX_DIGITS, DEC_MAX_SCALE, Decimal128, IntWidth,
};
use sal_core::{TypeExpr, check_module, parse_module, pretty_print_module};
use std::cmp::Ordering;

#[test]
fn decimal128_matches_lean_numeric_examples() {
    assert_eq!(DEC_MAX_DIGITS, 34);
    assert_eq!(DEC_MAX_SCALE, 28);
    assert_eq!(DEC_MAX_COEFF, 10_i128.pow(34) - 1);

    let d01 = Decimal128::parse_str("0.1").expect("0.1");
    let d02 = Decimal128::parse_str("0.2").expect("0.2");
    let d03 = Decimal128::parse_str("0.3").expect("0.3");
    assert_eq!(d01.checked_add(d02), Ok(d03));
    assert_eq!(d03.checked_sub(d01), Ok(d02));

    let d025 = Decimal128::from_scaled(25, 2).expect("0.25");
    assert_eq!(d01.checked_add(d025), Decimal128::from_scaled(35, 2));

    // Scale-invariant equality & ordering (1.0 == 1.00)
    let one_1 = Decimal128::from_scaled(10, 1).expect("1.0");
    let one_2 = Decimal128::from_scaled(100, 2).expect("1.00");
    let one_01 = Decimal128::from_scaled(101, 2).expect("1.01");
    assert!(one_1.eq_val(one_2));
    assert!(!one_1.eq_val(one_01));
    assert_eq!(one_1.cmp_val(one_2), Ordering::Equal);
    assert_eq!(
        Decimal128::from_scaled(-5, 1)
            .expect("-0.5")
            .cmp_val(Decimal128::from_scaled(1, 2).expect("0.01")),
        Ordering::Less
    );
    assert_eq!(
        Decimal128::parse_str("-19.99").expect("-19.99").neg(),
        Decimal128::from_scaled(1999, 2).expect("19.99")
    );

    // Financial calculation: $19.99 * 3 + $0.03 = $60.00 -> normalized (60, 0)
    let price = Decimal128::parse_str("19.99").expect("19.99");
    let qty = Decimal128::from_int(3);
    let tax = Decimal128::parse_str("0.03").expect("0.03");
    let total = price
        .checked_mul(qty)
        .expect("mul")
        .checked_add(tax)
        .expect("add");
    assert_eq!(total, Decimal128::from_int(60));
    assert!(total.eq_val(Decimal128::parse_str("60.00").expect("60.00")));
    assert_eq!(
        Decimal128::from_scaled(6000, 2).expect("60.00").normalize(),
        Decimal128::from_int(60)
    );
    assert_eq!(
        Decimal128::from_scaled(-6000, 2)
            .expect("-60.00")
            .normalize(),
        Decimal128::from_int(-60)
    );
    assert_eq!(
        Decimal128::from_scaled(0, 5).expect("0.00000").normalize(),
        Decimal128::from_int(0)
    );

    // Normalize-before-overflow prevents false overflow on max + 0.0 and 10^-28 * 1.0
    let max_d = Decimal128::from_scaled(DEC_MAX_COEFF, 0).expect("max");
    let neg_max = Decimal128::from_scaled(-DEC_MAX_COEFF, 0).expect("-max");
    let zero_1 = Decimal128::from_scaled(0, 1).expect("0.0");
    let tiny = Decimal128::from_scaled(1, 28).expect("1e-28");
    let zero_28 = Decimal128::from_scaled(0, 28).expect("0e-28");
    assert_eq!(max_d.checked_add(zero_1), Ok(max_d));
    assert_eq!(tiny.checked_mul(one_1), Ok(tiny));
    assert_eq!(max_d.checked_sub(max_d), Ok(Decimal128::from_int(0)));
    assert_eq!(zero_28.checked_mul(tiny), Ok(Decimal128::from_int(0)));

    // True overflow & scale overflow cleanly rejected
    assert_eq!(max_d.checked_add(Decimal128::from_int(1)), Err(ArithError::Overflow));
    assert_eq!(neg_max.checked_sub(Decimal128::from_int(1)), Err(ArithError::Overflow));
    assert_eq!(
        Decimal128::from_scaled(1, 15)
            .expect("1e-15")
            .checked_mul(Decimal128::from_scaled(1, 14).expect("1e-14")),
        Err(ArithError::ScaleOverflow)
    );
    assert_eq!(
        tiny.checked_mul(Decimal128::from_scaled(1, 1).expect("1e-1")),
        Err(ArithError::ScaleOverflow)
    );
}

#[test]
fn int_width_matches_lean_numeric_examples() {
    assert_eq!(IntWidth::from_type_name("Int"), Some(IntWidth::Int64));
    assert_eq!(IntWidth::from_type_name("Int8"), Some(IntWidth::Int8));
    assert_eq!(IntWidth::from_type_name("UInt8"), Some(IntWidth::UInt8));
    assert_eq!(IntWidth::from_type_name("UInt64"), Some(IntWidth::UInt64));
    assert_eq!(IntWidth::from_type_name("Float"), None);

    // Checked i8 / u8 / i64 / u64 arithmetic
    assert_eq!(IntWidth::Int8.checked_add(127, 1), Err(ArithError::Overflow));
    assert_eq!(IntWidth::UInt8.checked_sub(0, 1), Err(ArithError::Overflow));
    assert_eq!(IntWidth::Int8.checked_mul(127, -2), Err(ArithError::Overflow));
    assert_eq!(IntWidth::Int8.checked_div(-128, -1), Err(ArithError::Overflow));
    assert_eq!(IntWidth::Int8.checked_div(127, 0), Err(ArithError::DivByZero));
    assert_eq!(IntWidth::Int8.checked_rem(-128, -1), Err(ArithError::Overflow));
    assert_eq!(IntWidth::Int8.checked_rem(127, 0), Err(ArithError::DivByZero));

    assert_eq!(IntWidth::Int8.checked_div(7, -2), Ok(-3));
    assert_eq!(IntWidth::Int8.checked_rem(7, -2), Ok(1));
    assert_eq!(IntWidth::Int8.checked_add(10, 20), Ok(30));

    // Lossless widening and checked narrowing
    assert!(IntWidth::can_widen(IntWidth::UInt8, IntWidth::Int16));
    assert!(IntWidth::can_widen(IntWidth::UInt32, IntWidth::Int64));
    assert!(!IntWidth::can_widen(IntWidth::UInt8, IntWidth::Int8));
    assert!(!IntWidth::can_widen(IntWidth::UInt64, IntWidth::Int64));
    assert_eq!(IntWidth::UInt8.widen(IntWidth::Int16, 255), Ok(255));
    assert_eq!(IntWidth::UInt8.narrow(256), Err(ArithError::OutOfRange));
    assert_eq!(IntWidth::UInt8.narrow(255), Ok(255));

    // 64-bit hardware boundaries
    assert_eq!(
        IntWidth::Int64.checked_add(i128::from(i64::MAX), 1),
        Err(ArithError::Overflow)
    );
    assert_eq!(
        IntWidth::Int64.checked_div(i128::from(i64::MIN), -1),
        Err(ArithError::Overflow)
    );
    assert_eq!(
        IntWidth::UInt64.checked_add(i128::from(u64::MAX), 1),
        Err(ArithError::Overflow)
    );
}

#[test]
fn checker_validates_literal_ranges_widths_decimal_bytes_and_arrays() {
    let valid_src = r#"
record Packet
  header: Array<UInt8, 16>
  count: UInt16
end

function pureNumeric(buf: Array<UInt8, 16>, a: UInt16, b: UInt16, f: Float32) returns Bool
  effects none
do
  let lo: Int8 = -128
  let hi: UInt8 = 255
  let sum: UInt16 = a + b + 1
  let widened: Int = (hi as Int) + (lo as Int) + (sum as Int)
  let scaled: Float32 = f + 1.5
  let d: Decimal = 0.1 + 0.2
  let total: Decimal = 19.99 * 3 + 0.03
  let n: Int = arrayLength(buf)
  let first: UInt8 = arrayGet(buf, 0)
  let _ = scaled
  let _ = first
  return d == 0.3 and total == 60.00 and widened >= -128 and n == 16
end

function bytesOps() returns Int
  effects [alloc]
do
  let data: Bytes = bytesNew()
  let _ = bytesPush(data, 0xFF)
  let _ = bytesSet(data, 0, 42)
  let b: UInt8 = bytesGet(data, 0)
  return bytesLength(data) + (b as Int)
end
"#;
    let module = parse_module(valid_src).expect("parse valid numeric module");
    check_module(&module).expect("valid numeric module must check cleanly");

    // Verify fixed Array<UInt8, 16> AST representation and pretty-print roundtrip
    let printed = pretty_print_module(&module);
    assert!(printed.contains("Array<UInt8, 16>"), "printed:\n{printed}");
    let reparsed = parse_module(&printed).expect("reparse printed module");
    check_module(&reparsed).expect("reparsed module must check cleanly");
    if let sal_core::Item::Record(rec) = &module.items[0] {
        assert_eq!(
            rec.fields[0].ty,
            TypeExpr::Array {
                elem: Box::new(TypeExpr::named("UInt8")),
                size: 16,
            }
        );
    }
}

#[test]
fn checker_rejects_out_of_range_literals_width_mismatches_and_bad_arrays() {
    // Reject out-of-range literals
    for (label, snippet) in [
        ("u8_256", "function f() returns UInt8 do\n  let b: UInt8 = 256\n  return b\nend"),
        ("i8_128", "function f() returns Int8 do\n  let b: Int8 = 128\n  return b\nend"),
        ("i8_neg129", "function f() returns Int8 do\n  let b: Int8 = -129\n  return b\nend"),
        ("u8_neg1", "function f() returns UInt8 do\n  let b: UInt8 = -1\n  return b\nend"),
        ("cast_256_u8", "function f() returns UInt8 do\n  return 256 as UInt8\nend"),
    ] {
        let m = parse_module(snippet).expect(label);
        let err = check_module(&m).expect_err(label);
        assert!(
            err.diagnostics.iter().any(|d| d.message.contains("out of range")),
            "{label} diagnostics: {:?}",
            err.diagnostics
        );
    }

    // Reject mismatched widths without explicit conversion
    for (label, snippet) in [
        ("u8_plus_u16", "function f(a: UInt8, b: UInt16) returns UInt16 do\n  return a + b\nend"),
        ("i8_plus_int", "function f(a: Int8, b: Int) returns Int do\n  return a + b\nend"),
        ("dec_plus_float", "function f(a: Decimal, b: Float) returns Decimal do\n  return a + b\nend"),
    ] {
        let m = parse_module(snippet).expect(label);
        let err = check_module(&m).expect_err(label);
        assert!(
            err.diagnostics.iter().any(|d| d.message.contains("mismatched")),
            "{label} diagnostics: {:?}",
            err.diagnostics
        );
    }

    // Reject Bytes <-> String interchangeability
    let bad_bytes = parse_module(
        "function f(s: String) returns Int do\n  return bytesLength(s)\nend",
    )
    .expect("parse bytes/string mismatch");
    assert!(check_module(&bad_bytes).is_err(), "Bytes and String must not be interchangeable");

    // Reject zero-sized Array<UInt8, 0>
    assert!(
        parse_module("function f(a: Array<UInt8, 0>) returns Int do\n  return 0\nend").is_err(),
        "Array size 0 must be rejected"
    );

    // Reject mismatched Array sizes
    let bad_arr = parse_module(
        "function f(a: Array<UInt8, 16>) returns Array<UInt8, 8> do\n  return a\nend",
    )
    .expect("parse array mismatch");
    assert!(check_module(&bad_arr).is_err(), "Array<UInt8, 16> != Array<UInt8, 8>");

    // Reject division/remainder on exact Decimal and unary negation on unsigned widths
    for (label, snippet) in [
        ("dec_div", "function f(a: Decimal, b: Decimal) returns Decimal do\n  return a / b\nend"),
        ("dec_rem", "function f(a: Decimal, b: Decimal) returns Decimal do\n  return a % b\nend"),
        ("neg_u8", "function f(a: UInt8) returns UInt8 do\n  return -a\nend"),
    ] {
        let m = parse_module(snippet).expect(label);
        assert!(check_module(&m).is_err(), "{label} must be rejected");
    }

    // Negative Decimal literal accepted cleanly
    let neg_dec = parse_module("function f() returns Decimal do\n  let d: Decimal = -19.99\n  return d + 19.99\nend")
        .expect("parse negative decimal");
    check_module(&neg_dec).expect("negative decimal literal must type-check");
}
