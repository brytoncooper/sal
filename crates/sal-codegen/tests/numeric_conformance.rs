#[path = "diff_gen/numeric.rs"]
mod numeric_gen;

use numeric_gen::{generate_decimal_program, generate_width_program};
use sal_codegen::runtime::reset_runtime_state;
use sal_codegen::{EmitTarget, compile_module_native, compile_module_wasm, emit_module};
use sal_core::numeric::IntWidth;
use sal_core::{check_module, parse_module};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};
use std::sync::{Mutex, PoisonError};

static RT_LOCK: Mutex<()> = Mutex::new(());

fn exec_wasm_i64_batch(entries: &[(&str, &[u8])]) -> BTreeMap<String, i64> {
    let mut payload = String::new();
    for (name, wasm_bytes) in entries {
        assert!(wasm_bytes.starts_with(b"\0asm\x01\0\0\0"), "{name}: bad WASM header");
        let _ = write!(payload, "{name}\t");
        for byte in *wasm_bytes {
            let _ = write!(payload, "{byte:02x}");
        }
        payload.push('\n');
    }
    let script = "\
const fs = require('fs');\n\
const rows = fs.readFileSync(0, 'utf8').trim().split('\\n').filter(Boolean);\n\
(async () => {\n\
  for (const row of rows) {\n\
    const [name, hex] = row.split('\\t');\n\
    const bin = Uint8Array.from(Buffer.from(hex, 'hex'));\n\
    const { instance } = await WebAssembly.instantiate(bin, {});\n\
    process.stdout.write(name + '\\t' + instance.exports.entry().toString() + '\\n');\n\
  }\n\
})().catch((e) => { console.error(e); process.exit(1); });\n";

    let mut child = Command::new("node")
        .args(["-e", script])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn node for WASM numeric conformance batch");
    if let Some(mut stdin) = child.stdin.take() {
        stdin.write_all(payload.as_bytes()).expect("write WASM numeric batch");
    }
    let out = child.wait_with_output().expect("wait node numeric batch");
    assert!(
        out.status.success(),
        "node WASM numeric batch failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let mut map = BTreeMap::new();
    for line in String::from_utf8_lossy(&out.stdout).lines() {
        if let Some((name, val)) = line.split_once('\t') {
            let parsed = val.parse::<i64>().unwrap_or_else(|e| panic!("{name}: parse `{val}`: {e}"));
            map.insert(name.to_string(), parsed);
        }
    }
    map
}

fn assert_numeric_rejected(label: &str, src: &str, expected_substr: &str) {
    match parse_module(src) {
        Err(parse_err) => {
            let msg = parse_err.to_string();
            assert!(
                msg.contains(expected_substr),
                "{label}: parse error `{msg}` did not contain `{expected_substr}`"
            );
        }
        Ok(module) => {
            let err = check_module(&module)
                .expect_err(&format!("{label}: expected compile-time rejection"));
            assert!(
                err.diagnostics.iter().any(|d| d.message.contains(expected_substr)),
                "{label}: expected diagnostic containing `{expected_substr}`, got {:?}",
                err.diagnostics
            );
        }
    }
}

#[test]
fn seeded_exact_width_differential_60_programs_jit_eq_wasm_eq_ref() {
    let programs: Vec<_> = (0..60).map(generate_width_program).collect();
    let widths_seen: BTreeSet<IntWidth> = programs.iter().map(|p| p.width).collect();
    assert_eq!(widths_seen.len(), 8, "all 8 integer widths (Int8..UInt64, Int) must be covered");

    let mut wasm_blobs: Vec<(String, Vec<u8>)> = Vec::with_capacity(programs.len() + 1);
    for prog in &programs {
        let module = parse_module(&prog.source)
            .unwrap_or_else(|e| panic!("{}: parse: {e}\n{}", prog.name, prog.source));
        check_module(&module)
            .unwrap_or_else(|e| panic!("{}: check: {e}\n{}", prog.name, prog.source));

        let jit = compile_module_native(&module)
            .unwrap_or_else(|e| panic!("{}: jit compile: {e}", prog.name));
        let jit_val = jit.call_i64("entry", &[])
            .unwrap_or_else(|e| panic!("{}: jit call: {e}", prog.name));
        assert_eq!(
            jit_val, prog.expected,
            "{}: Cranelift JIT ({jit_val}) != Reference ({})\n{}",
            prog.name, prog.expected, prog.source
        );

        let wasm = compile_module_wasm(&module)
            .unwrap_or_else(|e| panic!("{}: wasm compile: {e}", prog.name));
        wasm_blobs.push((prog.name.clone(), wasm.bytes));
    }

    // Exact dyadic IEEE-754 Float32 / Float64 differential check (zero rounding ambiguity)
    let float_src = r#"
function entry() returns Int
  effects none
do
  let a: Float32 = 1.5
  let b: Float32 = 2.25
  let prod32: Float32 = (a + b) * 4.0
  let wide64: Float64 = (prod32 as Float64) + 0.5
  let scaled: Float64 = wide64 * 2.0
  return scaled as Int
end
"#;
    let float_mod = parse_module(float_src).expect("parse float module");
    check_module(&float_mod).expect("check float module");
    let float_ref: i64 = 31;
    let float_jit = compile_module_native(&float_mod).expect("jit float module");
    assert_eq!(float_jit.call_i64("entry", &[]).expect("float jit"), float_ref);
    wasm_blobs.push((
        "float32_float64_dyadic".to_string(),
        compile_module_wasm(&float_mod).expect("wasm float module").bytes,
    ));

    let batch_refs: Vec<(&str, &[u8])> =
        wasm_blobs.iter().map(|(n, b)| (n.as_str(), b.as_slice())).collect();
    let wasm_results = exec_wasm_i64_batch(&batch_refs);
    for prog in &programs {
        let wasm_val = wasm_results.get(&prog.name).copied();
        assert_eq!(
            wasm_val,
            Some(prog.expected),
            "{}: WASM ({wasm_val:?}) != Reference ({})",
            prog.name,
            prog.expected
        );
    }
    assert_eq!(wasm_results.get("float32_float64_dyadic").copied(), Some(float_ref));
}

#[test]
fn seeded_decimal128_differential_60_programs_jit_eq_ref() {
    let _guard = RT_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    let programs: Vec<_> = (0..60).map(generate_decimal_program).collect();

    for prog in &programs {
        reset_runtime_state();
        let module = parse_module(&prog.source)
            .unwrap_or_else(|e| panic!("{}: parse: {e}\n{}", prog.name, prog.source));
        check_module(&module)
            .unwrap_or_else(|e| panic!("{}: check: {e}\n{}", prog.name, prog.source));
        let jit = compile_module_native(&module)
            .unwrap_or_else(|e| panic!("{}: jit compile: {e}", prog.name));

        let got_m = jit.call_i64("evalMantissa", &[])
            .unwrap_or_else(|e| panic!("{}: evalMantissa: {e}", prog.name));
        let got_s = jit.call_i64("evalScale", &[])
            .unwrap_or_else(|e| panic!("{}: evalScale: {e}", prog.name));
        let got_eq = jit.call_i64("evalEq", &[])
            .unwrap_or_else(|e| panic!("{}: evalEq: {e}", prog.name));
        let got_lt = jit.call_i64("evalLt", &[])
            .unwrap_or_else(|e| panic!("{}: evalLt: {e}", prog.name));

        assert_eq!(got_m, prog.expected_mantissa, "{}: mantissa mismatch\n{}", prog.name, prog.source);
        assert_eq!(got_s, prog.expected_scale, "{}: scale mismatch\n{}", prog.name, prog.source);
        assert_eq!(got_eq, 1, "{}: decimalEquals/== mismatch\n{}", prog.name, prog.source);
        assert_eq!(got_lt, prog.expected_lt_probe, "{}: decimalLessThan mismatch\n{}", prog.name, prog.source);
    }
}

#[test]
fn numeric_negative_rejection_matrix() {
    let cases: [(&str, &str, &str); 15] = [
        ("u8_lit_256", "function f() returns UInt8\ndo\n  let x: UInt8 = 256\n  return x\nend\n", "out of range"),
        ("i8_lit_128", "function f() returns Int8\ndo\n  let x: Int8 = 128\n  return x\nend\n", "out of range"),
        ("u8_lit_neg1", "function f() returns UInt8\ndo\n  let x: UInt8 = -1\n  return x\nend\n", "out of range"),
        ("i8_lit_neg129", "function f() returns Int8\ndo\n  let x: Int8 = -129\n  return x\nend\n", "out of range"),
        ("u16_lit_65536", "function f() returns UInt16\ndo\n  let x: UInt16 = 65536\n  return x\nend\n", "out of range"),
        ("u8_plus_u16", "function f(a: UInt8, b: UInt16) returns UInt16\ndo\n  return a + b\nend\n", "mismatched"),
        ("i8_plus_int", "function f(a: Int8, b: Int) returns Int\ndo\n  return a + b\nend\n", "mismatched"),
        ("decimal_plus_float", "function f(a: Decimal, b: Float) returns Decimal\ndo\n  return a + b\nend\n", "mismatched"),
        ("neg_u16", "function f(a: UInt16) returns UInt16\ndo\n  return -a\nend\n", "cannot negate unsigned"),
        ("decimal_div", "function f(a: Decimal, b: Decimal) returns Decimal\ndo\n  return a / b\nend\n", "not supported on exact `Decimal`"),
        ("decimal_rem", "function f(a: Decimal, b: Decimal) returns Decimal\ndo\n  return a % b\nend\n", "not supported on exact `Decimal`"),
        ("bytes_as_string", "function takeStr(s: String) returns Int\ndo\n  return stringLength(s)\nend\nfunction f(b: Bytes) returns Int\ndo\n  return takeStr(b)\nend\n", "String"),
        ("string_as_bytes", "function f(s: String) returns Int\ndo\n  return bytesLength(s)\nend\n", "Bytes"),
        ("array_zero_size", "function f(a: Array<Int, 0>) returns Int\ndo\n  return 0\nend\n", "positive integer"),
        ("array_size_mismatch", "function f(a: Array<UInt8, 16>) returns Array<UInt8, 8>\ndo\n  return a\nend\n", "Array<UInt8, 8>"),
    ];
    for (label, src, substr) in cases {
        assert_numeric_rejected(label, src, substr);
    }
}

#[test]
fn bytes_and_array_conformance() {
    let _guard = RT_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    reset_runtime_state();

    let bytes_src = r#"
function bytesRoundtrip() returns Int
  effects [alloc]
do
  let buf: Bytes = bytesNew()
  let _ = bytesPush(buf, 0)
  let _ = bytesPush(buf, 127)
  let _ = bytesPush(buf, 128)
  let _ = bytesPush(buf, 255)
  let okSet: Bool = bytesSet(buf, 2, 200)
  let oobSet: Bool = bytesSet(buf, 99, 1)
  let b0: UInt8 = bytesGet(buf, 0)
  let b1: UInt8 = bytesGet(buf, 1)
  let b2: UInt8 = bytesGet(buf, 2)
  let b3: UInt8 = bytesGet(buf, 3)
  if okSet and not oobSet and bytesLength(buf) == 4 and b3 > b1 and b2 == 200
    return (b0 as Int) + (b1 as Int) + (b2 as Int) + (b3 as Int)
  end
  return -1
end
"#;
    let bytes_mod = parse_module(bytes_src).expect("parse bytes conformance");
    check_module(&bytes_mod).expect("check bytes conformance");
    let bytes_jit = compile_module_native(&bytes_mod).expect("jit bytes conformance");
    assert_eq!(bytes_jit.call_i64("bytesRoundtrip", &[]).expect("bytes run"), 582);

    // Pure fixed-size Array<UInt8, 16> (`effects none`) checks cleanly with zero `alloc`
    let pure_arr_check_src = r#"
record FixedFrame
  payload: Array<UInt8, 16>
end

function inspectFrame(buf: Array<UInt8, 16>) returns Bool
  effects none
do
  let len: Int = arrayLength(buf)
  let head: UInt8 = arrayGet(buf, 0)
  return len == 16 and head >= 0
end
"#;
    let arr_check_mod = parse_module(pure_arr_check_src).expect("parse pure array check");
    check_module(&arr_check_mod).expect("pure Array<UInt8, 16> must check with effects none");
    assert!(emit_module(&arr_check_mod, EmitTarget::C).expect("emit C").contains("uint8_t payload[16];"));
    assert!(emit_module(&arr_check_mod, EmitTarget::Rust).expect("emit Rust").contains("[u8; 16]"));

    // Pure `effects none` function taking Array<UInt8, 16> compiles cleanly on Cranelift JIT
    let pure_arr_jit_src = r#"
function pureArrayTag(buf: Array<UInt8, 16>, tag: UInt8) returns Int
  effects none
do
  let _ = buf
  return (tag as Int) + 16
end
"#;
    let arr_jit_mod = parse_module(pure_arr_jit_src).expect("parse pure array jit");
    check_module(&arr_jit_mod).expect("check pure array jit");
    let arr_jit = compile_module_native(&arr_jit_mod).expect("compile pure array jit");
    assert!(arr_jit.function_names().contains(&"pureArrayTag"));

    // Contrast: Bytes allocation in `effects none` MUST be rejected
    assert_numeric_rejected(
        "bytes_requires_alloc",
        "function bad() returns Int\n  effects none\ndo\n  let b: Bytes = bytesNew()\n  return bytesLength(b)\nend\n",
        "effect violation",
    );
}
