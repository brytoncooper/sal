use sal_codegen::aot::link_c_harness;
use sal_codegen::runtime::reset_runtime_state;
use sal_codegen::{
    EmitTarget, compile_module_native, compile_module_object, compile_module_wasm, emit_module,
};
use sal_core::{check_module, parse_module};
use std::fs;
use std::process::Command;
use std::sync::{Mutex, PoisonError};

static RT_LOCK: Mutex<()> = Mutex::new(());

fn node_available() -> bool {
    Command::new("node")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

fn run_node_wasm(bytes: &[u8], script_body: &str) {
    let hex: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
    let script = format!(
        "const bytes = Uint8Array.from(Buffer.from('{hex}', 'hex'));\n\
         WebAssembly.instantiate(bytes, {{}}).then(({{ instance }}) => {{\n\
           const e = instance.exports;\n\
           {script_body}\n\
         }}).catch((err) => {{ console.error(err); process.exit(1); }});\n"
    );
    let out = Command::new("node")
        .args(["-e", &script])
        .output()
        .expect("spawn node");
    assert!(
        out.status.success(),
        "node WASM check failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn executes_exact_decimal_and_bytes_on_cranelift_jit() {
    let _guard = RT_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    reset_runtime_state();

    let src = r#"
function decimalAdditionExact() returns Bool
  effects none
do
  let a: Decimal = 0.1
  let b: Decimal = 0.2
  let neg: Decimal = -0.3
  let sum: Decimal = a + b
  return sum == 0.3 and (sum + neg) == 0.0
end

function decimalFinancialTotal() returns Int
  effects none
do
  let subtotal: Decimal = 19.99 * 3
  let total: Decimal = subtotal + 0.03
  let expected: Decimal = 60.00
  if total == expected and decimalMantissa(total) == 60 and decimalScale(total) == 0
    return total as Int
  end
  return -1
end

function decimalBuiltinsAndOrder() returns Int
  effects none
do
  let a = decimalFromScaled(10, 1)
  let b = decimalFromScaled(100, 2)
  let c = decimalAdd(a, decimalFromInt(2))
  let d = decimalSub(c, decimalFromScaled(5, 1))
  let prod = decimalMul(d, decimalFromInt(4))
  if decimalEquals(a, b) and decimalLessThan(a, prod) and prod == 10.0
    return decimalMantissa(prod)
  end
  return -1
end

function bytesRoundtrip() returns Int
  effects [alloc]
do
  let buf: Bytes = bytesNew()
  let _ = bytesPush(buf, 250)
  let _ = bytesPush(buf, 42)
  let ok: Bool = bytesSet(buf, 1, 99)
  let first: UInt8 = bytesGet(buf, 0)
  let second: UInt8 = bytesGet(buf, 1)
  if ok and first == 250 and second == 99 and bytesLength(buf) == 2
    return (first as Int) + (second as Int)
  end
  return -1
end
"#;
    let module = parse_module(src).expect("parse decimal+bytes module");
    check_module(&module).expect("check decimal+bytes module");
    let compiled = compile_module_native(&module).expect("compile decimal+bytes JIT");

    assert_eq!(compiled.call_i64("decimalAdditionExact", &[]).expect("call"), 1);
    assert_eq!(compiled.call_i64("decimalFinancialTotal", &[]).expect("call"), 60);
    assert_eq!(compiled.call_i64("decimalBuiltinsAndOrder", &[]).expect("call"), 10);
    assert_eq!(compiled.call_i64("bytesRoundtrip", &[]).expect("call"), 349);
}

#[test]
fn executes_exact_hardware_widths_identically_on_jit_and_wasm() {
    let src = r#"
function u8DivAndCmp(a: UInt8, b: UInt8) returns UInt8
  effects none
do
  if a > b
    return a / b
  end
  return a + b
end

function i16SignedMath(a: Int16, b: Int16) returns Int16
  effects none
do
  let diff: Int16 = a - b
  return diff * 2
end

function i32MulAdd(a: Int32, b: Int32) returns Int32
  effects none
do
  return a * b + 7
end

function f32Combine(x: Float32, y: Float32) returns Float32
  effects none
do
  return x + y * 2.0
end

function u64DivAndCmp(a: UInt64, b: UInt64) returns UInt64
  effects none
do
  if a > b
    return a / b
  end
  return a + b
end

function widenChain(byteVal: UInt8, signedVal: Int8) returns Int
  effects none
do
  let wideU: Int16 = byteVal as Int16
  let wideS: Int16 = signedVal as Int16
  let sum16: Int16 = wideU + wideS
  return sum16 as Int
end
"#;
    let module = parse_module(src).expect("parse exact width module");
    check_module(&module).expect("check exact width module");

    // 1. Cranelift JIT execution
    let jit = compile_module_native(&module).expect("compile exact widths JIT");
    // 250u8 > 10u8 (unsigned! would fail if treated as signed -6i8) => 250 / 10 == 25
    assert_eq!(jit.call_u8("u8DivAndCmp", &[250, 10]).expect("u8"), 25);
    assert_eq!(jit.call_u8("u8DivAndCmp", &[10, 20]).expect("u8"), 30);
    assert_eq!(jit.call_i16("i16SignedMath", &[100, 350]).expect("i16"), -500);
    assert_eq!(jit.call_i32("i32MulAdd", &[1000, -20]).expect("i32"), -19_993);
    // 2^63 + 10 > 10 as UInt64 (negative if treated as signed!) => unsigned division
    let big_u64 = (1_u64 << 63) + 10;
    assert_eq!(jit.call_u64("u64DivAndCmp", &[big_u64, 10]).expect("u64"), big_u64 / 10);
    assert!((jit.call_f32("f32Combine", &[1.5, 2.25]).expect("f32") - 6.0).abs() < 1e-6);

    // 2. WebAssembly 1.0 compilation & differential execution
    let wasm = compile_module_wasm(&module).expect("compile exact widths WASM");
    assert_eq!(&wasm.bytes[..8], &[0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]);
    if node_available() {
        run_node_wasm(
            &wasm.bytes,
            "if (e.u8DivAndCmp(250, 10) !== 25) throw new Error('u8DivAndCmp(250,10)=' + e.u8DivAndCmp(250,10));\n\
             if (e.u8DivAndCmp(10, 20) !== 30) throw new Error('u8DivAndCmp(10,20)');\n\
             if (e.i16SignedMath(100, 350) !== -500) throw new Error('i16SignedMath');\n\
             if (e.i32MulAdd(1000, -20) !== -19993) throw new Error('i32MulAdd');\n\
             const big = (1n << 63n) + 10n;\n\
             if (BigInt.asUintN(64, e.u64DivAndCmp(big, 10n)) !== big / 10n) throw new Error('u64DivAndCmp');\n\
             if (Math.abs(e.f32Combine(1.5, 2.25) - 6.0) > 1e-6) throw new Error('f32Combine');\n\
             if (e.widenChain(250, -10) !== 240n) throw new Error('widenChain=' + e.widenChain(250, -10));",
        );
    }

    // 3. AOT object emission + linked native execution (verifying AOT unsigned semantics)
    let aot = compile_module_object(&module).expect("compile exact widths AOT");
    assert!(aot.object_bytes.len() >= 16);
    if Command::new("cc").arg("--version").output().is_ok_and(|o| o.status.success()) {
        let dir = std::env::temp_dir().join(format!("sal_numeric_aot_{}", std::process::id()));
        let _ = fs::create_dir_all(&dir);
        let obj = dir.join("numeric.o");
        let exe = dir.join("numeric_exe");
        fs::write(&obj, &aot.object_bytes).expect("write aot .o");
        let c_main = r#"
#include <stdint.h>
extern uint8_t u8DivAndCmp(uint8_t a, uint8_t b);
extern uint64_t u64DivAndCmp(uint64_t a, uint64_t b);
extern int64_t widenChain(uint8_t byteVal, int8_t signedVal);
int main(void) {
    uint64_t big = (1ULL << 63) + 10ULL;
    if (u8DivAndCmp(250, 10) != 25) return 1;
    if (u64DivAndCmp(big, 10) != big / 10) return 2;
    if (widenChain(250, -10) != 240) return 3;
    return 0;
}
"#;
        link_c_harness(&obj, c_main, &exe).expect("link AOT numeric harness");
        let status = Command::new(&exe).status().expect("run AOT numeric exe");
        let _ = fs::remove_dir_all(&dir);
        assert!(status.success(), "AOT native unsigned check failed: {status}");
    }
}

#[test]
fn emits_exact_widths_decimal_bytes_and_arrays_across_all_targets() {
    let hw_src = r#"
record HardwareFrame
  tag: UInt8
  payload: Array<UInt8, 16>
  ratio: Float32
end
"#;
    let hw_mod = parse_module(hw_src).expect("parse hardware emitter fixture");
    check_module(&hw_mod).expect("check hardware emitter fixture");
    let c_out = emit_module(&hw_mod, EmitTarget::C).expect("emit C hardware frame");
    assert!(c_out.contains("uint8_t tag;"), "C:\n{c_out}");
    assert!(c_out.contains("uint8_t payload[16];"), "C:\n{c_out}");
    assert!(
        emit_module(&hw_mod, EmitTarget::Rust)
            .expect("emit Rust hardware frame")
            .contains("[u8; 16]")
    );
    assert!(
        emit_module(&hw_mod, EmitTarget::St)
            .expect("emit ST hardware frame")
            .contains("ARRAY[0..15] OF USINT")
    );
    assert!(emit_module(&hw_mod, EmitTarget::Wgsl).is_err(), "WGSL must reject UInt8");

    let gpu_mod = parse_module(
        "record GpuFrame\n  tag: UInt32\n  lanes: Array<Float32, 4>\n  ratio: Float32\nend\n",
    )
    .expect("parse gpu frame");
    check_module(&gpu_mod).expect("check gpu frame");
    let wgsl_out = emit_module(&gpu_mod, EmitTarget::Wgsl).expect("emit WGSL gpu frame");
    assert!(wgsl_out.contains("struct GpuFrame"), "WGSL:\n{wgsl_out}");
    assert!(wgsl_out.contains("array<f32, 4>"), "WGSL:\n{wgsl_out}");

    let dec_mod = parse_module(
        "record DecFrame\n  tag: UInt8\n  payload: Array<UInt8, 16>\n  amount: Decimal\n  ratio: Float32\nend\n",
    )
    .expect("parse decimal frame");
    check_module(&dec_mod).expect("check decimal frame");
    assert!(emit_module(&dec_mod, EmitTarget::C).expect("emit C dec").contains("SalDecimal amount;"));
    assert!(emit_module(&dec_mod, EmitTarget::Rust).expect("emit Rust dec").contains("pub amount: SalDecimal"));
    assert!(emit_module(&dec_mod, EmitTarget::Js).is_err(), "JS must reject fixed-size Array");
    assert!(emit_module(&dec_mod, EmitTarget::St).is_err(), "ST must reject Decimal");
    assert!(emit_module(&dec_mod, EmitTarget::Wgsl).is_err(), "WGSL must reject Decimal");

    let js_dec_mod = parse_module(
        "record PriceTag\n  tag: UInt8\n  amount: Decimal\n  ratio: Float32\nend\n\
         function addTax(p: PriceTag) returns Decimal\n  effects none\ndo\n  return p.amount + 0.25\nend\n",
    )
    .expect("parse js decimal module");
    check_module(&js_dec_mod).expect("check js decimal module");
    assert!(emit_module(&js_dec_mod, EmitTarget::Js).expect("emit JS dec").contains("salDecAdd"));

    let full_src = r#"
record Frame
  tag: UInt8
  payload: Array<UInt8, 16>
  amount: Decimal
  raw: Bytes
  ratio: Float32
end
"#;
    let full_mod = parse_module(full_src).expect("parse emitter fixture");
    check_module(&full_mod).expect("check emitter fixture");
    let rs_full = emit_module(&full_mod, EmitTarget::Rust).expect("emit Rust full frame");
    assert!(rs_full.contains("pub amount: SalDecimal"), "Rust:\n{rs_full}");
    assert!(rs_full.contains("pub raw: Vec<u8>"), "Rust:\n{rs_full}");
    assert!(
        emit_module(&full_mod, EmitTarget::Swift)
            .expect("emit Swift frame")
            .contains("public var amount: Decimal")
    );
    assert!(
        emit_module(&full_mod, EmitTarget::Kotlin)
            .expect("emit Kotlin frame")
            .contains("var raw: ByteArray")
    );
    assert!(emit_module(&full_mod, EmitTarget::C).is_err(), "C must reject Bytes");
    assert!(emit_module(&full_mod, EmitTarget::Js).is_err(), "JS must reject Bytes");
    assert!(emit_module(&full_mod, EmitTarget::St).is_err(), "ST must reject Decimal/Bytes");
    assert!(emit_module(&full_mod, EmitTarget::Wgsl).is_err(), "WGSL must reject Bytes/Decimal");
}
