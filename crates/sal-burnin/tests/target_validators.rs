use sal_burnin::diff_emit::{
    compile_and_run_kotlin_with_tools, compile_and_run_swift_with_tool, execute_wgsl_with_tool,
    validate_and_run_st_with_tool, validate_st_with_tool, validate_wgsl_with_tool,
    verify_wgsl_target,
};
use sal_burnin::diff_exec::{
    SUBPROCESS_TIMEOUT, StToolKind, cc_available, kotlin_available, naga_available,
    st_validator_available, swiftc_available, swiftc_bin, wgsl_runner_available,
};
use sal_burnin::gen_rich::generate_emit_supported_case;
use sal_burnin::gen_wave1::{
    generate_emit_rich_host_case, generate_scalar_edit_case, generate_wgsl_supported_case,
};
use sal_burnin::rng::Rng;
use sal_burnin::shrink::{SHRINK_MAX_TIME, shrink_sal_source_with_budget};
use sal_burnin::telemetry::Telemetry;
use sal_codegen::{EmitTarget, emit_module};
use sal_core::{check_module, parse_module};
use serde_json::Value;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

mod target_validator_support;

use target_validator_support::rerun_without_matiec_include;

static VAL_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

struct TestDir(PathBuf);

impl Drop for TestDir {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

fn make_test_dir(tag: &str) -> TestDir {
    let seq = VAL_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("sal_val_test_{tag}_{}_{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create test temp dir");
    TestDir(dir)
}

#[test]
fn mock_naga_pass_fail_timeout_and_honest_counter() {
    let tmp = make_test_dir("naga");
    let telemetry = Telemetry::new_isolated(10, tmp.0.join("tel")).expect("isolated telemetry");
    let mut rng = Rng::new(0x9a6a_0001);
    let seed = rng.next_u64();
    let wcase = generate_wgsl_supported_case(&mut rng, seed);
    let module = parse_module(&wcase.source).expect("parse wgsl case");
    check_module(&module).expect("check wgsl case");

    let count = verify_wgsl_target(&module, false, "wgsl_norun").expect("emit wgsl without naga");
    assert_eq!(count, 1);
    assert_eq!(telemetry.snapshot().wgsl_naga_validated, 0);

    let wgsl = emit_module(&module, EmitTarget::Wgsl).expect("emit wgsl");
    let ok_naga = target_validator_support::write_mock_script(&tmp.0, "naga_ok", "test -f \"$1\" && grep -q 'fn kernelEval' \"$1\"");
    validate_wgsl_with_tool(&wgsl, &ok_naga, SUBPROCESS_TIMEOUT, "naga_ok", Some(&telemetry)).expect("mock naga should pass");
    assert_eq!(telemetry.snapshot().wgsl_naga_validated, 1);

    let bad_naga = target_validator_support::write_mock_script(&tmp.0, "naga_bad", "echo 'wgsl type error on line 7' >&2; exit 1");
    let (sig, detail) = validate_wgsl_with_tool(&wgsl, &bad_naga, SUBPROCESS_TIMEOUT, "naga_bad", Some(&telemetry)).expect_err("mock bad naga should fail");
    assert_eq!(sig, "emit_wgsl_naga_invalid");
    assert!(detail.contains("wgsl type error on line 7"), "detail: {detail}");
    assert_eq!(telemetry.snapshot().wgsl_naga_validated, 1);

    let hang_naga = target_validator_support::write_mock_script(&tmp.0, "naga_hang", "exec sleep 10");
    let start = Instant::now();
    let (tsig, _) = validate_wgsl_with_tool(&wgsl, &hang_naga, Duration::from_millis(150), "naga_hang", Some(&telemetry)).expect_err("mock hanging naga should time out");
    assert_eq!(tsig, "emit_wgsl_naga_timeout");
    assert!(start.elapsed() < Duration::from_secs(3));
    assert_eq!(telemetry.snapshot().wgsl_naga_validated, 1);

    let missing = tmp.0.join("does_not_exist_naga");
    let (msig, _) = validate_wgsl_with_tool(&wgsl, &missing, SUBPROCESS_TIMEOUT, "naga_miss", Some(&telemetry)).expect_err("missing naga should fail");
    assert_eq!(msig, "emit_wgsl_naga_spawn");
    assert_eq!(telemetry.snapshot().wgsl_naga_validated, 1);
}

#[test]
fn mock_wgsl_runner_pass_fault_mismatch_timeout_and_honest_counter() {
    let _ = wgsl_runner_available();
    let tmp = make_test_dir("wgsl_exec");
    let telemetry = Telemetry::new_isolated(10, tmp.0.join("tel")).expect("isolated telemetry");
    let mut rng = Rng::new(0x9a6a_0002);
    let seed = rng.next_u64();
    let wcase = generate_wgsl_supported_case(&mut rng, seed);
    let module = parse_module(&wcase.source).expect("parse wgsl case");
    check_module(&module).expect("check wgsl case");
    let wgsl = emit_module(&module, EmitTarget::Wgsl).expect("emit wgsl");

    let ok_runner = target_validator_support::write_mock_script(&tmp.0, "runner_ok", "test -f \"$1\" && echo 'RESULT=42 FAULT=0'");
    let readback = execute_wgsl_with_tool(&wgsl, Some("kernelEval"), Some(42), &ok_runner, SUBPROCESS_TIMEOUT, "wgsl_ok", Some(&telemetry))
        .expect("mock wgsl runner should pass");
    assert_eq!(readback, (42, 0));
    assert_eq!(telemetry.snapshot().wgsl_executed, 1);

    let fault_runner = target_validator_support::write_mock_script(&tmp.0, "runner_fault", "echo 'RESULT=0 FAULT=1'; exit 1");
    let (fsig, _) = execute_wgsl_with_tool(&wgsl, Some("kernelEval"), Some(0), &fault_runner, SUBPROCESS_TIMEOUT, "wgsl_fault", Some(&telemetry))
        .expect_err("faulting wgsl runner should fail");
    assert_eq!(fsig, "emit_wgsl_exec_fail");
    assert_eq!(telemetry.snapshot().wgsl_executed, 1);

    let mismatch_runner = target_validator_support::write_mock_script(&tmp.0, "runner_mis", "echo 'RESULT=99 FAULT=0'; echo 'mismatch' >&2; exit 1");
    let (msig, _) = execute_wgsl_with_tool(&wgsl, Some("kernelEval"), Some(42), &mismatch_runner, SUBPROCESS_TIMEOUT, "wgsl_mis", Some(&telemetry))
        .expect_err("mismatching wgsl runner should fail");
    assert_eq!(msig, "emit_wgsl_exec_mismatch");
    assert_eq!(telemetry.snapshot().wgsl_executed, 1);

    let wide_runner = target_validator_support::write_mock_script(
        &tmp.0,
        "runner_wide",
        "test \"$#\" -eq 1 && echo 'RESULT=2147483647 FAULT=0'",
    );
    let wide_expected = i64::from(i32::MIN) - 1;
    let (sig, detail) = execute_wgsl_with_tool(
        &wgsl,
        None,
        Some(wide_expected),
        &wide_runner,
        SUBPROCESS_TIMEOUT,
        "wgsl_wide",
        Some(&telemetry),
    )
    .expect_err("a wide oracle must not wrap to the GPU result");
    assert_eq!(sig, "emit_wgsl_exec_mismatch");
    assert!(detail.contains(&wide_expected.to_string()), "{detail}");
    assert_eq!(telemetry.snapshot().wgsl_executed, 1);

    let hang_runner = target_validator_support::write_mock_script(&tmp.0, "runner_hang", "exec sleep 10");
    let start = Instant::now();
    let (tsig, _) = execute_wgsl_with_tool(&wgsl, Some("kernelEval"), None, &hang_runner, Duration::from_millis(150), "wgsl_hang", Some(&telemetry))
        .expect_err("hanging wgsl runner should time out");
    assert_eq!(tsig, "emit_wgsl_exec_timeout");
    assert!(start.elapsed() < Duration::from_secs(3));
    assert_eq!(telemetry.snapshot().wgsl_executed, 1);
}

#[test]
fn mock_kotlin_pass_mismatch_compile_fail_run_fail_and_timeout() {
    let tmp = make_test_dir("kotlin");
    let telemetry = Telemetry::new_isolated(10, tmp.0.join("tel")).expect("isolated telemetry");
    let mut rng = Rng::new(0x4071_1a01);
    let seed = rng.next_u64();
    let scase = generate_emit_supported_case(&mut rng, seed);
    let module = parse_module(&scase.source).expect("parse emit case");
    check_module(&module).expect("check emit case");
    let kt_code = emit_module(&module, EmitTarget::Kotlin).expect("emit kotlin");
    assert!(kt_code.contains("fun entry()"), "kotlin missing entry():\n{kt_code}");

    let mock_kotlinc = target_validator_support::write_mock_script(&tmp.0, "kotlinc_ok",
        "src=\"$1\"; shift\n\
         test -f \"$src\" && grep -q 'fun main()' \"$src\" && grep -q 'println(entry())' \"$src\" || exit 2\n\
         out=''\n\
         while [ $# -gt 0 ]; do if [ \"$1\" = '-d' ]; then shift; out=\"$1\"; fi; shift; done\n\
         test -n \"$out\" || exit 3\n\
         printf 'FAKEJAR' > \"$out\"\n");
    let mock_java_ok = target_validator_support::write_mock_script(&tmp.0, "java_ok", &format!("test \"$1\" = '-jar' && test -f \"$2\" && printf '%s\\n' '{}'", scase.expected));
    compile_and_run_kotlin_with_tools(&kt_code, scase.expected, &mock_kotlinc, &mock_java_ok, SUBPROCESS_TIMEOUT, "kt_ok", Some(&telemetry))
        .expect("mock kotlin compile+run should succeed");
    assert_eq!(telemetry.snapshot().kotlin_binaries, 1);

    let mock_java_wrong = target_validator_support::write_mock_script(&tmp.0, "java_wrong", &format!("printf '%s\\n' '{}'", scase.expected.wrapping_add(1)));
    let (msig, _) = compile_and_run_kotlin_with_tools(&kt_code, scase.expected, &mock_kotlinc, &mock_java_wrong, SUBPROCESS_TIMEOUT, "kt_mismatch", Some(&telemetry))
        .expect_err("mock kotlin mismatch should fail");
    assert_eq!(msig, "emit_kotlin_value_mismatch");
    assert_eq!(telemetry.snapshot().kotlin_binaries, 1);

    let mock_kotlinc_fail = target_validator_support::write_mock_script(&tmp.0, "kotlinc_fail", "echo 'unresolved reference' >&2; exit 1");
    let (csig, cdetail) = compile_and_run_kotlin_with_tools(&kt_code, scase.expected, &mock_kotlinc_fail, &mock_java_ok, SUBPROCESS_TIMEOUT, "kt_cfail", Some(&telemetry))
        .expect_err("mock kotlinc failure should fail");
    assert_eq!(csig, "emit_kotlin_compile");
    assert!(cdetail.contains("unresolved reference"), "detail: {cdetail}");
    assert_eq!(telemetry.snapshot().kotlin_binaries, 1);

    let mock_java_fail = target_validator_support::write_mock_script(&tmp.0, "java_fail", "echo 'ArithmeticException' >&2; exit 1");
    let (rsig, _) = compile_and_run_kotlin_with_tools(&kt_code, scase.expected, &mock_kotlinc, &mock_java_fail, SUBPROCESS_TIMEOUT, "kt_rfail", Some(&telemetry))
        .expect_err("mock java runtime failure should fail");
    assert_eq!(rsig, "emit_kotlin_run");
    assert_eq!(telemetry.snapshot().kotlin_binaries, 1);

    let mock_kotlinc_hang = target_validator_support::write_mock_script(&tmp.0, "kotlinc_hang", "exec sleep 10");
    let (ctsig, _) = compile_and_run_kotlin_with_tools(&kt_code, scase.expected, &mock_kotlinc_hang, &mock_java_ok, Duration::from_millis(150), "kt_ctimeout", Some(&telemetry))
        .expect_err("mock kotlinc hang should time out");
    assert_eq!(ctsig, "emit_kotlin_compile_timeout");

    let mock_java_hang = target_validator_support::write_mock_script(&tmp.0, "java_hang", "exec sleep 10");
    let (rtsig, _) = compile_and_run_kotlin_with_tools(&kt_code, scase.expected, &mock_kotlinc, &mock_java_hang, Duration::from_millis(150), "kt_rtimeout", Some(&telemetry))
        .expect_err("mock java hang should time out");
    assert_eq!(rtsig, "emit_kotlin_run_timeout");
    assert_eq!(telemetry.snapshot().kotlin_binaries, 1);
}

#[test]
fn mock_st_iec2c_and_plc_pass_fail_and_timeout() {
    let tmp = make_test_dir("st");
    let telemetry = Telemetry::new_isolated(10, tmp.0.join("tel")).expect("isolated telemetry");
    let mut rng = Rng::new(0x5711_0001);
    let seed = rng.next_u64();
    let scase = generate_emit_supported_case(&mut rng, seed);
    let module = parse_module(&scase.source).expect("parse st case");
    check_module(&module).expect("check st case");
    let st_code = emit_module(&module, EmitTarget::St).expect("emit st");
    assert!(st_code.contains("FUNCTION entry"), "st missing entry:\n{st_code}");

    let mock_iec2c = target_validator_support::write_mock_script(&tmp.0, "iec2c_ok",
        "out=''; file=''\n\
         while [ $# -gt 0 ]; do case \"$1\" in -T) shift; out=\"$1\" ;; -I) shift ;; -*) ;; *) file=\"$1\" ;; esac; shift; done\n\
         test -d \"$out\" && test -f \"$file\" && grep -q 'END_FUNCTION' \"$file\"\n");
    validate_st_with_tool(&st_code, StToolKind::Iec2c, &mock_iec2c, SUBPROCESS_TIMEOUT, "st_ok", Some(&telemetry)).expect("mock iec2c should pass");
    assert_eq!(telemetry.snapshot().st_validated, 1);
    assert_eq!(telemetry.snapshot().st_executed, 0);

    let mock_iec2c_fail = target_validator_support::write_mock_script(&tmp.0, "iec2c_fail", "echo 'invalid ST syntax at line 12' >&2; exit 1");
    let (fsig, fdetail) = validate_st_with_tool(&st_code, StToolKind::Iec2c, &mock_iec2c_fail, SUBPROCESS_TIMEOUT, "st_fail", Some(&telemetry)).expect_err("mock bad iec2c should fail");
    assert_eq!(fsig, "emit_st_compile");
    assert!(fdetail.contains("invalid ST syntax at line 12"), "detail: {fdetail}");
    assert_eq!(telemetry.snapshot().st_validated, 1);

    let mock_iec2c_hang = target_validator_support::write_mock_script(&tmp.0, "iec2c_hang", "exec sleep 10");
    let (tsig, _) = validate_st_with_tool(&st_code, StToolKind::Iec2c, &mock_iec2c_hang, Duration::from_millis(150), "st_hang", Some(&telemetry)).expect_err("mock hanging iec2c should time out");
    assert_eq!(tsig, "emit_st_compile_timeout");
    assert_eq!(telemetry.snapshot().st_validated, 1);

    let mock_plc = target_validator_support::write_mock_script(&tmp.0, "plc_ok", "test \"$1\" = '--ir' && test -f \"$2\" && test \"$3\" = '-o'\n");
    validate_st_with_tool(&st_code, StToolKind::Plc, &mock_plc, SUBPROCESS_TIMEOUT, "plc_ok", Some(&telemetry)).expect("mock plc should pass");
    assert_eq!(telemetry.snapshot().st_validated, 2);
}

#[test]
fn mock_st_c_execution_honest_counter_and_matiec_include_discovery() {
    // @sace-calls rerun_without_matiec_include
    if !cc_available()
        || rerun_without_matiec_include("mock_st_c_execution_honest_counter_and_matiec_include_discovery")
    {
        return;
    }
    let tmp = make_test_dir("st_c_exec");
    let telemetry = Telemetry::new_isolated(10, tmp.0.join("tel")).expect("isolated telemetry");
    let bin_dir = tmp.0.join("bin");
    let lib_dir = tmp.0.join("share/matiec/lib");
    let c_dir = lib_dir.join("C");
    fs::create_dir_all(&bin_dir).expect("bin dir");
    fs::create_dir_all(&c_dir).expect("matiec C dir");
    fs::write(lib_dir.join("ieclib.txt"), b"(* mock ieclib *)\n").expect("ieclib.txt");
    fs::write(c_dir.join("iec_std_lib.h"), b"typedef int BOOL;\ntypedef int DINT;\ntypedef long long LINT;\ntypedef struct { int s; int ns; } TIME;\nextern TIME __CURRENT_TIME;\n").expect("iec_std_lib.h");

    fs::write(c_dir.join("accessor.h"), b"#define MOCK_ACCESSOR_H\n").expect("accessor.h");
    let mock_iec2c = target_validator_support::write_mock_script(&bin_dir, "iec2c",
        "out=''; inc=''; fault=0\n\
         while [ $# -gt 0 ]; do case \"$1\" in -T) shift; out=\"$1\" ;; -I) shift; inc=\"$1\" ;; -*) ;; *) grep -q FAULT_CASE \"$1\" && fault=1 ;; esac; shift; done\n\
         test -f \"$inc/ieclib.txt\" || { echo 'missing -I lib dir' >&2; exit 2; }\n\
         printf '#ifndef MOCK_ACCESSOR_H\\n#error accessor.h must precede POUS.h\\n#endif\\nstatic DINT ___ENTRY(\\n  BOOL EN, BOOL *__ENO, BOOL *__SAL_FAULT, DINT *__SAL_FAULT_CODE);\\n' > \"$out/POUS.h\"\n\
         printf 'static DINT ___ENTRY(BOOL EN, BOOL *__ENO, BOOL *__SAL_FAULT, DINT *__SAL_FAULT_CODE) { if (*__SAL_FAULT || *__SAL_FAULT_CODE) return -1; *__SAL_FAULT = %s; *__SAL_FAULT_CODE = 2; return 777; }\\n' \"$fault\" > \"$out/POUS.c\"\n");
    validate_and_run_st_with_tool("FUNCTION entry : LINT\nentry := 777;\nEND_FUNCTION\n", 777, StToolKind::Iec2c, &mock_iec2c, SUBPROCESS_TIMEOUT, "st_c_ok", Some(&telemetry))
        .expect("ST C compile+run should pass");
    assert_eq!(telemetry.snapshot().st_validated, 1);
    assert_eq!(telemetry.snapshot().st_executed, 1);

    let (msig, _) = validate_and_run_st_with_tool("FUNCTION entry : LINT\nentry := 777;\nEND_FUNCTION\n", 778, StToolKind::Iec2c, &mock_iec2c, SUBPROCESS_TIMEOUT, "st_c_mis", Some(&telemetry))
        .expect_err("ST C mismatch must fail");
    assert_eq!(msig, "emit_st_value_mismatch");
    let fault = validate_and_run_st_with_tool("(* FAULT_CASE *)", 777, StToolKind::Iec2c, &mock_iec2c, SUBPROCESS_TIMEOUT, "st_c_fault", Some(&telemetry))
        .expect_err("fault must trap even when entry returns the expected value");
    assert_eq!(fault, ("emit_st_fault".to_string(), "ST trapped with SAL_FAULT_CODE=2".to_string()));
    assert_eq!(telemetry.snapshot().st_validated, 3);
    assert_eq!(telemetry.snapshot().st_executed, 1);

    let bad_c_iec2c = target_validator_support::write_mock_script(&bin_dir, "iec2c_badc",
        "out=''\nwhile [ $# -gt 0 ]; do case \"$1\" in -T) shift; out=\"$1\" ;; -I) shift ;; esac; shift; done\n\
         printf 'LINT ENTRY(BOOL EN, BOOL *__ENO);\\n' > \"$out/POUS.h\"\n\
         printf 'LINT ENTRY(BOOL EN, BOOL *__ENO) { syntax error here }\\n' > \"$out/POUS.c\"\n");
    let (csig, _) = validate_and_run_st_with_tool("FUNCTION entry : LINT\nEND_FUNCTION\n", 0, StToolKind::Iec2c, &bad_c_iec2c, SUBPROCESS_TIMEOUT, "st_c_bad", Some(&telemetry))
        .expect_err("broken ST C must fail compile");
    assert_eq!(csig, "emit_st_c_compile");
    assert_eq!(telemetry.snapshot().st_executed, 1);

    // A substring match for ENTRY( used to match another function's name and
    // leave the harness calling an undefined ENTRY.
    let variants = [
        (
            "renamed",
            "LINT Entry__LINT (\n    BOOL EN, BOOL *__ENO, ...);",
            "LINT OTHER_ENTRY(BOOL EN, BOOL *__ENO) { return 0; }\n\
             LINT Entry__LINT (BOOL EN, BOOL *__ENO, ...) { return 777LL; }",
            None,
        ),
        (
            "definition_only",
            "",
            "LINT entry (BOOL EN, BOOL *__ENO) { return 777LL; }",
            None,
        ),
        (
            "missing",
            "",
            "LINT OTHER_ENTRY(BOOL EN, BOOL *__ENO) { return 0; }",
            Some("emit_st_c_entry"),
        ),
        (
            "required_input",
            "LINT ENTRY(BOOL EN, BOOL *__ENO, LINT ARG);",
            "LINT ENTRY(BOOL EN, BOOL *__ENO, LINT ARG) { return ARG; }",
            Some("emit_st_c_entry"),
        ),
    ];
    for (name, header, definition, expected_error) in variants {
        let compiler = target_validator_support::write_mock_script(
            &bin_dir,
            name,
            &format!(
                "out=''\nwhile [ $# -gt 0 ]; do \
                 case \"$1\" in -T) shift; out=\"$1\" ;; esac; shift; done\n\
                 cat > \"$out/POUS.h\" <<'HEADER'\n{header}\nHEADER\n\
                 cat > \"$out/POUS.c\" <<'SOURCE'\n{definition}\nSOURCE"
            ),
        );
        let result = validate_and_run_st_with_tool(
            "FUNCTION entry : LINT\nentry := 777;\nEND_FUNCTION\n",
            777,
            StToolKind::Iec2c,
            &compiler,
            SUBPROCESS_TIMEOUT,
            name,
            Some(&telemetry),
        );
        if let Some(signature) = expected_error {
            let (actual, detail) = result.expect_err(name);
            assert_eq!(actual, signature, "{detail}");
            assert!(detail.contains("entry"), "{detail}");
        } else {
            result.expect(name);
        }
    }
    let no_output = target_validator_support::write_mock_script(&bin_dir, "empty_iec2c", "exit 0");
    let (signature, detail) = validate_and_run_st_with_tool(
        "FUNCTION entry : LINT\nentry := 777;\nEND_FUNCTION\n",
        777,
        StToolKind::Iec2c,
        &no_output,
        SUBPROCESS_TIMEOUT,
        "st_c_missing_output",
        Some(&telemetry),
    )
    .expect_err("successful iec2c with no generated C must fail entry execution");
    assert_eq!(signature, "emit_st_c_entry");
    assert!(detail.contains("POUS.c"), "{detail}");
    assert_eq!(telemetry.snapshot().st_executed, 3);
}

#[test]
fn shrinker_respects_wall_clock_deadline_cap() {
    assert_eq!(SHRINK_MAX_TIME, Duration::from_secs(15));
    let mut src = String::from("function entry() returns Int\n  effects none\ndo\n");
    for i in 0..40 {
        src.push_str(&format!("  let x{i}: Int = {i}\n"));
    }
    src.push_str("  return 1\nend\n");
    let start = Instant::now();
    let shrunk = shrink_sal_source_with_budget(&src, Duration::from_millis(120), &|cand| {
        std::thread::sleep(Duration::from_millis(45));
        cand.contains("return 1")
    });
    assert!(start.elapsed() < Duration::from_secs(2), "shrinker exceeded wall-clock cap: {:?}", start.elapsed());
    assert!(shrunk.contains("return 1"), "shrunk source lost failing predicate");
    assert!(shrunk.lines().count() < src.lines().count(), "shrunk source should keep partial progress");
}

#[test]
fn real_swiftc_executes_emitted_swift_and_updates_honest_counter() {
    let _ = (naga_available(), kotlin_available(), st_validator_available());
    if !swiftc_available() { return; }
    let swiftc = swiftc_bin().expect("swiftc_bin present when swiftc_available");
    let tmp = make_test_dir("swift_real");
    let telemetry = Telemetry::new_isolated(10, tmp.0.join("tel")).expect("isolated telemetry");
    let mut rng = Rng::new(0x501f_0001);
    let cases = [
        { let s = rng.next_u64(); let c = generate_emit_supported_case(&mut rng, s); ("supported", c.source, c.expected) },
        { let s = rng.next_u64(); let c = generate_emit_rich_host_case(&mut rng, s); ("rich_host", c.source, c.expected) },
        { let s = rng.next_u64(); let c = generate_scalar_edit_case(&mut rng, s); ("scalar_edit", c.source, c.expected) },
    ];
    for (idx, (label, src, expected)) in cases.iter().enumerate() {
        let module = parse_module(src).unwrap_or_else(|e| panic!("{label}: parse failed: {e}"));
        check_module(&module).unwrap_or_else(|e| panic!("{label}: check failed: {e}"));
        let swift_code = emit_module(&module, EmitTarget::Swift).unwrap_or_else(|e| panic!("{label}: emit swift failed: {e}"));
        compile_and_run_swift_with_tool(&swift_code, *expected, swiftc, SUBPROCESS_TIMEOUT, &format!("real_sw_{label}"), Some(&telemetry))
            .unwrap_or_else(|(sig, det)| panic!("{label}: real swiftc failed [{sig}]: {det}\n{swift_code}"));
        assert_eq!(telemetry.snapshot().swift_binaries, u64::try_from(idx + 1).expect("idx"));
    }
    let first_mod = parse_module(&cases[0].1).expect("parse");
    let first_sw = emit_module(&first_mod, EmitTarget::Swift).expect("emit");
    let (msig, _) = compile_and_run_swift_with_tool(&first_sw, cases[0].2.wrapping_add(1), swiftc, SUBPROCESS_TIMEOUT, "real_sw_mismatch", Some(&telemetry))
        .expect_err("wrong expected must fail");
    assert_eq!(msig, "emit_swift_value_mismatch");
    assert_eq!(telemetry.snapshot().swift_binaries, 3);
    let (csig, _) = compile_and_run_swift_with_tool("func broken( -> Int64 { return }", 0, swiftc, SUBPROCESS_TIMEOUT, "real_sw_bad", Some(&telemetry))
        .expect_err("invalid swift must fail");
    assert_eq!(csig, "emit_swift_compile");
    assert_eq!(telemetry.snapshot().swift_binaries, 3);
}

#[test]
fn burnin_cli_env_overrides_and_honest_zero_counters() {
    let bin = env!("CARGO_BIN_EXE_sal-burnin");
    let tmp = make_test_dir("cli_env");

    let mock_naga = target_validator_support::write_mock_script(&tmp.0, "naga", "if [ \"$1\" = '--version' ]; then echo 'naga 0.1'; exit 0; fi; test -f \"$1\"");
    let mock_wgsl_runner = target_validator_support::write_mock_script(&tmp.0, "sal-wgsl-runner", "if [ \"$1\" = '--version' ]; then echo 'sal-wgsl-runner 0.1'; exit 0; fi; test -f \"$1\" || exit 1; r=0; while [ $# -gt 0 ]; do [ \"$1\" = '--expect-i32' ] && r=$2; shift; done; echo \"RESULT=$r FAULT=0\"");
    let mock_iec2c = target_validator_support::write_mock_script(&tmp.0, "iec2c", "if [ \"$1\" = '-v' ]; then echo 'matiec 0.1'; exit 0; fi; exit 0");

    let out_enabled = tmp.0.join("out_enabled");
    let res_enabled = Command::new(bin)
        .args(["--mode", "emit", "--duration", "2", "--threads", "1", "--seed", "0x5a7", "--out"]).arg(&out_enabled)
        .env("SAL_NAGA_BIN", &mock_naga).env("SAL_WGSL_RUNNER_BIN", &mock_wgsl_runner)
        .env("SAL_IEC2C_BIN", &mock_iec2c).env("MATIEC_INCLUDE_PATH", &tmp.0).env("SAL_KOTLINC_BIN", "").env("SAL_JAVA_BIN", "")
        .output().expect("run sal-burnin emit with mock naga+wgsl-runner+iec2c");
    let stdout_en = String::from_utf8_lossy(&res_enabled.stdout);
    let stderr_en = String::from_utf8_lossy(&res_enabled.stderr);
    assert!(res_enabled.status.success(), "emit failed:\nstdout:\n{stdout_en}\nstderr:\n{stderr_en}");
    let status_en: Value = serde_json::from_str(&fs::read_to_string(out_enabled.join("status.json")).expect("read status")).expect("parse status");
    assert_eq!(status_en["totals"]["unique_bugs"], Value::from(0), "status: {status_en}");
    assert!(status_en["totals"]["wgsl_naga_validated"].as_u64().unwrap_or(0) >= 1, "status: {status_en}");
    assert!(status_en["totals"]["wgsl_executed"].as_u64().unwrap_or(0) >= 1, "status: {status_en}");
    assert!(status_en["totals"]["st_validated"].as_u64().unwrap_or(0) >= 1, "status: {status_en}");
    assert_eq!(status_en["totals"]["st_executed"], Value::from(0), "mock iec2c did not emit POUS.c: {status_en}");
    assert_eq!(status_en["totals"]["kotlin_binaries"], Value::from(0), "status: {status_en}");
    assert!(stdout_en.contains("targets[") && stdout_en.contains("wgsl_exec=") && stdout_en.contains("st_exec="), "scoreboard:\n{stdout_en}");
    if swiftc_available() {
        assert!(status_en["totals"]["swift_binaries"].as_u64().unwrap_or(0) >= 1, "status: {status_en}");
    }

    let out_disabled = tmp.0.join("out_disabled");
    let res_disabled = Command::new(bin)
        .args(["--mode", "emit", "--duration", "1", "--threads", "1", "--seed", "0x5a8", "--out"]).arg(&out_disabled)
        .env("SAL_NAGA_BIN", "").env("SAL_WGSL_RUNNER_BIN", "").env("SAL_IEC2C_BIN", "")
        .env("SAL_KOTLINC_BIN", "").env("SAL_JAVA_BIN", "").env("SAL_SWIFTC_BIN", "")
        .output().expect("run sal-burnin emit with tools disabled");
    assert!(res_disabled.status.success(), "disabled emit failed:\n{}", String::from_utf8_lossy(&res_disabled.stderr));
    let status_dis: Value = serde_json::from_str(&fs::read_to_string(out_disabled.join("status.json")).expect("read status")).expect("parse status");
    for key in ["wgsl_naga_validated", "wgsl_executed", "st_validated", "st_executed", "kotlin_binaries", "swift_binaries"] {
        assert_eq!(status_dis["totals"][key], Value::from(0), "expected honest 0 for {key}: {status_dis}");
    }
}
