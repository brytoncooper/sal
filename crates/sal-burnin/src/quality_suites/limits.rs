use super::TARGETS;
use crate::diff_exec::run_cmd_with_timeout;
use sal_codegen::{compile_module_native, compile_module_wasm, emit_module};
use sal_core::{check_module, parse_module};
use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;
use std::time::Duration;

const CASES: [&str; 8] = [
    "parentheses",
    "unary",
    "nested ifs",
    "cyclic records",
    "cyclic units",
    "match arms",
    "record fields",
    "parameters",
];

pub(crate) const CLI_CASE_ARG: &str = "--adversarial-compiler-child";
const CASE_ENV: &str = "SAL_PHASE0_COMPILER_CASE";
const CASE_BUDGET: Duration = Duration::from_secs(3);

fn source_for_case(case: &str) -> Option<String> {
    Some(match case {
        "parentheses" => format!(
            "function entry() returns Int do\nreturn {}1{}\nend\n",
            "(".repeat(500),
            ")".repeat(500)
        ),
        "unary" => format!(
            "function entry() returns Bool do\nreturn {}true\nend\n",
            "not ".repeat(500)
        ),
        "nested ifs" => format!(
            "function entry() returns Int do\n{}return 1\n{}return 0\nend\n",
            "if true\n".repeat(256),
            "end\n".repeat(256)
        ),
        "cyclic records" => "record Left\nother: Right\nend\nrecord Right\nother: Left\nend\n\
            function entry(value: Left) returns Left do return value end\n"
            .to_string(),
        "cyclic units" => "unit Left: Right\nunit Right: Left\n\
            function entry(value: Left) returns Left do return value end\n"
            .to_string(),
        "match arms" => {
            let mut text = "function entry(value: Int) returns Int do\nmatch value\n".to_string();
            for index in 0..250 {
                let _ = writeln!(text, "case {index}\nreturn {index}");
            }
            text.push_str("else\nreturn -1\nend\nend\n");
            text
        }
        "record fields" => {
            let mut text = "record Wide\n".to_string();
            for index in 0..500 {
                let _ = writeln!(text, "field{index}: Int");
            }
            text.push_str(
                "end\nfunction entry(value: Wide) returns Int do return value.field499 end\n",
            );
            text
        }
        "parameters" => {
            let parameters = (0..500)
                .map(|index| format!("value{index}: Int"))
                .collect::<Vec<_>>();
            format!(
                "function entry({}) returns Int do return value499 end\n",
                parameters.join(", ")
            )
        }
        _ => return None,
    })
}

/// Check each case in a bounded child registering the adversarial compiler test.
///
/// # Errors
/// Reports all cases that timed out, crashed, or failed to execute.
pub fn check_adversarial_compiler_limits(executable: &Path) -> Result<usize, String> {
    check_limits(
        executable,
        &["--exact", "adversarial_compiler_child", "--nocapture"],
    )
}

// @sace-calls check_limits
pub(crate) fn check_cli_compiler_limits() -> Result<usize, String> {
    let executable = std::env::current_exe().map_err(|error| error.to_string())?;
    check_limits(&executable, &[CLI_CASE_ARG])
}

fn check_limits(executable: &Path, args: &[&str]) -> Result<usize, String> {
    let mut failures = Vec::new();
    for case in CASES {
        let mut command = Command::new(executable);
        command.args(args).env(CASE_ENV, case);
        match run_cmd_with_timeout(&mut command, None, CASE_BUDGET, case) {
            Ok(output)
                if output.status.success()
                    && String::from_utf8_lossy(&output.stdout)
                        .contains("SAL compiler case completed") => {}
            Ok(output) => failures.push(format!(
                "{case}: child {}:\n{}{}",
                output.status,
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            )),
            Err(error) => failures.push(error),
        }
    }
    if failures.is_empty() {
        Ok(CASES.len())
    } else {
        Err(failures.join("\n"))
    }
}

/// Run the selected case inside the isolated test process.
///
/// # Errors
/// Returns an error for an unrecognized case or invalid environment value.
pub fn run_adversarial_compiler_case() -> Result<(), String> {
    let case = match std::env::var(CASE_ENV) {
        Ok(case) => case,
        Err(std::env::VarError::NotPresent) => return Ok(()),
        Err(error) => return Err(error.to_string()),
    };
    let source = source_for_case(&case).ok_or_else(|| format!("unknown compiler case {case}"))?;
    eprintln!("{case}: parse");
    if let Ok(module) = parse_module(&source) {
        eprintln!("{case}: check");
        if check_module(&module).is_ok() {
            eprintln!("{case}: Cranelift");
            drop(compile_module_native(&module));
            eprintln!("{case}: WASM");
            drop(compile_module_wasm(&module));
            for target in TARGETS {
                eprintln!("{case}: {target:?}");
                drop(emit_module(&module, target));
            }
        }
    }
    println!("SAL compiler case completed");
    Ok(())
}
