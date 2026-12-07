#![forbid(unsafe_code)]
//! Monster Burn-In Suite CLI entrypoint for SAL.

use std::process::ExitCode;

fn main() -> ExitCode {
    sal_burnin::run_cli()
}
