//! Command-line argument parsing for `sal-burnin`.

use std::env;
use std::path::PathBuf;
use std::thread;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    All,
    Diff,
    Hostile,
    Concurrency,
    Sace,
    Aot,
    Emit,
    Quality,
}

fn parse_mode(raw: &str) -> Result<Mode, String> {
    match raw {
        "all" => Ok(Mode::All),
        "diff" => Ok(Mode::Diff),
        "hostile" => Ok(Mode::Hostile),
        "concurrency" => Ok(Mode::Concurrency),
        "sace" => Ok(Mode::Sace),
        "aot" => Ok(Mode::Aot),
        "emit" => Ok(Mode::Emit),
        "quality" => Ok(Mode::Quality),
        other => Err(format!(
            "unknown --mode `{other}` (expected all|diff|hostile|concurrency|sace|aot|emit|quality)"
        )),
    }
}

pub struct CliConfig {
    pub duration_secs: u64,
    pub threads: usize,
    pub mode: Mode,
    pub out_dir: PathBuf,
    pub seed: u64,
    pub sace_symbols: usize,
    pub no_aot: bool,
    pub show_help: bool,
}

#[must_use]
pub fn usage() -> &'static str {
    "Usage: sal-burnin [OPTIONS]\n\
     \n\
     Options:\n\
       --duration <secs>       Burn-in duration in seconds (default: 60)\n\
       --threads <n>           Worker thread count (default: available CPU cores)\n\
       --mode <mode>           all|diff|hostile|concurrency|sace|aot|emit|quality (default: all)\n\
                               quality runs one seeded pass (independent of duration and threads)\n\
       --out <dir>             Output dir for status.json, events.jsonl, bugs/ (default: ./burnin-out)\n\
       --seed <u64>            Base deterministic seed (decimal or 0x hex)\n\
       --sace-symbols <n>      SACE graph symbol count (default: 5000)\n\
       --no-aot                Disable AOT cc/ELF compile+exec checks in all/diff modes\n\
       -h, --help              Print this help message\n"
}

fn parse_u64_flex(raw: &str, flag: &str) -> Result<u64, String> {
    if let Some(hex) = raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).map_err(|e| format!("invalid hex for {flag}: {e}"))
    } else {
        raw.parse::<u64>()
            .map_err(|e| format!("invalid integer for {flag}: {e}"))
    }
}

pub fn parse_args() -> Result<CliConfig, String> {
    let default_threads = thread::available_parallelism().map(usize::from).unwrap_or(4);
    let mut cfg = CliConfig {
        duration_secs: 60,
        threads: default_threads.max(1),
        mode: Mode::All,
        out_dir: PathBuf::from("./burnin-out"),
        seed: 0x5A1B_0226_0001,
        sace_symbols: 5_000,
        no_aot: false,
        show_help: false,
    };
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "-h" | "--help" => {
                cfg.show_help = true;
                return Ok(cfg);
            }
            "--no-aot" => cfg.no_aot = true,
            "--duration" => {
                let v = args.next().ok_or("--duration requires a value")?;
                cfg.duration_secs = parse_u64_flex(&v, "--duration")?;
                if cfg.duration_secs == 0 {
                    return Err("--duration must be >= 1".to_string());
                }
            }
            "--threads" => {
                let v = args.next().ok_or("--threads requires a value")?;
                let n = usize::try_from(parse_u64_flex(&v, "--threads")?)
                    .map_err(|_| "--threads out of range")?;
                if n == 0 {
                    return Err("--threads must be >= 1".to_string());
                }
                cfg.threads = n;
            }
            "--mode" => {
                let v = args.next().ok_or("--mode requires a value")?;
                cfg.mode = parse_mode(&v)?;
            }
            "--out" => {
                let v = args.next().ok_or("--out requires a value")?;
                cfg.out_dir = PathBuf::from(v);
            }
            "--seed" => {
                let v = args.next().ok_or("--seed requires a value")?;
                cfg.seed = parse_u64_flex(&v, "--seed")?;
            }
            "--sace-symbols" => {
                let v = args.next().ok_or("--sace-symbols requires a value")?;
                let n = usize::try_from(parse_u64_flex(&v, "--sace-symbols")?)
                    .map_err(|_| "--sace-symbols out of range")?;
                cfg.sace_symbols = n.max(5);
            }
            other => return Err(format!("unknown argument `{other}`\n\n{}", usage())),
        }
    }
    Ok(cfg)
}
