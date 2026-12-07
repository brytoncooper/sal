#![no_main]

use libfuzzer_sys::fuzz_target;
use sal_core::{check_module, parse_module};

fuzz_target!(|data: &[u8]| {
    let Ok(src) = std::str::from_utf8(data) else {
        return;
    };
    if let Ok(module) = parse_module(src) {
        let _ = check_module(&module);
    }
});
