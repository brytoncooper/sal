use super::EmitError;
use sal_core::ast::{CallArg, ChoiceDecl, ParamMode};
use sal_core::numeric::Decimal128;

pub fn unsupported(target: &'static str, construct: impl Into<String>) -> EmitError {
    EmitError::Unsupported {
        target,
        construct: construct.into(),
    }
}

pub fn choice_has_payload(ch: &ChoiceDecl) -> bool {
    ch.variants.iter().any(|v| !v.fields.is_empty())
}

pub fn parse_decimal_lit(
    raw: &str,
    neg: bool,
    target: &'static str,
) -> Result<Decimal128, EmitError> {
    let text = if neg {
        format!("-{raw}")
    } else {
        raw.to_string()
    };
    Decimal128::parse_str(&text)
        .map_err(|_| unsupported(target, format!("invalid Decimal literal `{text}`")))
}

/// Field-path MVS aliasing between the arguments of one call (mirrors `sal-core`'s checker):
/// two places conflict iff one segment path is a prefix of the other and at least one is
/// `edit` / `take`; `take` always moves the whole root variable.
pub fn check_call_aliasing(args: &[CallArg], target: &'static str) -> Result<(), EmitError> {
    let mut seen: Vec<(Vec<&str>, ParamMode)> = Vec::with_capacity(args.len());
    for arg in args {
        let Some(mut path) = arg.expr.place_path() else { continue };
        if arg.mode == ParamMode::Take {
            path.truncate(1);
        }
        let clash = seen.iter().any(|(prev, mode)| {
            prev.iter().zip(&path).all(|(a, b)| a == b) && (*mode != ParamMode::Read || arg.mode != ParamMode::Read)
        });
        if clash {
            return Err(unsupported(target, format!("aliased `edit` argument `{}`", path.join("."))));
        }
        seen.push((path, arg.mode));
    }
    Ok(())
}

pub fn check_choice_no_payload(ch: &ChoiceDecl, target: &'static str) -> Result<(), EmitError> {
    if choice_has_payload(ch) {
        return Err(unsupported(
            target,
            format!("choice `{}` with payload fields", ch.name),
        ));
    }
    Ok(())
}

pub fn escape_quoted_str(s: &str, mut extra: impl FnMut(&mut String, char) -> bool) -> String {
    const ESC: [(char, &str); 5] = [('\\', "\\\\"), ('"', "\\\""), ('\n', "\\n"), ('\r', "\\r"), ('\t', "\\t")];
    let mut out = String::from('"');
    for ch in s.chars() {
        if let Some((_, e)) = ESC.iter().find(|(k, _)| *k == ch) { out.push_str(e); }
        else if !extra(&mut out, ch) { out.push(ch); }
    }
    out.push('"'); out
}
