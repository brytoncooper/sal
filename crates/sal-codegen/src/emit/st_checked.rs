use super::super::contracts::LoweredContracts;
use super::super::{EmitContext, EmitError, unsupported};
use super::st_expr::{st_infer_ty, st_type};
use sal_core::ast::{FnDecl, Pattern, Stmt, TypeExpr};
use sal_core::numeric::IntWidth;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

pub const TARGET: &str = "st";
pub(super) const ST_FAULT_ARGS: &str = "SAL_FAULT, SAL_FAULT_CODE";
pub(super) const ST_FAULT_GUARD: &str = "IF SAL_FAULT THEN RETURN; END_IF;";

const ST_FAULT_PARAMS: &str =
    "VAR_IN_OUT\n    SAL_FAULT : BOOL;\n    SAL_FAULT_CODE : DINT;\nEND_VAR";

pub fn st_ident(name: &str) -> String {
    const ST_RESERVED: &[&str] = &[
        "ABS", "ABSTRACT", "ACOS", "ACTION", "ADD", "AND", "ANY", "ANY_BIT", "ANY_DATE",
        "ANY_DERIVED", "ANY_ELEMENTARY", "ANY_INT", "ANY_MAGNITUDE", "ANY_NUM", "ANY_REAL",
        "ANY_STRING", "ARRAY", "ASIN", "AT", "ATAN", "AUTO", "BOOL", "BY", "BYTE", "CASE", "CHAR",
        "CLASS", "CONCAT", "CONFIGURATION", "CONSTANT", "CONTINUE", "COS", "CTD", "CTU", "CTUD",
        "DATE", "DATE_AND_TIME", "DELETE", "DINT", "DIV", "DO", "DT", "DWORD", "ELSE", "ELSIF",
        "EN", "END_ACTION", "END_CASE", "END_CLASS", "END_CONFIGURATION", "END_FOR",
        "END_FUNCTION", "END_FUNCTION_BLOCK", "END_IF", "END_INTERFACE", "END_METHOD",
        "END_NAMESPACE", "END_PROGRAM", "END_REPEAT", "END_RESOURCE", "END_STEP", "END_STRUCT",
        "END_TRANSITION", "END_TYPE", "END_VAR", "END_WHILE", "ENO", "EQ", "EXIT", "EXP", "EXPT",
        "EXTENDS", "FALSE", "FINAL", "FIND", "FOR", "FROM", "FUNCTION", "FUNCTION_BLOCK",
        "F_EDGE", "F_TRIG", "GE", "GT", "IF", "IMPLEMENTS", "INITIAL_STEP", "INSERT", "INT",
        "INTERFACE", "INTERNAL", "INTERVAL", "LDATE", "LDATE_AND_TIME", "LDT", "LE", "LEFT",
        "LEN", "LIMIT", "LINT", "LN", "LOG", "LREAL", "LT", "LTIME", "LTIME_OF_DAY", "LTOD",
        "LWORD", "MAX", "METHOD", "MID", "MIN", "MOD", "MOVE", "MUL", "MUX", "NAMESPACE", "NE",
        "NON_RETAIN", "NOT", "NULL", "OF", "ON", "OR", "OVERRIDE", "PRIORITY", "PRIVATE",
        "PROGRAM", "PROTECTED", "PUBLIC", "READ_ONLY", "READ_WRITE", "REAL", "REF", "REF_TO",
        "REPEAT", "REPLACE", "RESOURCE", "RETAIN", "RETURN", "RIGHT", "ROL", "ROR", "RS",
        "R_EDGE", "R_TRIG", "SEL", "SHL", "SHR", "SIN", "SINGLE", "SINT", "SQRT", "SR", "STEP",
        "STRING", "STRUCT", "SUB", "SUPER", "TAN", "TASK", "THEN", "THIS", "TIME", "TIME_OF_DAY",
        "TO", "TOD", "TOF", "TON", "TP", "TRANSITION", "TRUE", "TRUNC", "TYPE", "UDINT", "UINT",
        "ULINT", "UNTIL", "USING", "USINT", "VAR", "VAR_ACCESS", "VAR_CONFIG", "VAR_EXTERNAL",
        "VAR_GLOBAL", "VAR_INPUT", "VAR_IN_OUT", "VAR_OUTPUT", "VAR_TEMP", "WCHAR", "WHILE",
        "WITH", "WORD", "WSTRING", "XOR",
    ];
    let upper = name.to_ascii_uppercase();
    if ST_RESERVED.contains(&upper.as_str()) {
        format!("sal_{name}")
    } else {
        name.to_string()
    }
}

pub fn st_register_unique(
    seen: &mut BTreeSet<String>,
    raw: &str,
    kind: &str,
) -> Result<String, EmitError> {
    let escaped = st_ident(raw);
    if !seen.insert(escaped.to_ascii_uppercase()) {
        return Err(unsupported(
            TARGET,
            format!("case-insensitive ST identifier collision on {kind} `{raw}`"),
        ));
    }
    Ok(escaped)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum StHelper {
    Add(IntWidth),
    Sub(IntWidth),
    Mul(IntWidth),
    Div(IntWidth),
    Mod(IntWidth),
    Neg(IntWidth),
    IntCast(IntWidth, IntWidth),
    FloatToInt { is_f32: bool, dst: IntWidth },
}

pub struct StModuleTracker {
    pub helpers: BTreeSet<StHelper>,
    pub ctors: BTreeSet<String>,
    /// Phase 1.1.1 helper `FUNCTION` sources (shift / rotate / index / assert).
    pub p111: BTreeSet<String>,
}

pub fn st_int_width(w: IntWidth) -> &'static str {
    match w {
        IntWidth::Int8 => "SINT",
        IntWidth::Int16 => "INT",
        IntWidth::Int32 => "DINT",
        IntWidth::Int64 => "LINT",
        IntWidth::UInt8 => "USINT",
        IntWidth::UInt16 => "UINT",
        IntWidth::UInt32 => "UDINT",
        IntWidth::UInt64 => "ULINT",
    }
}

pub fn st_min_lit(w: IntWidth) -> String {
    if w == IntWidth::Int64 {
        "(-9223372036854775807 - 1)".to_string()
    } else {
        w.min_val().to_string()
    }
}

pub fn st_helper_name(h: StHelper) -> String {
    match h {
        StHelper::Add(w) => format!("SAL_ADD_{}", st_int_width(w)),
        StHelper::Sub(w) => format!("SAL_SUB_{}", st_int_width(w)),
        StHelper::Mul(w) => format!("SAL_MUL_{}", st_int_width(w)),
        StHelper::Div(w) => format!("SAL_DIV_{}", st_int_width(w)),
        StHelper::Mod(w) => format!("SAL_MOD_{}", st_int_width(w)),
        StHelper::Neg(w) => format!("SAL_NEG_{}", st_int_width(w)),
        StHelper::IntCast(s, d) => format!("SAL_CAST_{}_TO_{}", st_int_width(s), st_int_width(d)),
        StHelper::FloatToInt { is_f32, dst } => {
            format!(
                "SAL_{}_TO_{}",
                if is_f32 { "REAL" } else { "LREAL" },
                st_int_width(dst)
            )
        }
    }
}

fn emit_fault_ret(out: &mut String, fn_name: &str, code: u8, indent: usize) {
    let pad = " ".repeat(indent);
    let _ = writeln!(
        out,
        "{pad}SAL_FAULT := TRUE;\n{pad}SAL_FAULT_CODE := {code};\n{pad}{fn_name} := 0;\n{pad}RETURN;"
    );
}

fn emit_add_sub_helper(out: &mut String, w: IntWidth, is_add: bool) {
    let ty = st_int_width(w);
    let name = if is_add {
        format!("SAL_ADD_{ty}")
    } else {
        format!("SAL_SUB_{ty}")
    };
    let min_l = st_min_lit(w);
    let max_l = w.max_val();
    let _ = writeln!(
        out,
        "FUNCTION {name} : {ty}\nVAR_INPUT\n    a : {ty};\n    b : {ty};\nEND_VAR\n{ST_FAULT_PARAMS}\n    {ST_FAULT_GUARD}"
    );
    if w.is_signed() {
        let (upper, lower, bound_op) = if is_add {
            (">", "<", "-")
        } else {
            ("<", ">", "+")
        };
        for (sign, cmp, bound) in [(upper, ">", max_l.to_string()), (lower, "<", min_l)] {
            let _ = writeln!(
                out,
                "    IF b {sign} 0 THEN\n        IF a {cmp} ({bound} {bound_op} b) THEN"
            );
            emit_fault_ret(out, &name, 1, 12);
            out.push_str("        END_IF;\n    END_IF;\n");
        }
        let op = if is_add { "+" } else { "-" };
        let _ = writeln!(out, "    {name} := a {op} b;\nEND_FUNCTION\n");
        return;
    } else if is_add {
        let _ = writeln!(out, "    IF a > ({max_l} - b) THEN");
    } else {
        let _ = writeln!(out, "    IF a < b THEN");
    }
    emit_fault_ret(out, &name, 1, 8);
    let op = if is_add { "+" } else { "-" };
    let _ = writeln!(out, "    END_IF;\n    {name} := a {op} b;\nEND_FUNCTION\n");
}

fn emit_mul_helper(out: &mut String, w: IntWidth) {
    let ty = st_int_width(w);
    let name = format!("SAL_MUL_{ty}");
    let min_l = st_min_lit(w);
    let max_l = w.max_val();
    let _ = writeln!(
        out,
        "FUNCTION {name} : {ty}\nVAR_INPUT\n    a : {ty};\n    b : {ty};\nEND_VAR\n{ST_FAULT_PARAMS}\n    {ST_FAULT_GUARD}"
    );
    if w.is_signed() {
        let _ = writeln!(
            out,
            "    IF (a = 0) OR (b = 0) THEN\n        {name} := 0;\n        RETURN;\n    END_IF;"
        );
        let _ = writeln!(
            out,
            "    IF ((a = {min_l}) AND (b = -1)) OR ((b = {min_l}) AND (a = -1)) THEN"
        );
        emit_fault_ret(out, &name, 1, 8);
        let _ = writeln!(out, "    END_IF;");
        for (sign, bound) in [
            ("(a > 0) AND (b > 0)", format!("a > ({max_l} / b)")),
            ("(a > 0) AND (b < 0)", format!("b < ({min_l} / a)")),
            ("(a < 0) AND (b > 0)", format!("a < ({min_l} / b)")),
            ("(a < 0) AND (b < 0)", format!("a < ({max_l} / b)")),
        ] {
            let _ = writeln!(out, "    IF {sign} THEN\n        IF {bound} THEN");
            emit_fault_ret(out, &name, 1, 12);
            out.push_str("        END_IF;\n    END_IF;\n");
        }
    } else {
        let _ = writeln!(out, "    IF b <> 0 THEN\n        IF a > ({max_l} / b) THEN");
        emit_fault_ret(out, &name, 1, 12);
        out.push_str("        END_IF;\n    END_IF;\n");
    }
    let _ = writeln!(out, "    {name} := a * b;\nEND_FUNCTION\n");
}

fn emit_div_mod_helper(out: &mut String, w: IntWidth, is_div: bool) {
    let ty = st_int_width(w);
    let name = if is_div {
        format!("SAL_DIV_{ty}")
    } else {
        format!("SAL_MOD_{ty}")
    };
    let min_l = st_min_lit(w);
    let _ = writeln!(
        out,
        "FUNCTION {name} : {ty}\nVAR_INPUT\n    a : {ty};\n    b : {ty};\nEND_VAR\n{ST_FAULT_PARAMS}\n    {ST_FAULT_GUARD}"
    );
    let _ = writeln!(out, "    IF b = 0 THEN");
    emit_fault_ret(out, &name, 2, 8);
    let _ = writeln!(out, "    END_IF;");
    if w.is_signed() {
        let _ = writeln!(out, "    IF (a = {min_l}) AND (b = -1) THEN");
        emit_fault_ret(out, &name, 1, 8);
        let _ = writeln!(out, "    END_IF;");
    }
    let op = if is_div { "/" } else { "MOD" };
    let _ = writeln!(out, "    {name} := a {op} b;\nEND_FUNCTION\n");
}

fn emit_neg_helper(out: &mut String, w: IntWidth) {
    let ty = st_int_width(w);
    let name = format!("SAL_NEG_{ty}");
    let _ = writeln!(
        out,
        "FUNCTION {name} : {ty}\nVAR_INPUT\n    a : {ty};\nEND_VAR\n{ST_FAULT_PARAMS}\n    {ST_FAULT_GUARD}"
    );
    let _ = writeln!(out, "    IF a = {} THEN", st_min_lit(w));
    emit_fault_ret(out, &name, 1, 8);
    let _ = writeln!(out, "    END_IF;\n    {name} := -a;\nEND_FUNCTION\n");
}

fn emit_int_cast_helper(out: &mut String, sw: IntWidth, dw: IntWidth) {
    let st = st_int_width(sw);
    let dt = st_int_width(dw);
    let name = format!("SAL_CAST_{st}_TO_{dt}");
    let _ = writeln!(
        out,
        "FUNCTION {name} : {dt}\nVAR_INPUT\n    v : {st};\nEND_VAR\n{ST_FAULT_PARAMS}\n    {ST_FAULT_GUARD}"
    );
    let cond = match (sw.is_signed(), dw.is_signed()) {
        (true, true) => format!("(v < {}) OR (v > {})", st_min_lit(dw), dw.max_val()),
        (false, _) => format!("v > {}", dw.max_val()),
        (true, false) if dw.max_val() < sw.max_val() => {
            format!("(v < 0) OR (v > {})", dw.max_val())
        }
        (true, false) => "v < 0".to_string(),
    };
    let _ = writeln!(out, "    IF {cond} THEN");
    emit_fault_ret(out, &name, 3, 8);
    let _ = writeln!(
        out,
        "    END_IF;\n    {name} := {st}_TO_{dt}(v);\nEND_FUNCTION\n"
    );
}

fn emit_float_cast_helper(out: &mut String, is_f32: bool, dst: IntWidth) {
    let src = if is_f32 { "REAL" } else { "LREAL" };
    let dt = st_int_width(dst);
    let name = format!("SAL_{src}_TO_{dt}");
    let (lo_op, lo, hi) = match dst {
        IntWidth::Int8 => (">", "-129.0", "128.0"),
        IntWidth::Int16 => (">", "-32769.0", "32768.0"),
        IntWidth::Int32 if is_f32 => (">=", "-2147483648.0", "2147483648.0"),
        IntWidth::Int32 => (">", "-2147483649.0", "2147483648.0"),
        IntWidth::Int64 => (">=", "-9223372036854775808.0", "9223372036854775808.0"),
        IntWidth::UInt8 => (">", "-1.0", "256.0"),
        IntWidth::UInt16 => (">", "-1.0", "65536.0"),
        IntWidth::UInt32 => (">", "-1.0", "4294967296.0"),
        IntWidth::UInt64 => (">", "-1.0", "18446744073709551616.0"),
    };
    let _ = writeln!(
        out,
        "FUNCTION {name} : {dt}\nVAR_INPUT\n    v : {src};\nEND_VAR\n{ST_FAULT_PARAMS}\n    {ST_FAULT_GUARD}"
    );
    let _ = writeln!(out, "    IF NOT ((v {lo_op} {lo}) AND (v < {hi})) THEN");
    emit_fault_ret(out, &name, 3, 8);
    let _ = writeln!(
        out,
        "    END_IF;\n    {name} := TRUNC(v);\nEND_FUNCTION\n"
    );
}

pub fn emit_st_checked_helpers(out: &mut String, used: &BTreeSet<StHelper>) {
    if used.is_empty() {
        return;
    }
    for &helper in used {
        match helper {
            StHelper::Add(w) => emit_add_sub_helper(out, w, true),
            StHelper::Sub(w) => emit_add_sub_helper(out, w, false),
            StHelper::Mul(w) => emit_mul_helper(out, w),
            StHelper::Div(w) => emit_div_mod_helper(out, w, true),
            StHelper::Mod(w) => emit_div_mod_helper(out, w, false),
            StHelper::Neg(w) => emit_neg_helper(out, w),
            StHelper::IntCast(s, d) => emit_int_cast_helper(out, s, d),
            StHelper::FloatToInt { is_f32, dst } => emit_float_cast_helper(out, is_f32, dst),
        }
    }
}

pub fn emit_st_record_ctors(
    out: &mut String,
    ctors: &BTreeSet<String>,
    ctx: &EmitContext,
) -> Result<(), EmitError> {
    for rname in ctors {
        let Some(rec) = ctx.records.get(rname) else {
            continue;
        };
        let fn_name = format!("SAL_MK_{rname}");
        let rty = st_ident(rname);
        let _ = writeln!(out, "FUNCTION {fn_name} : {rty}\nVAR_INPUT");
        for f in &rec.fields {
            let ft = st_type(&f.ty, ctx)?;
            let fname = st_ident(&f.name);
            let _ = writeln!(out, "    {fname} : {ft};");
        }
        out.push_str("END_VAR\n");
        for f in &rec.fields {
            let fname = st_ident(&f.name);
            let _ = writeln!(out, "    {fn_name}.{fname} := {fname};");
        }
        out.push_str("END_FUNCTION\n\n");
    }
    Ok(())
}

pub fn collect_st_locals(
    stmts: &[Stmt],
    ctx: &EmitContext,
    locals: &mut BTreeMap<String, TypeExpr>,
    seen: &mut BTreeSet<String>,
    decls: &mut Vec<(String, String)>,
) -> Result<(), EmitError> {
    for stmt in stmts {
        match stmt {
            Stmt::Let {
                name, ty, value, ..
            } => {
                let escaped = st_register_unique(seen, name, "local")?;
                if let Some(t) = ty {
                    let _ = st_type(t, ctx)?;
                }
                let var_ty = match ty {
                    Some(t) => t.clone(),
                    None => st_infer_ty(value, None, ctx, locals)
                        .ok_or_else(|| unsupported(TARGET, format!("untyped local `{name}`")))?,
                };
                let st_ty = st_type(&var_ty, ctx)?;
                decls.push((escaped, st_ty));
                locals.insert(name.clone(), var_ty);
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_st_locals(then_body, ctx, locals, seen, decls)?;
                collect_st_locals(else_body, ctx, locals, seen, decls)?;
            }
            Stmt::While { body, .. } => collect_st_locals(body, ctx, locals, seen, decls)?,
            Stmt::ForRange { .. } => return Err(unsupported(TARGET, "`for` loops")),
            Stmt::Break(_) | Stmt::Continue(_) => {}
            Stmt::Match { arms, .. } => {
                for arm in arms {
                    if let Pattern::Variant { name, bindings } = &arm.pattern
                        && !bindings.is_empty()
                    {
                        return Err(unsupported(
                            TARGET,
                            format!("choice variant `{name}` with payload bindings"),
                        ));
                    }
                    collect_st_locals(&arm.body, ctx, locals, seen, decls)?;
                }
            }
            Stmt::Assign { .. } | Stmt::Return { .. } | Stmt::Expr { .. } => {}
        }
    }
    Ok(())
}

pub fn prepare_st_contract_locals(
    f: &FnDecl,
    ret_st: &str,
    lc: &LoweredContracts,
    ctx: &EmitContext,
    locals: &mut BTreeMap<String, TypeExpr>,
    local_decls: &mut Vec<(String, String)>,
) -> Result<(), EmitError> {
    for name in std::iter::once(&f.sig.name).chain(locals.keys()) {
        let upper = name.to_ascii_uppercase();
        if matches!(upper.as_str(), "SAL_FAULT" | "SAL_FAULT_CODE" | "SAL_RES")
            || upper.starts_with("SAL_TEMP_")
            || upper.starts_with("SAL_OLD_")
        {
            return Err(unsupported(TARGET, format!("reserved ST name `{name}`")));
        }
    }
    for (old_name, old_expr) in &lc.old_bindings {
        let old_ty = st_infer_ty(old_expr, None, ctx, locals).ok_or_else(|| {
            unsupported(TARGET, format!("untyped old(...) expression `{old_name}`"))
        })?;
        let old_st_ty = st_type(&old_ty, ctx)?;
        local_decls.push((old_name.clone(), old_st_ty));
        locals.insert(old_name.clone(), old_ty);
    }
    let is_unit = ctx.resolve_base(&f.sig.ret) == &TypeExpr::named("Unit");
    if !lc.ensures.is_empty() && !is_unit {
        local_decls.push(("SAL_RES".to_string(), ret_st.to_string()));
        locals.insert("SAL_RES".to_string(), f.sig.ret.clone());
    }
    Ok(())
}
