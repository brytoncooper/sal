//! Phase 1.1.1 Structured Text lowering: `AND` / `OR` / `XOR` / `NOT` and checked `SHL` /
//! `SHR` / `ROL` / `ROR` (on the same-width ANY_BIT type, so results are exact two's
//! complement), array literals, bounds-checked `arrayGet` / `arraySet` and `assert` /
//! `assertEq`. Checks are `FUNCTION`s that raise `SAL_FAULT` (shift 1, bounds 5, assert 6).

use super::super::st_checked::{ST_FAULT_ARGS, ST_FAULT_GUARD, TARGET, st_int_width};
use super::{StExprCtx, st_int_of, st_type};
use crate::emit::p111_walk::is_loose;
use crate::emit::{EmitContext, EmitError, unsupported};
use sal_core::ast::{BinOp, CallArg, Expr, TypeExpr};
use sal_core::numeric::IntWidth;
use std::fmt::Write as _;

/// The ANY_BIT type with the same width as `w`.
const fn st_bits_of(w: IntWidth) -> &'static str {
    match w.bit_width() {
        8 => "BYTE",
        16 => "WORD",
        32 => "DWORD",
        _ => "LWORD",
    }
}

/// `FUNCTION name : ret` with `inputs`, the shared fault `VAR_IN_OUT`s and `body` lines.
fn st_p111_function(name: &str, ret: &str, inputs: &[(&str, &str)], body: &str) -> String {
    let mut text = format!("FUNCTION {name} : {ret}\nVAR_INPUT\n");
    for (input, ty) in inputs {
        let _ = writeln!(text, "    {input} : {ty};");
    }
    let _ = write!(
        text,
        "END_VAR\nVAR_IN_OUT\n    SAL_FAULT : BOOL;\n    SAL_FAULT_CODE : DINT;\nEND_VAR\n    {ST_FAULT_GUARD}\n{body}END_FUNCTION\n\n"
    );
    text
}

/// Fault-raising `IF` that returns `zero` from `name` when `cond` holds.
fn st_p111_fail(name: &str, cond: &str, code: u8, zero: &str) -> String {
    format!(
        "    IF {cond} THEN\n        SAL_FAULT := TRUE;\n        SAL_FAULT_CODE := {code};\n        {name} := {zero};\n        RETURN;\n    END_IF;\n"
    )
}

/// `T_TO_B(x)` / `B_TO_T(x)` between an integer type and its ANY_BIT twin.
fn st_to_bits(w: IntWidth, value: &str) -> String {
    format!("{}_TO_{}({value})", st_int_width(w), st_bits_of(w))
}

fn st_from_bits(w: IntWidth, value: &str) -> String {
    format!("{}_TO_{}({value})", st_bits_of(w), st_int_width(w))
}

/// Source of the checked `op` (`SHL` / `SHR` / `ROL` / `ROR`) helper for a `w` value shifted
/// by a `cw` count: the count must satisfy `0 <= n < bits`; signed `SHR` is arithmetic.
// @sace-calls st_p111_function
// @sace-calls st_p111_fail
// @sace-calls st_to_bits
// @sace-calls st_from_bits
fn st_shift_helper(op: &str, w: IntWidth, cw: IntWidth) -> (String, String) {
    let (ty, cty, bits) = (st_int_width(w), st_int_width(cw), w.bit_width());
    let name = format!("SAL_{op}_{ty}_{cty}");
    let range = if cw.is_signed() { format!("n < 0 OR n >= {bits}") } else { format!("n >= {bits}") };
    let mut body = st_p111_fail(&name, &range, 1, "0");
    let shifted = |v: &str| st_from_bits(w, &format!("{op}({}, n)", st_to_bits(w, v)));
    match op {
        "SHR" if w.is_signed() => {
            let neg = st_from_bits(w, &format!("NOT SHR(NOT {}, n)", st_to_bits(w, "a")));
            let _ = writeln!(body, "    IF a < 0 THEN\n        {name} := {neg};\n    ELSE\n        {name} := {};\n    END_IF;", shifted("a"));
        }
        "ROL" | "ROR" => {
            let _ = writeln!(body, "    IF n = 0 THEN\n        {name} := a;\n    ELSE\n        {name} := {};\n    END_IF;", shifted("a"));
        }
        _ => {
            let _ = writeln!(body, "    {name} := {};", shifted("a"));
        }
    }
    let text = st_p111_function(&name, ty, &[("a", ty), ("n", cty)], &body);
    (name, text)
}

/// Integer width of `ty`, or an unsupported error naming `what`.
fn st_require_int(ty: &TypeExpr, ctx: &EmitContext, what: &str) -> Result<IntWidth, EmitError> {
    st_int_of(ty, ctx).ok_or_else(|| unsupported(TARGET, format!("{what} on `{ty}`")))
}

impl StExprCtx<'_, '_> {
    /// Emits `items` left to right, capturing earlier values a later operand's setup could change.
    fn st_operands(&mut self, items: &[(&Expr, &TypeExpr)]) -> Result<Vec<String>, EmitError> {
        let mut values = Vec::with_capacity(items.len());
        for &(expr, ty) in items {
            let value = self.emit_st_expr(expr, Some(ty))?;
            values.push((value, ty, self.out.len()));
        }
        let end = self.out.len();
        let mut rendered = values
            .into_iter()
            .rev()
            .map(|(value, ty, position)| self.capture_read(value, ty, position, end))
            .collect::<Result<Vec<_>, _>>()?;
        rendered.reverse();
        Ok(rendered)
    }

    /// Calls helper `name` (registering its `text`) with `args`, guarding on `SAL_FAULT`.
    fn st_p111_call(&mut self, (name, text): (String, String), args: &str, ret: &str) -> String {
        self.trk.p111.insert(text);
        self.call(&name, &format!("{args}, {ST_FAULT_ARGS}"), ret)
    }

    /// `& | ^` through the ANY_BIT twin; `<< >>` through the checked shift helpers.
    // @sace-calls st_operands
    // @sace-calls st_require_int
    // @sace-calls st_shift_helper
    // @sace-calls st_p111_call
    pub(super) fn emit_st_bitwise(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr, expected: Option<&TypeExpr>) -> Result<String, EmitError> {
        let ctx = self.ctx;
        let ty = ctx.binary_operand_type(op, lhs, rhs, expected, self.locals).unwrap_or_else(|| TypeExpr::named("Int"));
        let w = st_require_int(&ty, ctx, "bitwise operator")?;
        let shift = matches!(op, BinOp::Shl | BinOp::Shr);
        let count_ty = if shift { ctx.typed_or(rhs, &ty, self.locals) } else { ty.clone() };
        let cw = st_require_int(&count_ty, ctx, "shift count")?;
        let values = self.st_operands(&[(lhs, &ty), (rhs, &count_ty)])?;
        let [l, r] = <[String; 2]>::try_from(values).map_err(|_| unsupported(TARGET, "bitwise operands"))?;
        let word = match op {
            BinOp::BitAnd => "AND",
            BinOp::BitOr => "OR",
            BinOp::BitXor => "XOR",
            _ => {
                let helper = st_shift_helper(if op == BinOp::Shl { "SHL" } else { "SHR" }, w, cw);
                return Ok(self.st_p111_call(helper, &format!("{l}, {r}"), st_int_width(w)));
            }
        };
        Ok(st_from_bits(w, &format!("{} {word} {}", st_to_bits(w, &l), st_to_bits(w, &r))))
    }

    /// `~x` as `NOT` on the ANY_BIT twin.
    // @sace-calls st_require_int
    pub(super) fn emit_st_bit_not(&mut self, inner: &Expr, expected: Option<&TypeExpr>) -> Result<String, EmitError> {
        let fallback = expected.cloned().unwrap_or_else(|| TypeExpr::named("Int"));
        let ty = self.ctx.typed_or(inner, &fallback, self.locals);
        let w = st_require_int(&ty, self.ctx, "bitwise `~`")?;
        let value = self.emit_st_expr(inner, Some(&ty))?;
        Ok(st_from_bits(w, &format!("NOT {}", st_to_bits(w, &value))))
    }

    /// An array literal fills a fresh temporary element by element (ST has no array
    /// expressions outside initialisers) and evaluates to that temporary.
    // @sace-calls st_operands
    pub(super) fn emit_st_array_lit(&mut self, lit: &Expr, expected: Option<&TypeExpr>) -> Result<String, EmitError> {
        let Expr::ArrayLit { elements, .. } = lit else { return Err(unsupported(TARGET, "array literal")) };
        let ctx = self.ctx;
        let ty = expected
            .filter(|t| ctx.array_parts(t).is_some())
            .cloned()
            .or_else(|| ctx.infer_expr_type(lit, self.locals))
            .ok_or_else(|| unsupported(TARGET, "untyped array literal"))?;
        let (elem, size) = ctx.array_parts(&ty).ok_or_else(|| unsupported(TARGET, "array literal type"))?;
        if size != elements.len() {
            return Err(unsupported(TARGET, format!("array literal of {} elements for `{ty}`", elements.len())));
        }
        let items: Vec<(&Expr, &TypeExpr)> = elements.iter().map(|e| (e, &elem)).collect();
        let values = self.st_operands(&items)?;
        let temp = self.temp(&st_type(&ty, ctx)?);
        for (index, value) in values.iter().enumerate() {
            let _ = writeln!(self.out, "{}{temp}[{index}] := {value};", self.pad);
        }
        Ok(temp)
    }

    /// `arrayGet(a, i)` reads `a[i]`; `arraySet(edit a, i, v)` writes the assignment and
    /// yields nothing. Non-constant indices go through `SAL_IDX_<T>` (fault code 5).
    // @sace-calls st_operands
    // @sace-calls st_require_int
    // @sace-calls st_p111_function
    // @sace-calls st_p111_fail
    // @sace-calls st_p111_call
    fn st_array_access(&mut self, arr: &Expr, index: &Expr, value: Option<&Expr>) -> Result<String, EmitError> {
        let ctx = self.ctx;
        let arr_ty = ctx.infer_expr_type(arr, self.locals).ok_or_else(|| unsupported(TARGET, "array access on unknown type"))?;
        let (elem, size) = ctx.array_parts(&arr_ty).ok_or_else(|| unsupported(TARGET, "array access on non-Array"))?;
        let index_ty = ctx.typed_or(index, &TypeExpr::named("Int"), self.locals);
        let w = st_require_int(&index_ty, ctx, "array index")?;
        let base = self.emit_st_expr(arr, None)?;
        let position = self.out.len();
        let raw = self.st_operands(&[(index, &index_ty)])?.into_iter().next().unwrap_or_default();
        let base = if value.is_none() { self.capture_read(base, &arr_ty, position, self.out.len())? } else { base };
        let slot = match index {
            Expr::IntLit(i, _) if (0..size as i128).contains(i) => raw,
            _ => {
                // `n` is a LINT so any array length fits, whatever the index width.
                let ty = st_int_width(w);
                let name = format!("SAL_IDX_{ty}");
                let wide = if ty == "LINT" { "i".to_string() } else { format!("{ty}_TO_LINT(i)") };
                let range = match ty {
                    "ULINT" => "i >= LINT_TO_ULINT(n)".to_string(),
                    _ if w.is_signed() => format!("i < 0 OR {wide} >= n"),
                    _ => format!("{wide} >= n"),
                };
                let convert = if ty == "DINT" { "i".to_string() } else { format!("{ty}_TO_DINT(i)") };
                let body = format!("{}    {name} := {convert};\n", st_p111_fail(&name, &range, 5, "0"));
                let text = st_p111_function(&name, "DINT", &[("i", ty), ("n", "LINT")], &body);
                self.st_p111_call((name, text), &format!("{raw}, {size}"), "DINT")
            }
        };
        // Index, bounds check (above), then value: the check runs before the value's effects.
        match value {
            Some(v) => {
                let v = self.emit_st_expr(v, Some(&elem))?;
                let _ = writeln!(self.out, "{}{base}[{slot}] := {v};", self.pad);
                Ok(String::new())
            }
            None => Ok(format!("{base}[{slot}]")),
        }
    }

    /// `rotateLeft` / `rotateRight`, `arrayGet` / `arraySet` / `arrayLength` and `assert` /
    /// `assertEq`; `None` for any other callee.
    // @sace-calls st_array_access
    // @sace-calls st_operands
    // @sace-calls st_require_int
    // @sace-calls st_shift_helper
    // @sace-calls st_p111_call
    // @sace-calls st_p111_function
    // @sace-calls st_p111_fail
    // @sace-calls rotate_type
    pub(super) fn emit_st_p111_call(&mut self, callee: &str, args: &[CallArg], expected: Option<&TypeExpr>) -> Option<Result<String, EmitError>> {
        let int = TypeExpr::named("Int");
        let ctx = self.ctx;
        let run = || -> Result<String, EmitError> {
            match (callee, args) {
                ("rotateLeft" | "rotateRight", [value, count]) => {
                    let ty = ctx.rotate_type(&value.expr, expected, self.locals);
                    let count_ty = ctx.typed_or(&count.expr, &ty, self.locals);
                    let (w, cw) = (st_require_int(&ty, ctx, callee)?, st_require_int(&count_ty, ctx, "rotate count")?);
                    let values = self.st_operands(&[(&value.expr, &ty), (&count.expr, &count_ty)])?;
                    let helper = st_shift_helper(if callee == "rotateLeft" { "ROL" } else { "ROR" }, w, cw);
                    Ok(self.st_p111_call(helper, &values.join(", "), st_int_width(w)))
                }
                ("arrayLength", [arr]) => {
                    let ty = ctx.infer_expr_type(&arr.expr, self.locals);
                    let (_, size) = ty.as_ref().and_then(|t| ctx.array_parts(t)).ok_or_else(|| unsupported(TARGET, "arrayLength on non-Array"))?;
                    if arr.expr.place_path().is_none() {
                        // Effects (calls, checks) land as statements; the value itself is unused.
                        let _ = self.emit_st_expr(&arr.expr, ty.as_ref())?;
                    }
                    Ok(size.to_string())
                }
                ("arrayGet", [arr, index]) => self.st_array_access(&arr.expr, &index.expr, None),
                ("arraySet", [arr, index, value]) => self.st_array_access(&arr.expr, &index.expr, Some(&value.expr)),
                ("assert" | "assertEq", [first, rest @ ..]) => {
                    let cond = match rest {
                        [second] => {
                            let typed = if is_loose(&first.expr) { &second.expr } else { &first.expr };
                            let ty = ctx.typed_or(typed, &int, self.locals);
                            if ctx.array_parts(&ty).is_some() || ctx.is_record_type(&ty) {
                                return Err(unsupported(TARGET, "assertEq on non-scalar values"));
                            }
                            let values = self.st_operands(&[(&first.expr, &ty), (&second.expr, &ty)])?;
                            format!("({})", values.join(" = "))
                        }
                        [] => self.emit_st_expr(&first.expr, Some(&TypeExpr::named("Bool")))?,
                        _ => return Err(unsupported(TARGET, "assert arguments")),
                    };
                    let name = "SAL_ASSERT".to_string();
                    let body = format!("{}    SAL_ASSERT := TRUE;\n", st_p111_fail(&name, "NOT c", 6, "FALSE"));
                    let text = st_p111_function(&name, "BOOL", &[("c", "BOOL")], &body);
                    Ok(self.st_p111_call((name, text), &cond, "BOOL"))
                }
                _ => Err(unsupported(TARGET, format!("call to `{callee}` with {} arguments", args.len()))),
            }
        };
        matches!(callee, "rotateLeft" | "rotateRight" | "arrayGet" | "arraySet" | "arrayLength" | "assert" | "assertEq").then(run)
    }
}
