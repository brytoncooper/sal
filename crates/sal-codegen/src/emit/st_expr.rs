use super::super::{EmitContext, EmitError, check_call_aliasing, unsupported};
use super::st_checked::{
    ST_FAULT_ARGS, ST_FAULT_GUARD, StHelper, StModuleTracker, TARGET, st_helper_name, st_ident,
    st_int_width, st_min_lit,
};
use sal_core::ast::{BinOp, CallArg, Expr, Field, ParamMode, TypeExpr, UnaryOp};
use sal_core::numeric::IntWidth;
use std::collections::BTreeMap;
use std::fmt::Write as _;

#[path = "st_p111.rs"]
mod st_p111;

pub fn st_type(ty: &TypeExpr, ctx: &EmitContext) -> Result<String, EmitError> {
    match ctx.resolve_base(ty) {
        TypeExpr::Named(n) => match n.as_str() {
            "Int" | "Int64" => Ok("LINT".to_string()),
            "Int32" => Ok("DINT".to_string()),
            "Int16" => Ok("INT".to_string()),
            "Int8" => Ok("SINT".to_string()),
            "UInt64" => Ok("ULINT".to_string()),
            "UInt32" => Ok("UDINT".to_string()),
            "UInt16" => Ok("UINT".to_string()),
            "UInt8" => Ok("USINT".to_string()),
            "Float" | "Float64" => Ok("LREAL".to_string()),
            "Float32" => Ok("REAL".to_string()),
            "Bool" => Ok("BOOL".to_string()),
            "Decimal" => Err(unsupported(TARGET, "Decimal")),
            "Bytes" => Err(unsupported(TARGET, "Bytes")),
            "String" => Err(unsupported(TARGET, "String")),
            "Unit" => Err(unsupported(TARGET, "Unit value type")),
            other if ctx.records.contains_key(other) || ctx.choices.contains_key(other) => {
                Ok(st_ident(other))
            }
            other => Err(unsupported(TARGET, format!("type `{other}`"))),
        },
        TypeExpr::Array { elem, size } => {
            if *size == 0 {
                return Err(unsupported(TARGET, "zero-length Array"));
            }
            Ok(format!("ARRAY[0..{}] OF {}", size - 1, st_type(elem, ctx)?))
        }
        TypeExpr::Generic { name, .. } => {
            Err(unsupported(TARGET, format!("generic type `{name}`")))
        }
    }
}

pub fn st_int_of(ty: &TypeExpr, ctx: &EmitContext) -> Option<IntWidth> {
    match ctx.resolve_base(ty) {
        TypeExpr::Named(n) => IntWidth::from_type_name(n),
        _ => None,
    }
}

fn st_float_kind(ty: &TypeExpr, ctx: &EmitContext) -> Option<bool> {
    match ctx.resolve_base(ty) {
        TypeExpr::Named(n) if n == "Float32" => Some(true),
        TypeExpr::Named(n) if matches!(n.as_str(), "Float" | "Float64") => Some(false),
        _ => None,
    }
}

pub fn st_infer_ty(
    expr: &Expr,
    expected: Option<&TypeExpr>,
    ctx: &EmitContext,
    locals: &BTreeMap<String, TypeExpr>,
) -> Option<TypeExpr> {
    if expr.is_untyped_numeric()
        && let Some(exp) = expected
        && (st_int_of(exp, ctx).is_some() || st_float_kind(exp, ctx).is_some())
    {
        return Some(exp.clone());
    }
    match expr {
        Expr::Binary {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem,
            lhs,
            rhs,
            ..
        } => {
            if !lhs.is_untyped_numeric() {
                st_infer_ty(lhs, expected, ctx, locals)
            } else if !rhs.is_untyped_numeric() {
                st_infer_ty(rhs, expected, ctx, locals)
            } else {
                expected
                    .cloned()
                    .or_else(|| ctx.infer_expr_type(expr, locals))
            }
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
            ..
        } => st_infer_ty(inner, expected, ctx, locals),
        _ => ctx.infer_expr_type(expr, locals),
    }
}

pub fn st_resolve_ctor_field<'a>(
    fields: &'a [Field],
    arg: &CallArg,
    idx: usize,
) -> Result<&'a Field, EmitError> {
    match &arg.name {
        Some(n) => fields.iter().find(|f| f.name == *n),
        None => fields.get(idx),
    }
    .ok_or_else(|| unsupported(TARGET, format!("record field at index {idx}")))
}

pub(super) fn st_return_type(ty: &TypeExpr, ctx: &EmitContext) -> Result<String, EmitError> {
    if ctx.resolve_base(ty) == &TypeExpr::named("Unit") {
        Ok("BOOL".to_string())
    } else {
        st_type(ty, ctx)
    }
}

pub(super) struct StExprCtx<'a, 'm> {
    pub out: &'a mut String,
    pub pad: &'a str,
    pub ctx: &'m EmitContext,
    pub locals: &'a BTreeMap<String, TypeExpr>,
    pub trk: &'a mut StModuleTracker,
    pub temps: &'a mut Vec<String>,
}

impl StExprCtx<'_, '_> {
    fn temp(&mut self, ty: &str) -> String {
        let name = format!("SAL_TEMP_{}", self.temps.len());
        self.temps.push(ty.to_string());
        name
    }

    // A later call may edit a place read by an earlier operand. Take the value
    // at its original evaluation point before executing that call.
    fn capture_read(
        &mut self,
        value: String,
        ty: &TypeExpr,
        position: usize,
        end: usize,
    ) -> Result<String, EmitError> {
        if position == end {
            return Ok(value);
        }
        let temp = self.temp(&st_type(ty, self.ctx)?);
        self.out
            .insert_str(position, &format!("{}{temp} := {value};\n", self.pad));
        Ok(temp)
    }

    fn call(&mut self, name: &str, args: &str, ty: &str) -> String {
        let result = self.temp(ty);
        let pad = self.pad;
        let _ = writeln!(
            self.out,
            "{pad}{result} := {name}({args});\n{pad}{ST_FAULT_GUARD}"
        );
        result
    }

    fn checked_call(&mut self, helper: StHelper, args: &str, ty: &str) -> String {
        self.trk.helpers.insert(helper);
        self.call(
            &st_helper_name(helper),
            &format!("{args}, {ST_FAULT_ARGS}"),
            ty,
        )
    }

    fn emit_st_cast(&mut self, expr: &Expr, ty: &TypeExpr) -> Result<String, EmitError> {
        let (ctx, locals) = (self.ctx, self.locals);
        let _ = st_type(ty, ctx)?;
        let dst_base = ctx.resolve_base(ty);
        if let Some(dw) = st_int_of(dst_base, ctx)
            && let Some(n) = expr.integer_literal()
            && dw.in_range(n)
        {
            return Ok(if n == i128::from(i64::MIN) {
                st_min_lit(IntWidth::Int64)
            } else {
                n.to_string()
            });
        }
        let src_ty = st_infer_ty(expr, None, ctx, locals)
            .ok_or_else(|| unsupported(TARGET, format!("cast to `{ty}`")))?;
        let src_base = ctx.resolve_base(&src_ty);
        if src_base == dst_base {
            return self.emit_st_expr(expr, Some(ty));
        }
        let val = self.emit_st_expr(expr, Some(&src_ty))?;
        if let (Some(sw), Some(dw)) = (st_int_of(src_base, ctx), st_int_of(dst_base, ctx)) {
            if sw == dw {
                return Ok(val);
            }
            if IntWidth::can_widen(sw, dw) {
                return Ok(format!(
                    "{}_TO_{}({val})",
                    st_int_width(sw),
                    st_int_width(dw)
                ));
            }
            let h = StHelper::IntCast(sw, dw);
            return Ok(self.checked_call(h, &val, st_int_width(dw)));
        }
        if let (Some(sf32), Some(df32)) =
            (st_float_kind(src_base, ctx), st_float_kind(dst_base, ctx))
        {
            return match (sf32, df32) {
                (true, false) => Ok(format!("REAL_TO_LREAL({val})")),
                (false, true) => Ok(format!("LREAL_TO_REAL({val})")),
                _ => Ok(val),
            };
        }
        if let (Some(sw), Some(df32)) = (st_int_of(src_base, ctx), st_float_kind(dst_base, ctx)) {
            let dt = if df32 { "REAL" } else { "LREAL" };
            return Ok(format!("{}_TO_{dt}({val})", st_int_width(sw)));
        }
        if let (Some(sf32), Some(dw)) = (st_float_kind(src_base, ctx), st_int_of(dst_base, ctx)) {
            let h = StHelper::FloatToInt {
                is_f32: sf32,
                dst: dw,
            };
            return Ok(self.checked_call(h, &val, st_int_width(dw)));
        }
        Err(unsupported(TARGET, format!("cast to `{ty}`")))
    }

    // @sace-calls capture_read
    fn emit_st_binary(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        expected: Option<&TypeExpr>,
    ) -> Result<String, EmitError> {
        let (ctx, locals) = (self.ctx, self.locals);
        if matches!(op, BinOp::And | BinOp::Or) {
            let b = TypeExpr::named("Bool");
            let l = self.emit_st_expr(lhs, Some(&b))?;
            let rhs_start = self.out.len();
            let r = self.emit_st_expr(rhs, Some(&b))?;
            let kw = if op == BinOp::And { "AND" } else { "OR" };
            if rhs_start == self.out.len() {
                return Ok(format!("({l} {kw} {r})"));
            }
            let rhs_setup = self.out.split_off(rhs_start);
            let result = self.temp("BOOL");
            let pad = self.pad;
            let _ = writeln!(self.out, "{pad}{result} := {l};");
            let cond = if op == BinOp::And {
                result.clone()
            } else {
                format!("NOT {result}")
            };
            let _ = writeln!(self.out, "{pad}IF {cond} THEN");
            for line in rhs_setup.lines() {
                let _ = writeln!(self.out, "    {line}");
            }
            let _ = writeln!(self.out, "{pad}    {result} := {r};\n{pad}END_IF;");
            return Ok(result);
        }
        let op_ty = if !lhs.is_untyped_numeric() {
            st_infer_ty(lhs, expected, ctx, locals)
        } else if !rhs.is_untyped_numeric() {
            st_infer_ty(rhs, expected, ctx, locals)
        } else {
            expected
                .cloned()
                .or_else(|| st_infer_ty(lhs, expected, ctx, locals))
        };
        let mut l = self.emit_st_expr(lhs, op_ty.as_ref())?;
        let rhs_start = self.out.len();
        let r = self.emit_st_expr(rhs, op_ty.as_ref())?;
        if let Some(ty) = op_ty.as_ref() {
            l = self.capture_read(l, ty, rhs_start, self.out.len())?;
        }
        if matches!(
            op,
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem
        ) && let Some(w) = op_ty.as_ref().and_then(|t| st_int_of(t, ctx))
        {
            let h = match op {
                BinOp::Add => StHelper::Add(w),
                BinOp::Sub => StHelper::Sub(w),
                BinOp::Mul => StHelper::Mul(w),
                BinOp::Div => StHelper::Div(w),
                BinOp::Rem => StHelper::Mod(w),
                _ => return Err(unsupported(TARGET, format!("operator `{op}`"))),
            };
            return Ok(self.checked_call(h, &format!("{l}, {r}"), st_int_width(w)));
        }
        let op_s = match op {
            BinOp::Eq => "=",
            BinOp::Ne => "<>",
            BinOp::Rem => "MOD",
            _ => &op.to_string(),
        };
        Ok(format!("({l} {op_s} {r})"))
    }

    // @sace-calls emit_st_p111_call
    fn emit_st_call(&mut self, callee: &str, args: &[CallArg], expected: Option<&TypeExpr>) -> Result<String, EmitError> {
        let ctx = self.ctx;
        check_call_aliasing(args, TARGET)?;
        if let Some(res) = self.emit_st_p111_call(callee, args, expected) {
            return res;
        }
        if let Some(rec) = ctx.records.get(callee) {
            self.trk.ctors.insert(callee.to_string());
            let mut ordered = vec![String::new(); rec.fields.len()];
            let mut values = Vec::new();
            for (idx, a) in args.iter().enumerate() {
                let field = st_resolve_ctor_field(&rec.fields, a, idx)?;
                let pos = rec
                    .fields
                    .iter()
                    .position(|f| f.name == field.name)
                    .ok_or_else(|| unsupported(TARGET, format!("record field `{}`", field.name)))?;
                let value = self.emit_st_expr(&a.expr, Some(&field.ty))?;
                values.push((pos, value, &field.ty, self.out.len()));
            }
            let end = self.out.len();
            for (pos, value, ty, position) in values.into_iter().rev() {
                ordered[pos] = self.capture_read(value, ty, position, end)?;
            }
            return Ok(format!("SAL_MK_{callee}({})", ordered.join(", ")));
        }
        let Some(sig) = ctx.functions.get(callee) else {
            return Err(unsupported(TARGET, format!("call to `{callee}`")));
        };
        let mut inputs = Vec::new();
        let mut edits = Vec::new();
        for (param, arg) in sig.params.iter().zip(args) {
            let rendered = self.emit_st_expr(&arg.expr, Some(&param.ty))?;
            if param.mode == ParamMode::Edit {
                edits.push(rendered);
            } else {
                inputs.push((rendered, &param.ty, self.out.len()));
            }
        }
        let end = self.out.len();
        let mut rendered = inputs
            .into_iter()
            .rev()
            .map(|(value, ty, pos)| self.capture_read(value, ty, pos, end))
            .collect::<Result<Vec<_>, _>>()?;
        rendered.reverse();
        rendered.extend(edits);
        rendered.push(ST_FAULT_ARGS.to_string());
        let ret = st_return_type(&sig.ret, ctx)?;
        Ok(self.call(&st_ident(callee), &rendered.join(", "), &ret))
    }

    // @sace-calls emit_st_call
    // @sace-calls emit_st_array_lit
    // @sace-calls emit_st_bit_not
    // @sace-calls emit_st_bitwise
    pub(super) fn emit_st_expr(
        &mut self,
        expr: &Expr,
        expected: Option<&TypeExpr>,
    ) -> Result<String, EmitError> {
        let (ctx, locals) = (self.ctx, self.locals);
        match expr {
            Expr::IntLit(n, _) => {
                if !(i128::from(i64::MIN)..=i128::from(u64::MAX)).contains(n) {
                    return Err(unsupported(
                        TARGET,
                        format!("integer literal `{n}` out of 64-bit range"),
                    ));
                }
                Ok(n.to_string())
            }
            Expr::FloatLit(v, raw, _) => {
                if !v.is_finite() {
                    return Err(unsupported(TARGET, "non-finite float literal"));
                }
                Ok(raw.clone())
            }
            Expr::BoolLit(b, _) => Ok(if *b { "TRUE" } else { "FALSE" }.to_string()),
            Expr::StrLit(_, _) => Err(unsupported(TARGET, "String literal")),
            Expr::Var(v, _) => Ok(st_ident(v)),
            Expr::UnitWrap { expr, unit, .. } => {
                let base = ctx
                    .units
                    .get(unit)
                    .ok_or_else(|| unsupported(TARGET, format!("unknown unit `{unit}`")))?;
                let _ = st_type(base, ctx)?;
                self.emit_st_expr(expr, Some(base))
            }
            Expr::Old { .. } => Err(unsupported(TARGET, "old(...)")),
            Expr::Try { .. } => Err(unsupported(TARGET, "try (?)")),
            Expr::If { .. } | Expr::Match { .. } => Err(unsupported(TARGET, "if/match expressions")),
            Expr::ArrayLit { .. } => self.emit_st_array_lit(expr, expected),
            Expr::Cast { expr, ty, .. } => self.emit_st_cast(expr, ty),
            Expr::Unary {
                op: UnaryOp::Neg,
                expr: inner,
                ..
            } => {
                if let Expr::IntLit(n, _) = inner.as_ref() {
                    let neg = n
                        .checked_neg()
                        .ok_or_else(|| unsupported(TARGET, format!("integer literal `-{n}`")))?;
                    return Ok(if neg == i128::from(i64::MIN) {
                        st_min_lit(IntWidth::Int64)
                    } else {
                        neg.to_string()
                    });
                }
                let ty = st_infer_ty(inner, expected, ctx, locals);
                let val = self.emit_st_expr(inner, ty.as_ref())?;
                if let Some(w) = ty.as_ref().and_then(|t| st_int_of(t, ctx))
                    && w.is_signed()
                {
                    let h = StHelper::Neg(w);
                    return Ok(self.checked_call(h, &val, st_int_width(w)));
                }
                Ok(format!("-({val})"))
            }
            Expr::Unary { op: UnaryOp::BitNot, expr: inner, .. } => self.emit_st_bit_not(inner, expected),
            Expr::Unary {
                op: UnaryOp::Not,
                expr: inner,
                ..
            } => {
                let b = TypeExpr::named("Bool");
                Ok(format!("NOT ({})", self.emit_st_expr(inner, Some(&b))?))
            }
            Expr::Binary { op, lhs, rhs, .. } if op.is_bitwise() => self.emit_st_bitwise(*op, lhs, rhs, expected),
            Expr::Binary { op, lhs, rhs, .. } => self.emit_st_binary(*op, lhs, rhs, expected),
            Expr::FieldAccess { base, field, .. } => Ok(format!(
                "{}.{}",
                self.emit_st_expr(base, None)?,
                st_ident(field)
            )),
            Expr::Call { callee, args, .. } => self.emit_st_call(callee, args, expected),
            Expr::MethodCall { method, .. } => {
                Err(unsupported(TARGET, format!("method call `.{method}(...)`")))
            }
        }
    }
}
