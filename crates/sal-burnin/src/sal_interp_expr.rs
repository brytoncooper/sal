use super::{Bindings, Exit, Flow, Frame, Interpreter, boolean};
use crate::sal_interp::ops::{
    cast, decimal_builtin, float_literal, int_literal, make_int, negate, numeric,
    type_name, type_of,
};
use crate::sal_interp::{SalFault, Value, runtime};
use sal_core::ast::{CallArg, FnSig};
use sal_core::checker::builtin_fn_sig;
use sal_core::{BinOp, Expr, Field, Item, ParamMode, TypeExpr, UnaryOp};

impl<'a> Interpreter<'a> {
    pub(super) fn expr(&mut self, frame: &mut Frame, expr: &Expr, hint: Option<&TypeExpr>) -> Flow {
        // @sace-calls get
        // @sace-calls step
        // @sace-calls unit_base
        // @sace-calls cast
        // @sace-calls float_literal
        // @sace-calls int_literal
        // @sace-calls make_int
        // @sace-calls negate
        // @sace-calls base_type
        // @sace-calls binary
        // @sace-calls call
        self.step()?;
        Ok(match expr {
            Expr::IntLit(n, _) => int_literal(*n, hint),
            Expr::FloatLit(n, raw, _) => float_literal(*n, raw, hint),
            Expr::BoolLit(v, _) => Ok(Value::Bool(*v)),
            Expr::StrLit(v, _) => Ok(Value::String(v.clone())),
            Expr::Var(name, _) => match frame.get(name) {
                Ok(value) => Ok(value.clone()),
                Err(_) if name == "Unit" => Ok(Value::Unit),
                Err(_) => return self.call(frame, name, &[]),
            },
            Expr::UnitWrap { expr, unit, .. } => {
                let base = self.unit_base(unit);
                return self.expr(frame, expr, base);
            }
            Expr::Cast { expr, ty, .. } => {
                let target = self.base_type(ty).clone();
                let hint = match expr.as_ref() {
                    Expr::FloatLit(..) if matches!(type_name(&target), "Decimal" | "Float32") => {
                        Some(&target)
                    }
                    Expr::Unary {
                        op: UnaryOp::Neg,
                        expr,
                        ..
                    } if matches!(type_name(&target), "Decimal" | "Float32")
                        && matches!(expr.as_ref(), Expr::FloatLit(..)) =>
                    {
                        Some(&target)
                    }
                    _ => None,
                };
                if let Some(n) = expr.integer_literal()
                    && sal_core::IntWidth::from_type_name(type_name(&target)).is_some()
                {
                    return Ok(make_int(n, type_name(&target)).ok_or(SalFault::CastOverflow)?);
                }
                cast(self.expr(frame, expr, hint)?, &target)
            }
            Expr::Unary {
                op: UnaryOp::Neg,
                expr,
                ..
            } => {
                if let Expr::IntLit(n, _) = expr.as_ref() {
                    self.step()?;
                    return Ok(int_literal(
                        n.checked_neg().ok_or(SalFault::Overflow)?,
                        hint,
                    )?);
                }
                negate(self.expr(frame, expr, hint)?)
            }
            Expr::Unary {
                op: UnaryOp::Not,
                expr,
                ..
            } => Ok(Value::Bool(!boolean(self.expr(frame, expr, None)?)?)),
            Expr::Binary { op, lhs, rhs, .. } => return self.binary(frame, *op, lhs, rhs, hint),
            Expr::FieldAccess { base, field, .. } => match self.expr(frame, base, None)? {
                Value::Record(_, mut fields) => fields
                    .remove(field)
                    .ok_or_else(|| runtime(format!("unknown field {field}"))),
                _ => Err(runtime("field access requires a record")),
            },
            Expr::Call { callee, args, .. } => return self.call(frame, callee, args),
            Expr::Old { expr: inner, .. } => {
                let key = std::ptr::from_ref(expr).addr();
                if let Some(val) = frame.old_snapshots.get(&key) {
                    return Ok(val.clone());
                }
                return self.expr(
                    &mut Frame {
                        scopes: vec![frame.old.clone()],
                        ..Frame::default()
                    },
                    inner,
                    hint,
                );
            }
            Expr::Try { expr, .. } => return try_value(self.expr(frame, expr, None)?),
            Expr::MethodCall { .. } => Err(runtime("unbound host method")),
        }?)
    }
    fn unit_base(&self, name: &str) -> Option<&'a TypeExpr> {
        self.module.items.iter().find_map(|item| match item {
            Item::Unit(unit) if unit.name == name => Some(&unit.base),
            _ => None,
        })
    }
    fn base_type<'t>(&'t self, ty: &'t TypeExpr) -> &'t TypeExpr {
        self.unit_base(type_name(ty)).unwrap_or(ty)
    }
    fn binary(
        &mut self,
        frame: &mut Frame,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        hint: Option<&TypeExpr>,
    ) -> Flow {
        // @sace-calls numeric
        // @sace-calls type_of
        if matches!(op, BinOp::And | BinOp::Or) {
            let left = boolean(self.expr(frame, lhs, None)?)?;
            if left == (op == BinOp::Or) {
                return Ok(Value::Bool(left));
            }
            return self.expr(frame, rhs, None);
        }
        let hint = hint.filter(|_| {
            matches!(
                op,
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem
            )
        });
        if hint.is_none() && lhs.is_untyped_numeric() && !rhs.is_untyped_numeric() {
            let right = self.expr(frame, rhs, None)?;
            let left = self.expr(frame, lhs, type_of(&right).as_ref())?;
            return Ok(numeric(op, &left, &right)?);
        }
        let left = self.expr(frame, lhs, hint)?;
        let right = self.expr(frame, rhs, type_of(&left).as_ref())?;
        Ok(numeric(op, &left, &right)?)
    }
    fn call(&mut self, frame: &mut Frame, name: &str, args: &[CallArg]) -> Flow {
        // @sace-calls arguments
        // @sace-calls builtin
        // @sace-calls fields
        // @sace-calls invoke
        for item in &self.module.items {
            match item {
                Item::Record(record) if record.name == name => {
                    return self
                        .fields(frame, &record.fields, args)
                        .map(|fields| Value::Record(name.into(), fields));
                }
                Item::Choice(choice) => {
                    if let Some(variant) = choice.variants.iter().find(|v| v.name == name) {
                        let mut fields = self.fields(frame, &variant.fields, args)?;
                        let payload = variant
                            .fields
                            .iter()
                            .filter_map(|f| fields.remove(&f.name))
                            .collect();
                        return Ok(Value::Choice(choice.name.clone(), name.into(), payload));
                    }
                }
                Item::Fn(f) if f.sig.name == name => {
                    let values = self.arguments(frame, &f.sig, args)?;
                    let (value, params) = self.invoke(f, values)?;
                    for (arg, param) in args.iter().zip(&f.sig.params) {
                        if param.mode == ParamMode::Edit {
                            *frame.place(&arg.expr)? = params
                                .get(&param.name)
                                .ok_or_else(|| runtime("missing edit parameter"))?
                                .clone();
                        }
                    }
                    return Ok(value);
                }
                Item::ExternFn(sig) if sig.name == name => {
                    let values = self.arguments(frame, sig, args)?;
                    return self.builtin(name, &values);
                }
                _ => {}
            }
        }
        let values = if let Some(sig) = builtin_fn_sig(name) {
            self.arguments(frame, &sig, args)?
        } else {
            args.iter()
                .map(|arg| self.expr(frame, &arg.expr, None))
                .collect::<Flow<Vec<_>>>()?
        };
        self.builtin(name, &values)
    }

    // @sace-calls expr
    fn arguments(&mut self, frame: &mut Frame, sig: &FnSig, args: &[CallArg]) -> Flow<Vec<Value>> {
        args.iter()
            .zip(&sig.params)
            .map(|(arg, param)| {
                if param.mode == ParamMode::Take
                    && matches!(arg.expr, Expr::Var(..) | Expr::FieldAccess { .. })
                {
                    self.step()?;
                    return Ok(std::mem::replace(frame.place(&arg.expr)?, Value::Unit));
                }
                self.expr(frame, &arg.expr, Some(&param.ty))
            })
            .collect()
    }

    fn builtin(&mut self, name: &str, args: &[Value]) -> Flow {
        // @sace-calls decimal_builtin
        // @sace-calls heap_call
        let abi_args;
        let args = if name.starts_with("pool")
            || args
                .iter()
                .all(|arg| !matches!(arg, Value::PoolHandle { .. }))
        {
            args
        } else {
            abi_args = args
                .iter()
                .map(|arg| match arg {
                    Value::PoolHandle { .. } => Value::Int(arg.as_i64().unwrap_or(-1)),
                    value => value.clone(),
                })
                .collect::<Vec<_>>();
            &abi_args
        };
        Ok(match (name, args) {
            ("arrayLength", [Value::List(values)]) => {
                Ok(Value::Int(i64::try_from(values.len()).unwrap_or(i64::MAX)))
            }
            ("arrayGet", [Value::List(values), Value::Int(index)]) => usize::try_from(*index)
                .ok()
                .and_then(|i| values.get(i))
                .cloned()
                .ok_or(SalFault::Bounds),
            (name, _) if name.starts_with("decimal") => decimal_builtin(name, args),
            _ => self.heap.heap_call(name, args),
        }?)
    }
    fn fields(&mut self, frame: &mut Frame, fields: &[Field], args: &[CallArg]) -> Flow<Bindings> {
        args.iter()
            .enumerate()
            .map(|(i, arg)| {
                let field = match &arg.name {
                    Some(name) => fields.iter().find(|field| field.name == *name),
                    None => fields.get(i),
                }
                .ok_or_else(|| runtime("unknown constructor field"))?;
                Ok((
                    field.name.clone(),
                    self.expr(frame, &arg.expr, Some(&field.ty))?,
                ))
            })
            .collect()
    }
}

fn try_value(value: Value) -> Flow {
    match value {
        Value::Choice(ref name, ref variant, ref payload) => {
            match (name.as_str(), variant.as_str(), payload.as_slice()) {
                ("Result", "Ok", [inner]) | ("Option", "Some", [inner]) => Ok(inner.clone()),
                ("Result", "Err", [_]) | ("Option", "None", []) => Err(Exit::Return(value)),
                _ => Err(runtime("expected a valid Result or Option").into()),
            }
        }
        _ => Err(runtime("expected Result or Option").into()),
    }
}
