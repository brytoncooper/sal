use super::{Bindings, Exit, Flow, Frame, Interpreter, boolean, pattern};
use crate::sal_interp::ops::{
    bit_not, bitwise, cast, decimal_builtin, float_literal, int_literal, make_int, negate,
    numeric, rotate, type_name, type_of,
};
use crate::sal_interp::{SalFault, Value, runtime};
use sal_core::ast::{CallArg, FnSig};
use sal_core::checker::builtin_fn_sig;
use sal_core::{BinOp, Expr, Field, Item, MatchArm, ParamMode, Stmt, TypeExpr, UnaryOp};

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
        // @sace-calls bit_not
        // @sace-calls branch_value
        // @sace-calls match_value
        self.step()?;
        Ok(match expr {
            Expr::IntLit(n, _) => int_literal(*n, hint),
            Expr::FloatLit(n, raw, _) => float_literal(*n, raw, hint),
            Expr::BoolLit(v, _) => Ok(Value::Bool(*v)),
            Expr::StrLit(v, _) => Ok(Value::String(v.clone())),
            Expr::Var(name, _) => match frame.get(name) {
                Ok(value) => Ok(value.clone()),
                Err(_) if name == "Unit" => Ok(Value::Unit),
                Err(_) => return self.call(frame, name, &[], hint),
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
            Expr::Unary {
                op: UnaryOp::BitNot,
                expr,
                ..
            } => bit_not(self.expr(frame, expr, hint)?),
            Expr::Binary { op, lhs, rhs, .. } => return self.binary(frame, *op, lhs, rhs, hint),
            Expr::FieldAccess { base, field, .. } => match self.expr(frame, base, None)? {
                Value::Record(_, mut fields) => fields
                    .remove(field)
                    .ok_or_else(|| runtime(format!("unknown field {field}"))),
                _ => Err(runtime("field access requires a record")),
            },
            Expr::Call { callee, args, .. } => return self.call(frame, callee, args, hint),
            Expr::Old { expr: inner, .. } => {
                let key = std::ptr::from_ref(expr).addr();
                // A snapshot that faulted at entry only faults once its branch is reached.
                if let Some(val) = frame.old_snapshots.get(&key) {
                    return val.clone().map_err(Exit::from);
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
            Expr::If { cond, then_body, else_body, .. } => {
                let branch = if boolean(self.expr(frame, cond, None)?)? { then_body } else { else_body };
                return self.branch_value(frame, branch, Bindings::new(), hint);
            }
            Expr::Match { scrutinee, arms, .. } => return self.match_value(frame, scrutinee, arms, hint),
            // @sace-calls array_lit
            Expr::ArrayLit { elements, .. } => return self.array_lit(frame, elements, hint),
            Expr::MethodCall { .. } => Err(runtime("unbound host method")),
        }?)
    }
    /// Without an expected array type, element 0 types the rest (as in the checker).
    fn array_lit(&mut self, frame: &mut Frame, elements: &[Expr], hint: Option<&TypeExpr>) -> Flow {
        let mut elem = match hint {
            Some(TypeExpr::Array { elem, .. }) => Some(elem.as_ref().clone()),
            _ => None,
        };
        let mut values = Vec::with_capacity(elements.len());
        for element in elements {
            let value = self.expr(frame, element, elem.as_ref())?;
            if elem.is_none() {
                elem = type_of(&value);
            }
            values.push(value);
        }
        Ok(Value::List(values))
    }
    fn match_value(
        &mut self,
        frame: &mut Frame,
        scrutinee: &Expr,
        arms: &[MatchArm],
        hint: Option<&TypeExpr>,
    ) -> Flow {
        let value = self.expr(frame, scrutinee, None)?;
        let (arm, bindings) = arms
            .iter()
            .find_map(|arm| pattern(&arm.pattern, &value).map(|bindings| (arm, bindings)))
            .ok_or_else(|| runtime("nonexhaustive match"))?;
        self.branch_value(frame, &arm.body, bindings, hint)
    }
    /// Runs one branch of an `if`/`match` expression in its own scope; a `return`
    /// inside it unwinds through the enclosing expression as `Exit::Return`.
    fn branch_value(
        &mut self,
        frame: &mut Frame,
        body: &[Stmt],
        bindings: Bindings,
        hint: Option<&TypeExpr>,
    ) -> Flow {
        let ret = frame.ret.clone().unwrap_or_else(TypeExpr::unit);
        let (tail, init) = body.split_last().ok_or_else(|| runtime("empty branch"))?;
        frame.scopes.push(bindings);
        let result = match self.statements(frame, init, &ret) {
            Ok(Some(value)) => Err(Exit::Return(value)),
            Ok(None) => match tail {
                Stmt::Expr { expr, .. } => self.expr(frame, expr, hint),
                _ => match self.statements(frame, std::slice::from_ref(tail), &ret) {
                    Ok(Some(value)) => Err(Exit::Return(value)),
                    Ok(None) => Err(runtime("branch produced no value").into()),
                    Err(exit) => Err(exit),
                },
            },
            Err(exit) => Err(exit),
        };
        frame.scopes.pop();
        result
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
        // @sace-calls bitwise
        if matches!(op, BinOp::And | BinOp::Or) {
            let left = boolean(self.expr(frame, lhs, None)?)?;
            if left == (op == BinOp::Or) {
                return Ok(Value::Bool(left));
            }
            return self.expr(frame, rhs, None);
        }
        let hint = hint.filter(|_| {
            op.is_bitwise()
                || matches!(
                    op,
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem
                )
        });
        // @sace-calls takes_sibling_type
        let (left, right) =
            if hint.is_none() && takes_sibling_type(lhs) && !takes_sibling_type(rhs) {
                let right = self.expr(frame, rhs, None)?;
                (self.expr(frame, lhs, type_of(&right).as_ref())?, right)
            } else {
                let left = self.expr(frame, lhs, hint)?;
                let right = self.expr(frame, rhs, type_of(&left).as_ref())?;
                (left, right)
            };
        // @sace-calls values_equal
        if matches!(op, BinOp::Eq | BinOp::Ne) && (left.integer().is_none() || right.integer().is_none()) {
            return Ok(Value::Bool(self.heap.values_equal(&left, &right) == (op == BinOp::Eq)));
        }
        if op.is_bitwise() {
            return Ok(bitwise(op, &left, &right)?);
        }
        Ok(numeric(op, &left, &right)?)
    }
    fn call(&mut self, frame: &mut Frame, name: &str, args: &[CallArg], hint: Option<&TypeExpr>) -> Flow {
        // @sace-calls arguments
        // @sace-calls builtin
        // @sace-calls fields
        // @sace-calls invoke
        // @sace-calls array_set
        // @sace-calls assert_eq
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
        if name == "arraySet" {
            return self.array_set(frame, args);
        }
        if let ("assertEq", [lhs, rhs]) = (name, args) {
            return self.assert_eq(frame, &lhs.expr, &rhs.expr);
        }
        // The expected integer type types an untyped value literal; the count follows it.
        if let ("rotateLeft" | "rotateRight", [value, count]) = (name, args) {
            let hint = hint.filter(|t| sal_core::IntWidth::from_type_name(type_name(t)).is_some());
            let value = self.expr(frame, &value.expr, hint)?;
            let count = self.expr(frame, &count.expr, type_of(&value).as_ref())?;
            return self.builtin(name, &[value, count]);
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

    /// `assertEq(lhs, rhs)`: operands share one type (an untyped literal takes its sibling's)
    /// and compare structurally like `==` (`1.0 == 1.00`, `Bytes` by content).
    // @sace-calls takes_sibling_type
    // @sace-calls values_equal
    fn assert_eq(&mut self, frame: &mut Frame, lhs: &Expr, rhs: &Expr) -> Flow {
        let (left, right) = if takes_sibling_type(lhs) && !takes_sibling_type(rhs) {
            let right = self.expr(frame, rhs, None)?;
            (self.expr(frame, lhs, type_of(&right).as_ref())?, right)
        } else {
            let left = self.expr(frame, lhs, None)?;
            let right = self.expr(frame, rhs, type_of(&left).as_ref())?;
            (left, right)
        };
        if self.heap.values_equal(&left, &right) {
            Ok(Value::Unit)
        } else {
            let (left, right) = (self.heap.value_to_host(left), self.heap.value_to_host(right));
            Err(runtime(format!("assertion failed: {left:?} != {right:?}")).into())
        }
    }

    /// `arraySet(edit array, index, value)`: evaluates index then value, traps when out of bounds.
    // @sace-calls array_slot
    fn array_set(&mut self, frame: &mut Frame, args: &[CallArg]) -> Flow {
        let [array, index, value] = args else {
            return Err(runtime("arraySet expects 3 arguments").into());
        };
        let slot = array_slot(&self.expr(frame, &index.expr, None)?);
        let hint = match (frame.place(&array.expr)?, slot) {
            (Value::List(values), Some(i)) => values.get(i).and_then(type_of),
            _ => None,
        };
        let value = self.expr(frame, &value.expr, hint.as_ref())?;
        let Value::List(values) = frame.place(&array.expr)? else {
            return Err(runtime("arraySet requires an array").into());
        };
        *slot.and_then(|i| values.get_mut(i)).ok_or(SalFault::Bounds)? = value;
        Ok(Value::Unit)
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
        // @sace-calls rotate
        // @sace-calls array_slot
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
            ("rotateLeft", [value, count]) => rotate(true, value, count),
            ("assert", [Value::Bool(holds)]) => {
                if *holds { Ok(Value::Unit) } else { Err(runtime("assertion failed")) }
            }
            ("rotateRight", [value, count]) => rotate(false, value, count),
            ("arrayGet", [Value::List(values), index]) => array_slot(index)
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

/// Operands typed by their sibling, as in the checker: untyped numeric literals and
/// array literals made only of them.
fn takes_sibling_type(expr: &Expr) -> bool {
    match expr {
        Expr::ArrayLit { elements, .. } => !elements.is_empty() && elements.iter().all(takes_sibling_type),
        _ => expr.is_untyped_numeric(),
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

/// Element position for any integer index value; negative or huge indices have none.
fn array_slot(index: &Value) -> Option<usize> {
    usize::try_from(index.integer()?).ok()
}
