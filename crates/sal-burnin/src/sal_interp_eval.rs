#[path = "sal_interp_expr.rs"]
mod expr;

use super::heap::Heap;
use super::ops::type_of;
use super::{Eval, EvalOutcome, EvalValue, SalFault, Value, runtime};
use sal_core::{ContractClause, Expr, FnDecl, Item, Module, Pattern, Stmt, TypeExpr};
use std::collections::BTreeMap;

type Bindings = BTreeMap<String, Value>;
type Flow<T = Value> = Result<T, Exit>;

enum Exit {
    Fault(SalFault),
    Return(Value),
}

impl From<SalFault> for Exit {
    fn from(fault: SalFault) -> Self {
        Self::Fault(fault)
    }
}

impl Exit {
    fn contract_fault(self) -> SalFault {
        match self {
            Self::Fault(fault) => fault,
            Self::Return(_) => runtime("unexpected early return in contract"),
        }
    }
}

#[derive(Default)]
struct Frame {
    scopes: Vec<Bindings>,
    old: Bindings,
    old_snapshots: BTreeMap<usize, Value>,
}

impl Frame {
    fn get(&self, name: &str) -> Eval<&Value> {
        self.scopes
            .iter()
            .rev()
            .find_map(|scope| scope.get(name))
            .ok_or_else(|| runtime(format!("unbound variable {name}")))
    }
    fn bind(&mut self, name: String, value: Value) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name, value);
        }
    }
    fn place(&mut self, target: &Expr) -> Eval<&mut Value> {
        match target {
            Expr::Var(name, _) => self
                .scopes
                .iter_mut()
                .rev()
                .find_map(|scope| scope.get_mut(name))
                .ok_or_else(|| runtime(format!("unbound place {name}"))),
            Expr::FieldAccess { base, field, .. } => match self.place(base)? {
                Value::Record(_, fields) => fields
                    .get_mut(field)
                    .ok_or_else(|| runtime(format!("unknown field {field}"))),
                _ => Err(runtime("field place requires a record")),
            },
            _ => Err(runtime("expected writable place")),
        }
    }
}

pub(super) struct Interpreter<'a> {
    module: &'a Module,
    fuel: u64,
    depth: usize,
    heap: Heap,
}

impl<'a> Interpreter<'a> {
    // @sace-calls invoke
    pub(super) fn run(
        module: &'a Module,
        entry_fn: &str,
        args: &[EvalValue],
        fuel: u64,
    ) -> Result<EvalOutcome, String> {
        let Some(Item::Fn(entry)) = module
            .items
            .iter()
            .find(|item| matches!(item, Item::Fn(f) if f.sig.name == entry_fn))
        else {
            return Err(format!("missing entry function {entry_fn}"));
        };
        if entry.sig.params.len() != args.len() {
            return Err(format!("incorrect arity for entry function {entry_fn}"));
        }
        let mut interpreter = Self {
            module,
            fuel,
            depth: 0,
            heap: Heap::default(),
        };
        // @sace-calls value_from_host
        // @sace-calls value_to_host
        let args = args
            .iter()
            .cloned()
            .zip(&entry.sig.params)
            .map(|(value, param)| {
                let value = interpreter.heap.value_from_host(value);
                if matches!(&param.ty, TypeExpr::Generic { name, .. } if name == "Secret")
                    && !matches!(value, Value::Secret(_))
                {
                    Value::Secret(Box::new(value))
                } else {
                    value
                }
            })
            .collect();
        Ok(match interpreter.invoke(entry, args) {
            Ok((value, _)) => EvalOutcome::Value(interpreter.heap.value_to_host(value)),
            Err(fault) => EvalOutcome::Fault(fault),
        })
    }

    fn step(&mut self) -> Eval<()> {
        self.fuel = self.fuel.checked_sub(1).ok_or(SalFault::FuelExhausted)?;
        Ok(())
    }
    fn invoke(&mut self, function: &FnDecl, args: Vec<Value>) -> Eval<(Value, Bindings)> {
        // @sace-calls function_body
        self.step()?;
        // Bound the host stack as well as the total work.
        if self.depth == 64 {
            return Err(SalFault::FuelExhausted);
        }
        self.depth += 1;
        let result = self.function_body(function, args);
        self.depth -= 1;
        result
    }
    fn function_body(&mut self, f: &FnDecl, args: Vec<Value>) -> Eval<(Value, Bindings)> {
        let params: Bindings = f
            .sig
            .params
            .iter()
            .map(|param| param.name.clone())
            .zip(args)
            .collect();
        let mut frame = Frame {
            old: params.clone(),
            scopes: vec![params],
            old_snapshots: BTreeMap::new(),
        };
        for clause in &f.contracts {
            if let ContractClause::Requires(expr, _) = clause
                && !boolean(
                    self.expr(&mut frame, expr, None)
                        .map_err(|exit| exit.contract_fault())?,
                )?
            {
                return Err(SalFault::Contract);
            }
        }
        let mut old_stack: Vec<&Expr> = Vec::new();
        for clause in &f.contracts {
            if let ContractClause::Ensures(root, _) = clause {
                old_stack.push(root);
                while let Some(node) = old_stack.pop() {
                    match node {
                        Expr::Old { expr: inner, .. } => {
                            let key = std::ptr::from_ref(node).addr();
                            let snap = self
                                .expr(&mut frame, inner, None)
                                .map_err(|exit| exit.contract_fault())?;
                            frame.old_snapshots.insert(key, snap);
                        }
                        Expr::UnitWrap { expr: inner, .. }
                        | Expr::Cast { expr: inner, .. }
                        | Expr::Unary { expr: inner, .. }
                        | Expr::FieldAccess { base: inner, .. }
                        | Expr::Try { expr: inner, .. } => old_stack.push(inner),
                        Expr::Binary { lhs, rhs, .. } => {
                            old_stack.push(rhs);
                            old_stack.push(lhs);
                        }
                        Expr::Call { args, .. } => {
                            for arg in args.iter().rev() {
                                old_stack.push(&arg.expr);
                            }
                        }
                        Expr::MethodCall { receiver, args, .. } => {
                            for arg in args.iter().rev() {
                                old_stack.push(&arg.expr);
                            }
                            old_stack.push(receiver);
                        }
                        Expr::IntLit(..)
                        | Expr::FloatLit(..)
                        | Expr::BoolLit(..)
                        | Expr::StrLit(..)
                        | Expr::Var(..) => {}
                    }
                }
            }
        }
        // @sace-calls expr
        // @sace-calls contract_fault
        // @sace-calls block
        let value = match self.block(&mut frame, &f.body, &f.sig.ret, Bindings::new()) {
            Ok(value) => value.unwrap_or(Value::Unit),
            Err(Exit::Return(value)) => value,
            Err(Exit::Fault(fault)) => return Err(fault),
        };
        frame
            .scopes
            .push(Bindings::from([("result".into(), value.clone())]));
        for clause in &f.contracts {
            if let ContractClause::Ensures(expr, _) = clause
                && !boolean(
                    self.expr(&mut frame, expr, None)
                        .map_err(|exit| exit.contract_fault())?,
                )?
            {
                return Err(SalFault::Contract);
            }
        }
        Ok((value, frame.scopes.into_iter().next().unwrap_or_default()))
    }
    fn block(
        &mut self,
        frame: &mut Frame,
        body: &[Stmt],
        ret: &TypeExpr,
        bindings: Bindings,
    ) -> Flow<Option<Value>> {
        // @sace-calls statements
        frame.scopes.push(bindings);
        let result = self.statements(frame, body, ret);
        frame.scopes.pop();
        result
    }
    fn statements(
        &mut self,
        frame: &mut Frame,
        body: &[Stmt],
        ret: &TypeExpr,
    ) -> Flow<Option<Value>> {
        // @sace-calls bind
        // @sace-calls place
        // @sace-calls step
        // @sace-calls block
        // @sace-calls expr
        for stmt in body {
            self.step()?;
            let returned = match stmt {
                Stmt::Let {
                    name, ty, value, ..
                } => {
                    let value = self.expr(frame, value, ty.as_ref())?;
                    frame.bind(name.clone(), value);
                    None
                }
                Stmt::Assign { target, value, .. } => {
                    let ty = type_of(frame.place(target)?);
                    let value = self.expr(frame, value, ty.as_ref())?;
                    *frame.place(target)? = value;
                    None
                }
                Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
                    let branch = if boolean(self.expr(frame, cond, None)?)? {
                        then_body
                    } else {
                        else_body
                    };
                    self.block(frame, branch, ret, Bindings::new())?
                }
                Stmt::While { cond, body, .. } => {
                    while boolean(self.expr(frame, cond, None)?)? {
                        if let Some(value) = self.block(frame, body, ret, Bindings::new())? {
                            return Ok(Some(value));
                        }
                    }
                    None
                }
                Stmt::Match {
                    scrutinee, arms, ..
                } => {
                    let value = self.expr(frame, scrutinee, None)?;
                    let (arm, bindings) = arms
                        .iter()
                        .find_map(|arm| {
                            pattern(&arm.pattern, &value).map(|bindings| (arm, bindings))
                        })
                        .ok_or_else(|| runtime("nonexhaustive match"))?;
                    self.block(frame, &arm.body, ret, bindings)?
                }
                Stmt::Return { value, .. } => Some(match value {
                    Some(expr) => self.expr(frame, expr, Some(ret))?,
                    None => Value::Unit,
                }),
                Stmt::Expr { expr, .. } => {
                    self.expr(frame, expr, None)?;
                    None
                }
            };
            if returned.is_some() {
                return Ok(returned);
            }
        }
        Ok(None)
    }
}

fn boolean(value: Value) -> Eval<bool> {
    if let Value::Bool(value) = value {
        Ok(value)
    } else {
        Err(runtime("expected Bool"))
    }
}

fn pattern(pattern: &Pattern, value: &Value) -> Option<Bindings> {
    match (pattern, value) {
        (Pattern::Wildcard, _) => Some(Bindings::new()),
        (Pattern::Int(n), v) if v.integer() == Some(*n) => Some(Bindings::new()),
        (Pattern::Bool(a), Value::Bool(b)) if a == b => Some(Bindings::new()),
        (Pattern::Variant { name, bindings }, Value::Choice(_, variant, values))
            if name == variant =>
        {
            Some(
                bindings
                    .iter()
                    .zip(values)
                    .filter(|(name, _)| name.as_str() != "_")
                    .map(|(name, value)| (name.clone(), value.clone()))
                    .collect(),
            )
        }
        _ => None,
    }
}
