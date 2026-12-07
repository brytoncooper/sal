use super::{TARGET, WgslFnState, WgslSetup, emit_wgsl_expr, wgsl_type};
use crate::emit::{EmitContext, EmitError, unsupported};
use sal_core::ast::{CallArg, Item, Stmt};
use std::collections::{BTreeMap, BTreeSet};

#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum WrapperKey {
    Edit(String, Vec<(usize, String, String)>),
    Record(String, Vec<usize>),
}

/// Reserve user names across the entire module because a local may shadow a module function.
pub(super) struct Wrappers {
    occupied: BTreeSet<String>,
    names: BTreeMap<WrapperKey, String>,
    pending: Vec<String>,
}

impl Wrappers {
    // @sace-calls collect_local_names
    pub(super) fn for_module(items: &[&Item]) -> Self {
        let mut occupied: BTreeSet<String> =
            items.iter().map(|item| item.name().to_owned()).collect();
        for item in items {
            if let Item::Fn(function) = item {
                occupied.extend(function.sig.params.iter().map(|param| param.name.clone()));
                collect_local_names(&function.body, &mut occupied);
            }
        }
        Self {
            occupied,
            names: BTreeMap::new(),
            pending: Vec::new(),
        }
    }

    pub(super) fn available_wrapper_name(&self, stem: &str) -> String {
        let mut name = stem.to_owned();
        let mut suffix = 0;
        while self.occupied.contains(&name) {
            suffix += 1;
            name = format!("{stem}_{suffix}");
        }
        name
    }

    // @sace-calls available_wrapper_name
    pub(super) fn register_wrapper(
        &mut self,
        key: WrapperKey,
        stem: &str,
        declaration: &str,
    ) -> String {
        if let Some(name) = self.names.get(&key) {
            return name.clone();
        }
        let name = self.available_wrapper_name(stem);
        self.pending.push(format!("fn {name}{declaration}"));
        self.occupied.insert(name.clone());
        self.names.insert(key, name.clone());
        name
    }

    pub(super) fn emit_pending_wrappers(&mut self, out: &mut String) {
        for declaration in self.pending.drain(..) {
            out.push_str(&declaration);
        }
    }
}

fn collect_local_names(body: &[Stmt], occupied: &mut BTreeSet<String>) {
    for stmt in body {
        match stmt {
            Stmt::Let { name, .. } => {
                occupied.insert(name.clone());
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_local_names(then_body, occupied);
                collect_local_names(else_body, occupied);
            }
            Stmt::While { body, .. } => collect_local_names(body, occupied),
            Stmt::Match { arms, .. } => {
                for arm in arms {
                    collect_local_names(&arm.body, occupied);
                }
            }
            _ => {}
        }
    }
}

// @sace-calls register_record_ctor
// @sace-calls capture_operand
pub(super) fn emit_record_ctor(
    callee: &str,
    args: &[CallArg],
    ctx: &EmitContext,
    st: &WgslFnState<'_>,
    helpers: &mut BTreeSet<super::WgslHelper>,
    setup: &mut WgslSetup,
) -> Result<String, EmitError> {
    let record = ctx
        .records
        .get(callee)
        .ok_or_else(|| unsupported(TARGET, format!("unknown record {callee}")))?;
    super::check_not_must(record, TARGET)?;
    if args.len() != record.fields.len() {
        return Err(unsupported(
            TARGET,
            format!("record {callee} field count mismatch"),
        ));
    }

    let named = args.iter().any(|arg| arg.name.is_some());
    let mut order = Vec::with_capacity(args.len());
    let mut values = Vec::with_capacity(args.len());
    let mut reads = Vec::with_capacity(args.len());
    for (index, arg) in args.iter().enumerate() {
        let position = match arg.name.as_deref() {
            Some(name) => record
                .fields
                .iter()
                .position(|field| field.name == name)
                .ok_or_else(|| unsupported(TARGET, format!("unknown field {name} on {callee}")))?,
            None if !named => index,
            None => {
                return Err(unsupported(
                    TARGET,
                    format!("mixed record args on {callee}"),
                ));
            }
        };
        order.push(position);
        values.push(emit_wgsl_expr(
            &arg.expr,
            Some(&record.fields[position].ty),
            ctx,
            st,
            helpers,
            setup,
        )?);
        reads.push((&record.fields[position].ty, setup.statements.len()));
    }
    let end = setup.statements.len();
    for (index, (ty, position)) in reads.into_iter().enumerate().rev() {
        if position < end {
            setup.capture_operand(&mut values[index], Some(ty), position, ctx, st)?;
        }
    }
    let target = if order.iter().copied().eq(0..args.len()) {
        callee.to_owned()
    } else {
        register_record_ctor(record, order, ctx, st)?
    };
    Ok(format!("{target}({})", values.join(", ")))
}

// @sace-calls available_wrapper_name
// @sace-calls register_wrapper
fn register_record_ctor(
    record: &sal_core::ast::RecordDecl,
    order: Vec<usize>,
    ctx: &EmitContext,
    st: &WgslFnState<'_>,
) -> Result<String, EmitError> {
    // Arguments are evaluated left to right where the original expression occurs.
    // Parameters hold those values until the struct can be assembled in field order.
    let mut params = Vec::with_capacity(order.len());
    let mut fields = vec![String::new(); order.len()];
    let mut wrappers = st.wrappers.borrow_mut();
    for (index, &position) in order.iter().enumerate() {
        let name = wrappers.available_wrapper_name(&format!("sal_argument{index}"));
        let ty = wgsl_type(&record.fields[position].ty, ctx)?;
        params.push(format!("{name}: {ty}"));
        fields[position] = name;
    }
    if fields.iter().any(String::is_empty) {
        return Err(unsupported(
            TARGET,
            format!("duplicate field on {}", record.name),
        ));
    }
    let callee = &record.name;
    let declaration = format!(
        "({}) -> {callee} {{\n    return {callee}({});\n}}\n\n",
        params.join(", "),
        fields.join(", "),
    );
    Ok(wrappers.register_wrapper(
        WrapperKey::Record(callee.clone(), order),
        &format!("sal_construct_{callee}"),
        &declaration,
    ))
}
