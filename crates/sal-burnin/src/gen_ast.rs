//! Recursive random Rich-SAL AST generator (types, expressions, statements, DAG functions).

pub use crate::gen_ast_eval::{
    AstExpr, AstProgram, AstStmt, AstType, BoolOp, CallArgNode, ChoiceArm, ChoiceDef, CmpOp,
    DecOp, FieldDef, FnDef, IntOp, ParamDef, Place, RecordDef, VariantDef, render_ast_program,
};
use crate::rng::Rng;
use std::collections::BTreeSet;

#[derive(Clone)]
struct VarInfo { name: String, ty: AstType, mutable: bool }

struct GenCtx {
    use_decimal: bool, allow_traps: bool, units: Vec<String>,
    records: Vec<RecordDef>, choices: Vec<ChoiceDef>, helpers: Vec<FnDef>, seq: usize,
}

fn fresh_name(ctx: &mut GenCtx, pfx: &str) -> String { let id = ctx.seq; ctx.seq += 1; format!("{pfx}{id}") }

fn add_to_acc(acc: &str, delta: AstExpr) -> AstStmt {
    AstStmt::Assign {
        place: Place { root: acc.to_string(), fields: Vec::new() },
        rhs: AstExpr::IntBin(IntOp::Add, Box::new(AstExpr::Var(acc.to_string())), Box::new(delta)),
    }
}

fn place_expr(p: &Place) -> AstExpr {
    p.fields.iter().fold(AstExpr::Var(p.root.clone()), |e, f| AstExpr::Field(Box::new(e), f.clone()))
}

fn is_const_int(e: &AstExpr) -> bool {
    match e { AstExpr::IntLit(_) => true, AstExpr::IntNeg(x) => is_const_int(x), AstExpr::IntBin(_, l, r) => is_const_int(l) && is_const_int(r), _ => false }
}

fn pick_int(ctx: &GenCtx, rng: &mut Rng) -> i64 { if ctx.allow_traps && rng.range(4) == 0 { rng.gen_edge_i64() } else { rng.range_i64(-35, 35) } }

fn pick_dec(ctx: &GenCtx, rng: &mut Rng) -> (i64, u8) {
    let s = u8::try_from(rng.range(3)).unwrap_or(0);
    if ctx.allow_traps && rng.range(6) == 0 { (rng.range_i64(10_000_000_000, 900_000_000_000), s) } else { (rng.range_i64(-150, 150), s) }
}

fn collect_places(ctx: &GenCtx, root: &str, path: Vec<String>, cur: AstType, want: Option<AstType>, depth: usize, out: &mut Vec<(Place, AstType)>) {
    if want.is_none_or(|w| w == cur) { out.push((Place { root: root.to_string(), fields: path.clone() }, cur)); }
    if depth < 2 && let AstType::Record(ridx) = cur {
        for f in &ctx.records[ridx].fields { let mut n = path.clone(); n.push(f.name.clone()); collect_places(ctx, root, n, f.ty, want, depth + 1, out); }
    }
}

fn places_of(ctx: &GenCtx, vars: &[VarInfo], want: AstType, only_mut: bool, forbid: &BTreeSet<String>) -> Vec<Place> {
    let mut out = Vec::new();
    for v in vars.iter().filter(|v| (!only_mut || v.mutable) && !forbid.contains(&v.name)) {
        collect_places(ctx, &v.name, Vec::new(), v.ty, Some(want), 0, &mut out);
    }
    out.into_iter().map(|(p, _)| p).collect()
}

fn pick_mut_place(ctx: &GenCtx, rng: &mut Rng, vars: &[VarInfo]) -> Option<AstStmt> {
    let mut out = Vec::new();
    for v in vars.iter().filter(|v| v.mutable) { collect_places(ctx, &v.name, Vec::new(), v.ty, None, 0, &mut out); }
    if out.is_empty() { return None; }
    let (place, pty) = out.swap_remove(rng.range(out.len()));
    let rhs = gen_expr(ctx, rng, vars, pty, 1, &BTreeSet::new());
    Some(AstStmt::Assign { place, rhs })
}

fn gen_int(ctx: &GenCtx, rng: &mut Rng, vars: &[VarInfo], depth: usize, forbid: &BTreeSet<String>) -> AstExpr {
    let ps = places_of(ctx, vars, AstType::Int, false, forbid);
    let us = if ctx.units.is_empty() { Vec::new() } else { places_of(ctx, vars, AstType::Unit(0), false, forbid) };
    let ds = if ctx.use_decimal { places_of(ctx, vars, AstType::Decimal, false, forbid) } else { Vec::new() };
    if depth == 0 {
        if !ps.is_empty() && rng.range(3) != 0 { return place_expr(&ps[rng.range(ps.len())]); }
        if !us.is_empty() && rng.range(4) == 0 { return AstExpr::UnitUnwrap(Box::new(place_expr(&us[rng.range(us.len())]))); }
        return AstExpr::IntLit(pick_int(ctx, rng));
    }
    match rng.range(9) {
        0 => AstExpr::IntLit(pick_int(ctx, rng)),
        1 if !ps.is_empty() => place_expr(&ps[rng.range(ps.len())]),
        2 if !us.is_empty() => AstExpr::UnitUnwrap(Box::new(place_expr(&us[rng.range(us.len())]))),
        3 if !ds.is_empty() => AstExpr::DecToInt(Box::new(place_expr(&ds[rng.range(ds.len())]))),
        4 if !ps.is_empty() => AstExpr::IntNeg(Box::new(place_expr(&ps[rng.range(ps.len())]))),
        _ => {
            const OPS: [IntOp; 5] = [IntOp::Add, IntOp::Sub, IntOp::Mul, IntOp::Div, IntOp::Rem];
            const SAFE_DIVS: [i64; 6] = [2, -3, 5, -7, 11, -13];
            let op = OPS[rng.range(OPS.len())];
            let mut lhs = gen_int(ctx, rng, vars, depth - 1, forbid);
            let mut rhs = gen_int(ctx, rng, vars, depth - 1, forbid);
            if matches!(op, IntOp::Div | IntOp::Rem) {
                rhs = if ctx.allow_traps && !ps.is_empty() && rng.range(4) == 0 {
                    let p = place_expr(&ps[rng.range(ps.len())]);
                    AstExpr::IntBin(IntOp::Sub, Box::new(p.clone()), Box::new(p))
                } else { AstExpr::IntLit(SAFE_DIVS[rng.range(SAFE_DIVS.len())]) };
            }
            if is_const_int(&lhs) && is_const_int(&rhs) {
                lhs = if !ps.is_empty() { place_expr(&ps[rng.range(ps.len())]) } else { AstExpr::IntLit(rng.range_i64(-20, 20)) };
                if matches!(op, IntOp::Add | IntOp::Sub | IntOp::Mul) && is_const_int(&lhs) { rhs = AstExpr::IntLit(rng.range_i64(-20, 20)); }
            }
            AstExpr::IntBin(op, Box::new(lhs), Box::new(rhs))
        }
    }
}

fn gen_dec(ctx: &GenCtx, rng: &mut Rng, vars: &[VarInfo], depth: usize, forbid: &BTreeSet<String>) -> AstExpr {
    let ps = places_of(ctx, vars, AstType::Decimal, false, forbid);
    let is = places_of(ctx, vars, AstType::Int, false, forbid);
    if depth == 0 {
        if !ps.is_empty() && rng.range(3) != 0 { return place_expr(&ps[rng.range(ps.len())]); }
        let (m, s) = pick_dec(ctx, rng); return AstExpr::DecLit(m, s);
    }
    match rng.range(6) {
        0 => { let (m, s) = pick_dec(ctx, rng); AstExpr::DecLit(m, s) }
        1 if !ps.is_empty() => place_expr(&ps[rng.range(ps.len())]),
        2 if !is.is_empty() => AstExpr::IntToDec(Box::new(place_expr(&is[rng.range(is.len())]))),
        3 => AstExpr::DecNeg(Box::new(gen_dec(ctx, rng, vars, depth - 1, forbid))),
        _ => {
            const DOPS: [DecOp; 3] = [DecOp::Add, DecOp::Sub, DecOp::Mul];
            AstExpr::DecBin(DOPS[rng.range(3)], Box::new(gen_dec(ctx, rng, vars, depth - 1, forbid)), Box::new(gen_dec(ctx, rng, vars, depth - 1, forbid)))
        }
    }
}

fn gen_bool(ctx: &GenCtx, rng: &mut Rng, vars: &[VarInfo], depth: usize, forbid: &BTreeSet<String>) -> AstExpr {
    const CMPS: [CmpOp; 6] = [CmpOp::Eq, CmpOp::Ne, CmpOp::Lt, CmpOp::Le, CmpOp::Gt, CmpOp::Ge];
    let bs = places_of(ctx, vars, AstType::Bool, false, forbid);
    if depth == 0 {
        if ctx.use_decimal && rng.range(4) == 0 {
            return AstExpr::DecCmp(CMPS[rng.range(6)], Box::new(gen_dec(ctx, rng, vars, 0, forbid)), Box::new(gen_dec(ctx, rng, vars, 0, forbid)));
        }
        if !bs.is_empty() && rng.range(3) == 0 { return place_expr(&bs[rng.range(bs.len())]); }
        let lhs = gen_int(ctx, rng, vars, 1, forbid);
        let rhs = gen_int(ctx, rng, vars, 1, forbid);
        return AstExpr::IntCmp(CMPS[rng.range(6)], Box::new(lhs), Box::new(rhs));
    }
    match rng.range(5) {
        0 => AstExpr::BoolNot(Box::new(gen_bool(ctx, rng, vars, depth - 1, forbid))),
        1 => {
            let ip = places_of(ctx, vars, AstType::Int, false, forbid);
            if !ip.is_empty() && rng.next_bool() {
                let den = place_expr(&ip[rng.range(ip.len())]);
                let safe = AstExpr::BoolBin(
                    BoolOp::And,
                    Box::new(AstExpr::IntCmp(CmpOp::Ne, Box::new(den.clone()), Box::new(AstExpr::IntLit(0)))),
                    Box::new(AstExpr::IntCmp(CmpOp::Ne, Box::new(den.clone()), Box::new(AstExpr::IntLit(-1)))),
                );
                let op = if rng.next_bool() { IntOp::Div } else { IntOp::Rem };
                let div = AstExpr::IntBin(op, Box::new(gen_int(ctx, rng, vars, 0, forbid)), Box::new(den));
                return AstExpr::BoolBin(BoolOp::And, Box::new(safe), Box::new(AstExpr::IntCmp(CmpOp::Ge, Box::new(div), Box::new(AstExpr::IntLit(0)))));
            }
            AstExpr::BoolBin(BoolOp::And, Box::new(gen_bool(ctx, rng, vars, depth - 1, forbid)), Box::new(gen_bool(ctx, rng, vars, depth - 1, forbid)))
        }
        2 => AstExpr::BoolBin(BoolOp::Or, Box::new(gen_bool(ctx, rng, vars, depth - 1, forbid)), Box::new(gen_bool(ctx, rng, vars, depth - 1, forbid))),
        3 => AstExpr::BoolLit(rng.next_bool()),
        _ => gen_bool(ctx, rng, vars, 0, forbid),
    }
}

fn gen_expr(ctx: &GenCtx, rng: &mut Rng, vars: &[VarInfo], ty: AstType, depth: usize, forbid: &BTreeSet<String>) -> AstExpr {
    match ty {
        AstType::Int => gen_int(ctx, rng, vars, depth, forbid),
        AstType::Bool => gen_bool(ctx, rng, vars, depth, forbid),
        AstType::Decimal => gen_dec(ctx, rng, vars, depth, forbid),
        AstType::Unit(u) => {
            let ps = places_of(ctx, vars, ty, false, forbid);
            if !ps.is_empty() && rng.next_bool() { place_expr(&ps[rng.range(ps.len())]) }
            else { AstExpr::UnitWrap(u, Box::new(gen_int(ctx, rng, vars, depth.min(1), forbid))) }
        }
        AstType::Record(ridx) => {
            let ps = places_of(ctx, vars, ty, false, forbid);
            if !ps.is_empty() && rng.range(3) == 0 { return place_expr(&ps[rng.range(ps.len())]); }
            let args = ctx.records[ridx].fields.iter().map(|f| (f.name.clone(), gen_expr(ctx, rng, vars, f.ty, depth.saturating_sub(1), forbid))).collect();
            AstExpr::RecordCtor(ridx, args)
        }
        AstType::Choice(cidx) => {
            let ps = places_of(ctx, vars, ty, false, forbid);
            if !ps.is_empty() && rng.range(3) == 0 { return place_expr(&ps[rng.range(ps.len())]); }
            let vidx = rng.range(ctx.choices[cidx].variants.len());
            let args = ctx.choices[cidx].variants[vidx].fields.iter().map(|f| (f.name.clone(), gen_expr(ctx, rng, vars, f.ty, depth.saturating_sub(1), forbid))).collect();
            AstExpr::VariantCtor { choice: cidx, variant: vidx, args }
        }
    }
}

fn try_build_call(ctx: &GenCtx, rng: &mut Rng, vars: &[VarInfo], fn_idx: usize) -> Option<Vec<CallArgNode>> {
    let params = &ctx.helpers[fn_idx].params;
    let (mut edit_roots, mut edits) = (BTreeSet::new(), Vec::new());
    for p in params.iter().filter(|p| p.is_edit) {
        let cands = places_of(ctx, vars, p.ty, true, &edit_roots);
        if cands.is_empty() { return None; }
        let pl = cands[rng.range(cands.len())].clone();
        edit_roots.insert(pl.root.clone());
        edits.push(pl);
    }
    let mut epos = 0;
    Some(params.iter().map(|p| {
        if p.is_edit { let pl = edits[epos].clone(); epos += 1; CallArgNode::Edit(pl) }
        else { CallArgNode::Value(gen_expr(ctx, rng, vars, p.ty, 1, &edit_roots)) }
    }).collect())
}

fn emit_call(ctx: &mut GenCtx, rng: &mut Rng, vars: &mut Vec<VarInfo>, fidx: usize, out: &mut Vec<AstStmt>) {
    if let Some(args) = try_build_call(ctx, rng, vars, fidx) {
        if let Some(rty) = ctx.helpers[fidx].ret {
            let name = fresh_name(ctx, "c");
            out.push(AstStmt::Let { name: name.clone(), mutable: true, ty: rty, rhs: AstExpr::Call { fn_idx: fidx, args } });
            vars.push(VarInfo { name, ty: rty, mutable: true });
        } else { out.push(AstStmt::CallVoid { fn_idx: fidx, args }); }
    }
}

fn val_to_int_expr(ctx: &GenCtx, expr: &AstExpr, ty: AstType) -> AstExpr {
    match ty {
        AstType::Int => expr.clone(),
        AstType::Decimal => AstExpr::DecToInt(Box::new(expr.clone())),
        AstType::Unit(_) => AstExpr::UnitUnwrap(Box::new(expr.clone())),
        AstType::Record(ridx) => {
            let mut sum: Option<AstExpr> = None;
            for f in &ctx.records[ridx].fields {
                if matches!(f.ty, AstType::Bool | AstType::Choice(_)) { continue; }
                let fe = val_to_int_expr(ctx, &AstExpr::Field(Box::new(expr.clone()), f.name.clone()), f.ty);
                sum = Some(sum.map_or(fe.clone(), |a| AstExpr::IntBin(IntOp::Add, Box::new(a), Box::new(fe))));
            }
            sum.unwrap_or(AstExpr::IntLit(1))
        }
        AstType::Bool | AstType::Choice(_) => AstExpr::IntLit(1),
    }
}

fn touch_all_vars(ctx: &GenCtx, vars: &[VarInfo], acc: &str, body: &mut Vec<AstStmt>) {
    for v in vars.iter().filter(|v| v.name != acc) {
        match v.ty {
            AstType::Bool => body.push(AstStmt::If {
                cond: AstExpr::Var(v.name.clone()),
                then_body: vec![add_to_acc(acc, AstExpr::IntLit(1))],
                else_body: Vec::new(),
            }),
            AstType::Choice(cidx) => {
                let arms = ctx.choices[cidx].variants.iter().enumerate().map(|(vi, vd)| ChoiceArm {
                    variant: vi,
                    bindings: (0..vd.fields.len()).map(|i| format!("u_{}_{i}", v.name)).collect(),
                    body: vec![add_to_acc(acc, AstExpr::IntLit(i64::try_from(vi + 1).unwrap_or(1)))],
                }).collect();
                body.push(AstStmt::MatchChoice { scrutinee: AstExpr::Var(v.name.clone()), choice: cidx, arms });
            }
            other => body.push(add_to_acc(acc, val_to_int_expr(ctx, &AstExpr::Var(v.name.clone()), other))),
        }
    }
}

fn drain_locals(ctx: &GenCtx, added: &[VarInfo], outer: &[VarInfo], body: &mut Vec<AstStmt>) {
    if !matches!(body.last(), Some(AstStmt::Return(_)))
        && let Some(acc) = outer.iter().find(|v| v.mutable && v.ty == AstType::Int)
    {
        touch_all_vars(ctx, added, &acc.name, body);
    }
}

fn pick_type(ctx: &GenCtx, rng: &mut Rng, max_rec: usize, allow_choice: bool) -> AstType {
    let mut pool = vec![AstType::Int, AstType::Int, AstType::Bool];
    if ctx.use_decimal { pool.push(AstType::Decimal); }
    if !ctx.units.is_empty() { pool.push(AstType::Unit(0)); }
    for r in 0..max_rec { pool.push(AstType::Record(r)); }
    if allow_choice && !ctx.choices.is_empty() { pool.push(AstType::Choice(rng.range(ctx.choices.len()))); }
    pool[rng.range(pool.len())]
}

fn gen_match_choice(ctx: &mut GenCtx, rng: &mut Rng, vars: &[VarInfo], ret: Option<AstType>, max_fn: usize, depth: usize, out: &mut Vec<AstStmt>) {
    let cidx = rng.range(ctx.choices.len());
    let scrutinee = gen_expr(ctx, rng, vars, AstType::Choice(cidx), 1, &BTreeSet::new());
    let mut arms = Vec::with_capacity(ctx.choices[cidx].variants.len());
    for vidx in 0..ctx.choices[cidx].variants.len() {
        let mut av = vars.to_vec();
        let flds = ctx.choices[cidx].variants[vidx].fields.clone();
        let bindings: Vec<String> = flds.iter().map(|f| {
            let bn = fresh_name(ctx, "b"); av.push(VarInfo { name: bn.clone(), ty: f.ty, mutable: false }); bn
        }).collect();
        let mut body = gen_block(ctx, rng, &mut av, ret, max_fn, depth - 1, 1);
        drain_locals(ctx, &av[vars.len()..], vars, &mut body);
        arms.push(ChoiceArm { variant: vidx, bindings, body });
    }
    out.push(AstStmt::MatchChoice { scrutinee, choice: cidx, arms });
}

fn gen_block(ctx: &mut GenCtx, rng: &mut Rng, vars: &mut Vec<VarInfo>, ret: Option<AstType>, max_fn: usize, depth: usize, count: usize) -> Vec<AstStmt> {
    let empty = BTreeSet::new();
    let mut out = Vec::new();
    for _ in 0..count {
        match rng.range(if depth > 0 { 8 } else { 4 }) {
            0 => {
                let ty = pick_type(ctx, rng, ctx.records.len(), true);
                let rhs = gen_expr(ctx, rng, vars, ty, 1, &empty);
                let (name, mutable) = (fresh_name(ctx, "v"), rng.next_bool());
                out.push(AstStmt::Let { name: name.clone(), mutable, ty, rhs });
                vars.push(VarInfo { name, ty, mutable });
            }
            1 => if let Some(st) = pick_mut_place(ctx, rng, vars) { out.push(st); },
            2 if max_fn > 0 => { let fidx = rng.range(max_fn); emit_call(ctx, rng, vars, fidx, &mut out); }
            3 if depth > 0 => {
                let cond = gen_bool(ctx, rng, vars, 1, &empty);
                let (mut tv, mut ev) = (vars.clone(), vars.clone());
                let (tn, en) = (1 + rng.range(2), 1 + rng.range(2));
                let mut then_body = gen_block(ctx, rng, &mut tv, ret, max_fn, depth - 1, tn);
                let mut else_body = gen_block(ctx, rng, &mut ev, ret, max_fn, depth - 1, en);
                drain_locals(ctx, &tv[vars.len()..], vars, &mut then_body);
                drain_locals(ctx, &ev[vars.len()..], vars, &mut else_body);
                if rng.range(4) == 0 { then_body.push(AstStmt::Return(ret.map(|rt| gen_expr(ctx, rng, &tv, rt, 1, &empty)))); }
                out.push(AstStmt::If { cond, then_body, else_body });
            }
            4 if depth > 0 => {
                let (idx, bound) = (fresh_name(ctx, "k"), rng.range_i64(0, 5));
                let mut bv = vars.clone();
                bv.push(VarInfo { name: idx.clone(), ty: AstType::Int, mutable: false });
                let bn = 1 + rng.range(2);
                let mut body = gen_block(ctx, rng, &mut bv, ret, max_fn, depth - 1, bn);
                drain_locals(ctx, &bv[vars.len() + 1..], vars, &mut body);
                out.push(AstStmt::While { idx, bound, body });
            }
            5 if depth > 0 && !ctx.choices.is_empty() => gen_match_choice(ctx, rng, vars, ret, max_fn, depth, &mut out),
            6 if depth > 0 => {
                let scrutinee = gen_int(ctx, rng, vars, 1, &empty);
                let mut arms = Vec::new();
                for step in 0..(2 + rng.range(2)) {
                    let k = i64::try_from(step).unwrap_or(0) * 3 - 2 + rng.range_i64(0, 2);
                    let mut av = vars.clone();
                    let mut body = gen_block(ctx, rng, &mut av, ret, max_fn, depth - 1, 1);
                    drain_locals(ctx, &av[vars.len()..], vars, &mut body);
                    arms.push((k, body));
                }
                let mut ev = vars.clone();
                let mut else_body = gen_block(ctx, rng, &mut ev, ret, max_fn, depth - 1, 1);
                drain_locals(ctx, &ev[vars.len()..], vars, &mut else_body);
                out.push(AstStmt::MatchInt { scrutinee, arms, else_body });
            }
            _ => if let Some(st) = pick_mut_place(ctx, rng, vars) { out.push(st); },
        }
    }
    out
}

fn gen_types(ctx: &mut GenCtx, rng: &mut Rng) {
    for r in 0..(1 + rng.range(3)) {
        let mut fields = vec![FieldDef { name: "f0".to_string(), ty: if r > 0 { AstType::Record(r - 1) } else { AstType::Int } }];
        for fi in 1..(2 + rng.range(2)) { fields.push(FieldDef { name: format!("f{fi}"), ty: pick_type(ctx, rng, r, false) }); }
        ctx.records.push(RecordDef { name: format!("Rec{r}"), fields });
    }
    for c in 0..(1 + rng.range(2)) {
        let mut variants = Vec::new();
        for v in 0..(2 + rng.range(3)) {
            let fields = if v == 0 || (v > 1 && !rng.next_bool()) { Vec::new() } else {
                let mut flds = vec![FieldDef { name: "p0".to_string(), ty: if rng.next_bool() { AstType::Record(rng.range(ctx.records.len())) } else { AstType::Int } }];
                if rng.next_bool() { flds.push(FieldDef { name: "p1".to_string(), ty: if ctx.use_decimal && rng.next_bool() { AstType::Decimal } else { AstType::Int } }); }
                flds
            };
            variants.push(VariantDef { name: format!("C{c}V{v}"), fields });
        }
        ctx.choices.push(ChoiceDef { name: format!("Ch{c}"), variants });
    }
}

fn gen_helpers(ctx: &mut GenCtx, rng: &mut Rng) -> bool {
    let mut has_scalar_edit = false;
    for h in 0..(1 + rng.range(3)) {
        let mut params = Vec::new();
        for pi in 0..(1 + rng.range(3)) {
            let is_edit = pi == 0 && rng.range(3) != 0;
            let ty = if is_edit {
                match rng.range(if ctx.use_decimal { 3 } else { 2 }) {
                    0 => AstType::Record(rng.range(ctx.records.len())),
                    1 => { has_scalar_edit = true; AstType::Int }
                    _ => { has_scalar_edit = true; AstType::Decimal }
                }
            } else { pick_type(ctx, rng, ctx.records.len(), true) };
            params.push(ParamDef { name: format!("a{pi}"), ty, is_edit });
        }
        let ret = if params.iter().any(|p| p.is_edit) && rng.next_bool() { None } else { Some(pick_type(ctx, rng, ctx.records.len(), true)) };
        let mut vars: Vec<VarInfo> = params.iter().map(|p| VarInfo { name: p.name.clone(), ty: p.ty, mutable: p.is_edit }).collect();
        let acc = fresh_name(ctx, "acc");
        let mut body = vec![AstStmt::Let { name: acc.clone(), mutable: true, ty: AstType::Int, rhs: AstExpr::IntLit(rng.range_i64(1, 9)) }];
        vars.push(VarInfo { name: acc.clone(), ty: AstType::Int, mutable: true });
        let hcnt = 2 + rng.range(2);
        body.extend(gen_block(ctx, rng, &mut vars, ret, h, 1, hcnt));
        touch_all_vars(ctx, &vars, &acc, &mut body);
        body.push(AstStmt::Return(ret.map(|rt| if rt == AstType::Int { AstExpr::Var(acc.clone()) } else { gen_expr(ctx, rng, &vars, rt, 1, &BTreeSet::new()) })));
        ctx.helpers.push(FnDef { name: format!("fn_{h}"), params, ret, alloc_effect: false, body });
    }
    has_scalar_edit
}

/// Generate a structurally distinct, well-typed random Rich-SAL `AstProgram` for `seed`.
pub fn generate_ast_program(rng: &mut Rng, seed: u64, allow_traps: bool) -> AstProgram {
    let use_decimal = rng.next_bool();
    let units = if rng.next_bool() { vec!["U0".to_string()] } else { Vec::new() };
    let mut ctx = GenCtx { use_decimal, allow_traps, units, records: Vec::new(), choices: Vec::new(), helpers: Vec::new(), seq: 0 };
    gen_types(&mut ctx, rng);
    let has_scalar_edit = gen_helpers(&mut ctx, rng);

    let (empty, acc) = (BTreeSet::new(), "acc_e".to_string());
    let mut evars = vec![VarInfo { name: acc.clone(), ty: AstType::Int, mutable: true }];
    let mut ebody = vec![AstStmt::Let { name: acc.clone(), mutable: true, ty: AstType::Int, rhs: AstExpr::IntLit(rng.range_i64(1, 10)) }];
    let mut init_tys: Vec<AstType> = (0..ctx.records.len()).map(AstType::Record).chain((0..ctx.choices.len()).map(AstType::Choice)).collect();
    if use_decimal { init_tys.push(AstType::Decimal); }
    for ty in init_tys {
        let (name, rhs) = (fresh_name(&mut ctx, "in"), gen_expr(&ctx, rng, &evars, ty, 1, &empty));
        ebody.push(AstStmt::Let { name: name.clone(), mutable: true, ty, rhs });
        evars.push(VarInfo { name, ty, mutable: true });
    }
    let (nh, ecnt) = (ctx.helpers.len(), 3 + rng.range(3));
    ebody.extend(gen_block(&mut ctx, rng, &mut evars, Some(AstType::Int), nh, 2, ecnt));
    for h in 0..ctx.helpers.len() { emit_call(&mut ctx, rng, &mut evars, h, &mut ebody); }
    touch_all_vars(&ctx, &evars, &acc, &mut ebody);
    ebody.push(AstStmt::Return(Some(AstExpr::Var(acc))));

    AstProgram {
        seed, use_decimal, has_scalar_edit, allow_traps,
        units: ctx.units, records: ctx.records, choices: ctx.choices, helpers: ctx.helpers,
        entry: FnDef { name: "entry".to_string(), params: Vec::new(), ret: Some(AstType::Int), alloc_effect: use_decimal && rng.next_bool(), body: ebody },
    }
}
