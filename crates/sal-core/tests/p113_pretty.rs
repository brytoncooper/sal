//! Canonical pretty-printing of closures, indirect calls, and `Fn`/`FnOnce` types.
//! Most cases build the AST directly so they are independent of the parser; the round-trip
//! cases parse canonical source, print it, and require the identical AST back.

use sal_core::parser::{format_expr, format_fn_sig, pretty_print_item};
use sal_core::{
    parse_module, pretty_print_module, BinOp, EffectSet, Expr, Field, FnDecl, FnParamType, FnSig, Item, MatchArm, Param, ParamMode, Pattern, RecordDecl,
    Span, Stmt, TypeExpr, UnaryOp, Visibility,
};
use sal_core::ast::CallArg;

const S: Span = Span { line: 1, col: 1 };

fn var(name: &str) -> Expr {
    Expr::Var(name.to_string(), S)
}

fn int(n: i128) -> Expr {
    Expr::IntLit(n, S)
}

fn ty(name: &str) -> TypeExpr {
    TypeExpr::named(name)
}

fn io() -> EffectSet {
    EffectSet { effects: ["io".to_string()].into_iter().collect() }
}

fn fn_ty(params: &[(ParamMode, TypeExpr)], ret: TypeExpr, effects: EffectSet, once: bool) -> TypeExpr {
    let params = params.iter().map(|(mode, ty)| FnParamType { mode: *mode, ty: ty.clone() }).collect();
    TypeExpr::Fn { params, ret: Box::new(ret), effects: Box::new(effects), once }
}

fn param(mode: ParamMode, name: &str, ty: TypeExpr) -> Param {
    Param { mode, name: name.to_string(), ty, span: S }
}

fn closure(params: Vec<Param>, ret: TypeExpr, effects: EffectSet, body: Vec<Stmt>) -> Expr {
    Expr::Closure { params, ret_type: Box::new(ret), effects: Box::new(effects), body, span: S }
}

fn arg(mode: ParamMode, expr: Expr) -> CallArg {
    CallArg { mode, name: None, expr, span: S }
}

fn call_expr(callee: Expr, args: Vec<Expr>) -> Expr {
    let args = args.into_iter().map(|e| arg(ParamMode::Read, e)).collect();
    Expr::CallExpr { callee: Box::new(callee), args, span: S }
}

fn call(name: &str, args: Vec<Expr>) -> Expr {
    let args = args.into_iter().map(|e| arg(ParamMode::Read, e)).collect();
    Expr::Call { callee: name.to_string(), args, span: S, type_args: Vec::new() }
}

fn bin(op: BinOp, lhs: Expr, rhs: Expr) -> Expr {
    Expr::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs), span: S }
}

fn ret(value: Expr) -> Stmt {
    Stmt::Return { value: Some(value), span: S }
}

fn let_(name: &str, value: Expr) -> Stmt {
    Stmt::Let { mutable: false, name: name.to_string(), ty: None, value, span: S }
}

/// `function(x: Int) returns Int do return x + 1 end`
fn inc_closure() -> Expr {
    let body = vec![ret(bin(BinOp::Add, var("x"), int(1)))];
    closure(vec![param(ParamMode::Read, "x", ty("Int"))], ty("Int"), EffectSet::none(), body)
}

fn sig(name: &str, params: Vec<Param>, ret: TypeExpr, effects: EffectSet) -> FnSig {
    FnSig {
        name: name.to_string(),
        type_params: Vec::new(),
        params,
        ret,
        effects,
        namespace: Vec::new(),
        visibility: Visibility::Public,
        span: S,
    }
}

#[test]
fn pure_closure_omits_effects_none() {
    assert_eq!(format_expr(&inc_closure()), "function(x: Int) returns Int do\n  return x + 1\nend");
}

#[test]
fn effectful_closure_prints_modes_and_effects() {
    let params = vec![
        param(ParamMode::Edit, "buf", ty("Buffer")),
        param(ParamMode::Take, "tok", ty("Token")),
        param(ParamMode::Read, "n", ty("Int")),
    ];
    let body = vec![Stmt::Expr { expr: call("print", vec![var("n")]), span: S }];
    let got = format_expr(&closure(params, ty("Unit"), io(), body));
    let want = "function(edit buf: Buffer, take tok: Token, n: Int) returns Unit effects [io] do\n  print(n)\nend";
    assert_eq!(got, want);
}

#[test]
fn nested_closures_indent_per_level() {
    let inner = closure(
        vec![param(ParamMode::Read, "b", ty("Int"))],
        ty("Int"),
        EffectSet::none(),
        vec![ret(bin(BinOp::Add, var("a"), var("b")))],
    );
    let adder_ty = fn_ty(&[(ParamMode::Read, ty("Int"))], ty("Int"), EffectSet::none(), false);
    let outer = closure(
        vec![param(ParamMode::Read, "a", ty("Int"))],
        adder_ty.clone(),
        EffectSet::none(),
        vec![let_("add", inner.clone()), ret(var("add"))],
    );
    let want = "function(a: Int) returns Fn(Int) returns Int do\n  let add = function(b: Int) returns Int do\n    return a + b\n  end\n  return add\nend";
    assert_eq!(format_expr(&outer), want);

    let decl = FnDecl {
        sig: sig("makeAdder", vec![param(ParamMode::Read, "a", ty("Int"))], adder_ty, EffectSet::none()),
        contracts: Vec::new(),
        body: vec![ret(outer)],
    };
    let want = "function makeAdder(a: Int) returns Fn(Int) returns Int\ndo\n  return function(a: Int) returns Fn(Int) returns Int do\n    let add = function(b: Int) returns Int do\n      return a + b\n    end\n    return add\n  end\nend\n";
    assert_eq!(pretty_print_item(&Item::Fn(decl)), want);
}

#[test]
fn call_expr_chains_print_without_grouping() {
    let chained = call_expr(call("makeAdder", vec![int(1)]), vec![int(2)]);
    assert_eq!(format_expr(&chained), "makeAdder(1)(2)");
    assert_eq!(format_expr(&call_expr(chained, vec![int(3)])), "makeAdder(1)(2)(3)");
    assert_eq!(format_expr(&call_expr(var("g"), vec![])), "(g)()");
    let field = Expr::FieldAccess { base: Box::new(var("obj")), field: "handler".to_string(), span: S };
    assert_eq!(format_expr(&call_expr(field, vec![int(1)])), "(obj.handler)(1)");
    let moded = Expr::CallExpr {
        callee: Box::new(var("f")),
        args: vec![arg(ParamMode::Edit, var("acc")), arg(ParamMode::Take, var("tok"))],
        span: S,
    };
    assert_eq!(format_expr(&moded), "(f)(edit acc, take tok)");
}

#[test]
fn non_postfix_callees_are_grouped() {
    let iife = call_expr(inc_closure(), vec![int(1)]);
    assert_eq!(format_expr(&iife), "(function(x: Int) returns Int do\n  return x + 1\nend)(1)");
    let sum = bin(BinOp::Add, var("f"), var("g"));
    assert_eq!(format_expr(&call_expr(sum, vec![int(1)])), "(f + g)(1)");
    let neg = Expr::Unary { op: UnaryOp::Neg, expr: Box::new(var("f")), span: S };
    assert_eq!(format_expr(&call_expr(neg, vec![int(1)])), "(-f)(1)");
    let target = fn_ty(&[(ParamMode::Read, ty("Int"))], ty("Int"), EffectSet::none(), false);
    let cast = Expr::Cast { expr: Box::new(var("f")), ty: target, span: S };
    assert_eq!(format_expr(&call_expr(cast, vec![int(1)])), "(f as Fn(Int) returns Int)(1)");
    let branch = Expr::If {
        cond: Box::new(var("c")),
        then_body: vec![Stmt::Expr { expr: var("f"), span: S }],
        else_body: vec![Stmt::Expr { expr: var("g"), span: S }],
        span: S,
    };
    assert_eq!(format_expr(&call_expr(branch, vec![int(1)])), "(if c\n  f\nelse\n  g\nend)(1)");
    let arm = |pattern, name: &str| MatchArm { pattern, body: vec![Stmt::Expr { expr: var(name), span: S }], span: S };
    let pick = Expr::Match { scrutinee: Box::new(var("k")), arms: vec![arm(Pattern::Bool(true), "f"), arm(Pattern::Wildcard, "g")], span: S };
    assert_eq!(format_expr(&call_expr(pick, vec![])), "(match k\n  case true\n    f\n  else\n    g\nend)()");
}

#[test]
fn call_expr_inside_binary_respects_precedence() {
    let chained = call_expr(call("makeAdder", vec![int(1)]), vec![int(2)]);
    assert_eq!(format_expr(&bin(BinOp::Mul, chained.clone(), int(3))), "makeAdder(1)(2) * 3");
    assert_eq!(format_expr(&bin(BinOp::Add, int(1), chained)), "1 + makeAdder(1)(2)");
    let iife = call_expr(inc_closure(), vec![int(2)]);
    let want = "1 + (function(x: Int) returns Int do\n  return x + 1\nend)(2)";
    assert_eq!(format_expr(&bin(BinOp::Add, int(1), iife)), want);
    let grouped = bin(BinOp::Add, inc_closure(), int(1));
    assert_eq!(format_expr(&grouped), "(function(x: Int) returns Int do\n  return x + 1\nend) + 1");
}

#[test]
fn closure_arguments_reindent_at_statement_depth() {
    let apply = call("apply", vec![inc_closure(), int(5)]);
    let body = vec![Stmt::While { cond: var("go"), body: vec![let_("r", apply)], span: S }];
    let decl = FnDecl { sig: sig("run", Vec::new(), ty("Unit"), io()), contracts: Vec::new(), body };
    let want = "function run() returns Unit effects [io]\ndo\n  while go\n    let r = apply(function(x: Int) returns Int do\n      return x + 1\n    end, 5)\n  end\nend\n";
    assert_eq!(pretty_print_item(&Item::Fn(decl)), want);
}

#[test]
fn fn_types_print_in_params_returns_records_and_nesting() {
    let pred = fn_ty(&[(ParamMode::Read, ty("Int")), (ParamMode::Edit, ty("Bool"))], ty("String"), EffectSet::none(), false);
    let once = fn_ty(&[(ParamMode::Take, ty("Token"))], ty("Unit"), io(), true);
    let unary = fn_ty(&[(ParamMode::Read, ty("Int"))], ty("Int"), EffectSet::none(), false);
    let higher = fn_ty(&[(ParamMode::Read, unary.clone())], unary, EffectSet::none(), false);
    let s = sig("wire", vec![param(ParamMode::Read, "f", pred.clone()), param(ParamMode::Take, "g", higher.clone())], once.clone(), io());
    let want = "function wire(f: Fn(Int, edit Bool) returns String, take g: Fn(Fn(Int) returns Int) returns Fn(Int) returns Int) returns FnOnce(take Token) returns Unit effects [io] effects [io]";
    assert_eq!(format_fn_sig(&s), want);

    let fields = [("on_event", pred), ("finish", once), ("compose", higher)]
        .into_iter()
        .map(|(name, ty)| Field { name: name.to_string(), ty, span: S })
        .collect();
    let record = RecordDecl {
        name: "Handlers".to_string(),
        is_must: true,
        type_params: Vec::new(),
        fields,
        namespace: Vec::new(),
        visibility: Visibility::Public,
        span: S,
    };
    let want = "must record Handlers\n  on_event: Fn(Int, edit Bool) returns String\n  finish: FnOnce(take Token) returns Unit effects [io]\n  compose: Fn(Fn(Int) returns Int) returns Fn(Int) returns Int\nend\n";
    assert_eq!(pretty_print_item(&Item::Record(record)), want);
}

/// The parser binds a same-line `effects` to the innermost trailing `Fn` type, so the printer
/// spells out `effects none` on a pure trailing `Fn` whenever an owner's clause follows it.
#[test]
fn trailing_fn_types_keep_effects_with_their_owner() {
    let unary = fn_ty(&[(ParamMode::Read, ty("Int"))], ty("Int"), EffectSet::none(), false);
    let s = sig("mk", Vec::new(), unary.clone(), io());
    assert_eq!(format_fn_sig(&s), "function mk() returns Fn(Int) returns Int effects none effects [io]");
    let effectful = fn_ty(&[(ParamMode::Read, ty("Int"))], ty("Int"), io(), false);
    let s = sig("mk", Vec::new(), effectful, EffectSet::none());
    assert_eq!(format_fn_sig(&s), "function mk() returns Fn(Int) returns Int effects [io]");
    let curried = fn_ty(&[], unary.clone(), io(), false);
    let s = sig("mk", Vec::new(), curried, EffectSet::none());
    assert_eq!(format_fn_sig(&s), "function mk() returns Fn() returns Fn(Int) returns Int effects none effects [io]");
    let made = closure(Vec::new(), unary.clone(), io(), vec![ret(var("f"))]);
    let want = "function() returns Fn(Int) returns Int effects none effects [io] do\n  return f\nend";
    assert_eq!(format_expr(&made), want);
    let cast = Expr::Cast { expr: Box::new(var("x")), ty: unary, span: S };
    assert_eq!(format_expr(&bin(BinOp::Lt, cast, var("y"))), "(x as Fn(Int) returns Int) < y");
}

/// Pure curried `Fn` returns print `effects none` because an owner's clause follows; each level
/// must spell its own clause, or the reparse shifts every effect one level outward.
const CURRIED: &str = "function f() returns Fn() returns Fn() returns Int effects none effects none effects [io]\ndo\n  return g\nend\n\nfunction h() returns Fn() returns Fn() returns Fn() returns Int effects none effects none effects [io]\ndo\n  return function() returns Fn() returns Fn() returns Int effects none effects none effects [io] do\n    return k\n  end\nend\n";

#[test]
fn pure_fn_returns_before_an_owner_clause_round_trip_their_effects() {
    let pure = |ret| fn_ty(&[], ret, EffectSet::none(), false);
    let module = parse_module(CURRIED).expect("parse curried returns");
    let [Item::Fn(f), Item::Fn(h)] = module.items.as_slice() else { panic!("two functions") };
    assert_eq!((&f.sig.ret, &f.sig.effects), (&pure(pure(ty("Int"))), &io()));
    let three_deep = fn_ty(&[], pure(pure(ty("Int"))), io(), false);
    assert_eq!((&h.sig.ret, &h.sig.effects), (&three_deep, &EffectSet::none()));
    let [Stmt::Return { value: Some(Expr::Closure { ret_type, effects, .. }), .. }] = h.body.as_slice() else {
        panic!("closure return")
    };
    assert_eq!((ret_type.as_ref(), effects.as_ref()), (&pure(pure(ty("Int"))), &io()));
    let printed = pretty_print_module(&module);
    assert_eq!(printed, CURRIED);
    assert_eq!(parse_module(&printed).expect("reparse"), module);
}

/// An indirect call through a field or a plain name must not reprint as a method or direct call.
#[test]
fn field_and_name_callees_are_grouped_and_reparse_as_indirect_calls() {
    let src = "function f() returns Int effects none\ndo\n  let a = (r.cb)(1)\n  let b = r.cb(1)\n  return (g)(2)\nend\n";
    let module = parse_module(src).expect("parse indirect calls");
    let Item::Fn(f) = &module.items[0] else { panic!("function") };
    let value = |i: usize| match &f.body[i] {
        Stmt::Let { value, .. } | Stmt::Return { value: Some(value), .. } => value,
        other => panic!("{other:?}"),
    };
    assert!(matches!(value(0), Expr::CallExpr { callee, .. } if matches!(**callee, Expr::FieldAccess { .. })), "{:?}", value(0));
    assert!(matches!(value(1), Expr::MethodCall { .. }), "{:?}", value(1));
    assert!(matches!(value(2), Expr::CallExpr { callee, .. } if matches!(**callee, Expr::Var(..))), "{:?}", value(2));
    let printed = pretty_print_module(&module);
    assert_eq!(printed, src);
    assert_eq!(parse_module(&printed).expect("reparse"), module);
    let elements = Expr::ArrayLit { elements: vec![var("f")], span: S, repeat: None };
    assert_eq!(format_expr(&call_expr(elements, vec![int(0)])), "([f])(0)");
    let old = Expr::Old { expr: Box::new(var("f")), span: S };
    assert_eq!(format_expr(&call_expr(old, vec![int(0)])), "old(f)(0)");
}
