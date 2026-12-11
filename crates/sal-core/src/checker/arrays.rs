//! Fixed-size array literals, index typing and `arraySet`.

use super::FnChecker;
use super::alias::record_arg_access;
use super::calls::CallAliasTracker;
use crate::ast::{CallArg, Expr, ParamMode, Span, TypeExpr};

/// Index types accepted by `arrayGet` / `arraySet`.
const INDEX_TYPES: [&str; 3] = ["Int", "Int32", "UInt32"];

/// Types `[e0, e1, ...]` as `Array<T, N>`, using an expected `Array<T, N>` for the elements.
pub(super) fn check_array_lit(
    checker: &mut FnChecker<'_>,
    elements: &[Expr],
    span: Span,
    expected: Option<&TypeExpr>,
) -> Option<TypeExpr> {
    let (hint, expected_size) = match expected {
        Some(TypeExpr::Array { elem, size }) => (Some(elem.as_ref().clone()), Some(*size)),
        _ => (None, None),
    };
    let hinted = hint.is_some();
    let mut elem_ty = hint;
    let mut ok = true;
    for element in elements {
        // Elements move into the array like record / choice constructor fields, so a fresh
        // linear rvalue (`[function() returns Unit do consume(take t) end]`) is consumed here.
        // @sace-calls check_expr_for_sink
        let Some(ty) = checker.check_expr_for_sink(element, elem_ty.as_ref()) else {
            ok = false;
            continue;
        };
        // An expected element type only admits assignable elements; otherwise the elements
        // join to their widest common type (`Fn` and `FnOnce`, or narrower effects).
        // @sace-calls type_assignable
        // @sace-calls type_join
        let joined = match &elem_ty {
            None => Some(ty.clone()),
            Some(want) if hinted => checker.table.type_assignable(&ty, want).then(|| want.clone()),
            Some(prev) => checker.table.type_join(prev, &ty),
        };
        match (joined, &elem_ty) {
            (Some(joined), _) => elem_ty = Some(joined),
            (None, Some(want)) => {
                checker.push(
                    element.span(),
                    format!("array literal element has type `{ty}`, expected `{want}`"),
                    None,
                );
                ok = false;
            }
            (None, None) => ok = false,
        }
    }
    let Some(elem) = elem_ty else {
        checker.push(span, "array literal needs at least one element (`Array` sizes are positive)", None);
        return None;
    };
    if !checker.table.type_may_escape(&elem) {
        checker.push(span, format!("array literal cannot hold borrowed view `{elem}` (it never escapes its owner)"), None);
        return None;
    }
    if let Some(size) = expected_size
        && size != elements.len()
    {
        checker.push(
            span,
            format!("array literal has {} element(s) but `Array<{elem}, {size}>` expects {size}", elements.len()),
            None,
        );
        return None;
    }
    ok.then(|| TypeExpr::Array { elem: Box::new(elem), size: elements.len() })
}

/// Checks an `arrayGet` / `arraySet` index type: `Int` (`Int64`), `Int32` or `UInt32`.
/// Bounds are checked at run time (a deterministic trap).
pub(super) fn check_array_index(checker: &mut FnChecker<'_>, callee: &str, arg: &CallArg) {
    let int = TypeExpr::named("Int");
    if let Some(idx_ty) = checker.check_expr_expected(&arg.expr, Some(&int))
        && !INDEX_TYPES.iter().any(|t| checker.table.types_equal(&idx_ty, &TypeExpr::named(*t)))
    {
        checker.push(
            arg.span,
            format!("`{callee}` index expects `Int`, `Int32` or `UInt32`, got `{idx_ty}`"),
            None,
        );
    }
}

/// `arraySet(edit array, index, value) -> Unit` updates one element in place.
// @sace-calls check_array_index
pub(super) fn check_array_set(checker: &mut FnChecker<'_>, args: &[CallArg], span: Span) -> Option<TypeExpr> {
    let [array, index, value] = args else {
        checker.push(span, format!("`arraySet` expects 3 argument(s), got {}", args.len()), None);
        return None;
    };
    if array.mode != ParamMode::Edit {
        checker.push(array.span, "`arraySet` expects its array as an `edit` argument", Some("write `arraySet(edit xs, index, value)`".to_string()));
    }
    for arg in [index, value] {
        if arg.mode != ParamMode::Read {
            checker.push(arg.span, format!("`arraySet` index and value are `read` arguments, got `{}`", arg.mode), None);
        }
    }
    // @sace-calls check_not_borrowed
    if let Some(root) = array.expr.root_var() {
        checker.check_not_borrowed(root, array.span, "mutate");
    }
    match array.expr.root_var().map(|root| (root, checker.locals.get(root).map(|b| b.mutable))) {
        Some((_, Some(true))) => {}
        Some((root, Some(false))) => checker.push(
            array.span,
            format!("cannot pass immutable binding `{root}` as `edit`"),
            Some(format!("declare `{root}` as `var`, `let mut` or `edit`")),
        ),
        _ => checker.push(array.span, "`arraySet` array must be a mutable variable or field", None),
    }
    // Field-path MVS aliasing, exactly as for user calls: `arraySet(edit s.arr, s.idx, s.val)`
    // is disjoint, while `arraySet(edit s.arr, arrayGet(s.arr, 0), 1)` aliases.
    // @sace-calls record_arg_access
    let mut tracker = CallAliasTracker::default();
    record_arg_access(checker, "arraySet", array, ParamMode::Edit, &mut tracker);
    for arg in [index, value] {
        record_arg_access(checker, "arraySet", arg, ParamMode::Read, &mut tracker);
    }
    let arr_ty = checker.check_expr(&array.expr)?;
    let TypeExpr::Array { elem, .. } = arr_ty else {
        checker.push(array.span, format!("`arraySet` expects fixed `Array<Item, size>`, got `{arr_ty}`"), None);
        return None;
    };
    check_array_index(checker, "arraySet", index);
    if checker.table.is_must_type(&elem) {
        checker.push(span, format!("`arraySet` cannot overwrite linear `must` elements of type `{elem}`"), None);
    }
    if let Some(val_ty) = checker.check_expr_expected(&value.expr, Some(&elem))
        && !checker.table.type_assignable(&val_ty, &elem)
    {
        checker.push(value.span, format!("`arraySet` value expects `{elem}`, got `{val_ty}`"), None);
    }
    Some(TypeExpr::unit())
}
