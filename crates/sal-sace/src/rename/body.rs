//! Function and test body tokens: calls, constructors, unit wraps and `let` / `case` binders.

use super::{RenameCursor, bump_tok, consume_ident, cur_kind, path_end, scan_type_expr};

/// True when token `b` starts exactly where token `a` (spelled with `width` characters) ends.
fn touches(a: &Token, width: usize, b: &Token) -> bool {
    let width = u32::try_from(width).ok();
    a.span.line == b.span.line && width.and_then(|w| a.span.col.checked_add(w)) == Some(b.span.col)
}

/// Index of the `>` closing explicit call type arguments `<...>` that start at `start`;
/// `None` for a comparison. Exactly as `sal_core`'s parser: the `<` touches the callee, the
/// list holds only type tokens (an integer only as an `Array` size after `,`), and the
/// closing `>` touches `(`, so `foo < bar > (false)` is a comparison.
// @sace-calls touches
fn call_type_args_close(cur: &RenameCursor<'_>, start: usize) -> Option<usize> {
    let callee = cur.tokens.get(start.checked_sub(1)?)?;
    let TokenKind::Ident(name) = &callee.kind else { return None };
    if !touches(callee, name.chars().count(), cur.tokens.get(start)?) {
        return None;
    }
    let mut depth = 0_i64;
    let mut idx = start;
    while let Some(tok) = cur.tokens.get(idx) {
        let after_comma = idx.checked_sub(1).and_then(|i| cur.tokens.get(i)).is_some_and(|t| t.kind == TokenKind::Comma);
        let (delta, width) = match tok.kind {
            TokenKind::Lt => (1, 1),
            TokenKind::Gt => (-1, 1),
            TokenKind::Shr => (-2, 2),
            TokenKind::Ident(_) | TokenKind::ColonColon | TokenKind::Comma => (0, 0),
            TokenKind::Int(_) if after_comma => (0, 0),
            _ => return None,
        };
        depth += delta;
        if depth <= 0 {
            let next = cur.tokens.get(idx + 1)?;
            return (depth == 0 && next.kind == TokenKind::LParen && touches(tok, width, next)).then_some(idx);
        }
        idx += 1;
    }
    None
}

/// `callee<T1, T2>(`: renames the callee and every type named in its type arguments.
// @sace-calls call_type_args_close
fn scan_call_with_type_args(cur: &mut RenameCursor<'_>, end: usize) -> bool {
    let Some(close) = call_type_args_close(cur, end) else {
        return false;
    };
    consume_ident(cur, true);
    while cur.idx <= close && *cur_kind(cur) != TokenKind::Eof {
        if matches!(cur_kind(cur), TokenKind::Ident(_)) {
            scan_type_expr(cur, 0);
        } else {
            bump_tok(cur);
        }
    }
    true
}

use sal_core::{Token, TokenKind};

fn scan_case_pattern(cur: &mut RenameCursor<'_>) {
    bump_tok(cur); // `case`
    match cur_kind(cur) {
        TokenKind::Ident(_) => {
            bump_tok(cur); // wildcard `_` or variant name
            if *cur_kind(cur) == TokenKind::LParen {
                bump_tok(cur);
                while !matches!(cur_kind(cur), TokenKind::RParen | TokenKind::Eof) {
                    bump_tok(cur); // pattern bindings: never rename
                }
                if *cur_kind(cur) == TokenKind::RParen {
                    bump_tok(cur);
                }
            }
        }
        TokenKind::Minus => {
            bump_tok(cur);
            if matches!(cur_kind(cur), TokenKind::Int(_)) {
                bump_tok(cur);
            }
        }
        TokenKind::Int(_) | TokenKind::True | TokenKind::False => bump_tok(cur),
        _ => {}
    }
}

pub(super) fn scan_body_tokens(cur: &mut RenameCursor<'_>, in_fn_body: bool) {
    let mut seen_do = false;
    let mut block_depth: usize = 0;
    let mut prev_was_else = false;
    let mut prev_expr_end = false;

    while *cur_kind(cur) != TokenKind::Eof {
        let mut next_else = false;
        let mut next_expr_end = false;
        match cur_kind(cur) {
            TokenKind::Do => {
                seen_do = true;
                block_depth += 1;
                bump_tok(cur);
            }
            TokenKind::If => {
                if !prev_was_else {
                    block_depth += 1;
                }
                bump_tok(cur);
            }
            TokenKind::While | TokenKind::For | TokenKind::Match => {
                block_depth += 1;
                bump_tok(cur);
            }
            TokenKind::Else => {
                next_else = true;
                bump_tok(cur);
            }
            TokenKind::End => {
                bump_tok(cur);
                block_depth = block_depth.saturating_sub(1);
                if in_fn_body && seen_do && block_depth == 0 {
                    break;
                }
            }
            TokenKind::Let => {
                bump_tok(cur);
                if *cur_kind(cur) == TokenKind::Mut {
                    bump_tok(cur);
                }
                consume_ident(cur, false); // local binding name: never rename
                if *cur_kind(cur) == TokenKind::Colon {
                    bump_tok(cur);
                    scan_type_expr(cur, 0);
                }
            }
            TokenKind::Case => scan_case_pattern(cur),
            TokenKind::As => {
                bump_tok(cur);
                scan_type_expr(cur, 0);
                next_expr_end = true;
            }
            TokenKind::Dot => {
                bump_tok(cur);
                consume_ident(cur, false); // field access or method name: never rename
                next_expr_end = true;
            }
            TokenKind::Ident(_) => {
                let end = path_end(cur);
                let last_upper = matches!(
                    cur.tokens.get(end.saturating_sub(1)).map(|t| &t.kind),
                    Some(TokenKind::Ident(w)) if w.as_bytes().first().is_some_and(u8::is_ascii_uppercase)
                );
                let next = cur.tokens.get(end).map_or(&TokenKind::Eof, |t| &t.kind);
                // @sace-calls scan_call_with_type_args
                if *next == TokenKind::Lt && scan_call_with_type_args(cur, end) {
                    // explicit type arguments: `f<Int32>(x)`, `ns::Box<Cents>(value: 1)`
                } else if *next == TokenKind::LParen {
                    consume_ident(cur, true); // fn call or record ctor, possibly `ns::f(...)`
                } else if *next == TokenKind::Colon && end == cur.idx + 1 {
                    bump_tok(cur); // named argument / record field label
                    bump_tok(cur);
                } else if prev_expr_end && last_upper {
                    consume_ident(cur, true); // postfix unit wrap `100 Cents` / `100 money::Cents`
                    next_expr_end = true;
                } else {
                    consume_ident(cur, false); // bare `Expr::Var` (local or 0-field variant)
                    next_expr_end = true;
                }
            }
            TokenKind::Int(_) | TokenKind::Float(_, _) | TokenKind::RParen => {
                bump_tok(cur);
                next_expr_end = true;
            }
            _ => bump_tok(cur),
        }
        prev_was_else = next_else;
        prev_expr_end = next_expr_end;
    }
}
