//! Function and test body tokens: calls, constructors, unit wraps and `let` / `case` binders.

use super::{RenameCursor, bump_tok, consume_ident, cur_kind, path_end, scan_type_expr};
use sal_core::TokenKind;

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
            TokenKind::While | TokenKind::Match => {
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
                if *next == TokenKind::LParen {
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
