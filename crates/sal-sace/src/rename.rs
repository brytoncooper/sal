//! Scope- and syntax-aware identifier renaming for SAL symbol bodies.

use sal_core::{Span, Token, TokenKind, tokenize};

const MAX_TYPE_NESTING: usize = 128;

struct RenameCursor<'a> {
    tokens: &'a [Token],
    idx: usize,
    old_name: &'a str,
    is_definition: bool,
    hits: Vec<Span>,
}

fn cur_kind<'a>(cur: &'a RenameCursor<'a>) -> &'a TokenKind {
    cur.tokens.get(cur.idx).map_or(&TokenKind::Eof, |t| &t.kind)
}

fn ahead_kind<'a>(cur: &'a RenameCursor<'a>, delta: usize) -> &'a TokenKind {
    cur.tokens
        .get(cur.idx.saturating_add(delta))
        .map_or(&TokenKind::Eof, |t| &t.kind)
}

fn next_non_newline<'a>(cur: &'a RenameCursor<'a>) -> &'a TokenKind {
    let mut i = cur.idx;
    while let Some(tok) = cur.tokens.get(i) {
        if tok.kind != TokenKind::Newline {
            return &tok.kind;
        }
        i += 1;
    }
    &TokenKind::Eof
}

fn bump_tok(cur: &mut RenameCursor<'_>) {
    if cur.idx < cur.tokens.len() {
        cur.idx += 1;
    }
}

fn skip_line_breaks(cur: &mut RenameCursor<'_>) {
    while *cur_kind(cur) == TokenKind::Newline {
        bump_tok(cur);
    }
}

fn consume_ident(cur: &mut RenameCursor<'_>, rename: bool) {
    let span = cur.tokens.get(cur.idx).map_or(Span::default(), |t| t.span);
    if let TokenKind::Ident(name) = cur_kind(cur) {
        if rename && name == cur.old_name {
            cur.hits.push(span);
        }
        bump_tok(cur);
    }
}

fn scan_type_expr(cur: &mut RenameCursor<'_>, depth: usize) {
    if depth >= MAX_TYPE_NESTING {
        return;
    }
    consume_ident(cur, true);
    if *cur_kind(cur) != TokenKind::Lt {
        return;
    }
    bump_tok(cur);
    while !matches!(cur_kind(cur), TokenKind::Gt | TokenKind::Eof) {
        let start = cur.idx;
        if matches!(cur_kind(cur), TokenKind::Int(_)) {
            bump_tok(cur);
        } else {
            scan_type_expr(cur, depth + 1);
        }
        if *cur_kind(cur) == TokenKind::Comma || (*cur_kind(cur) != TokenKind::Gt && cur.idx == start) {
            bump_tok(cur);
        } else if *cur_kind(cur) != TokenKind::Gt {
            break;
        }
    }
    if *cur_kind(cur) == TokenKind::Gt {
        bump_tok(cur);
    }
}

fn scan_typed_field_list(cur: &mut RenameCursor<'_>) {
    bump_tok(cur); // `(`
    skip_line_breaks(cur);
    while !matches!(cur_kind(cur), TokenKind::RParen | TokenKind::Eof) {
        let start = cur.idx;
        if matches!(
            cur_kind(cur),
            TokenKind::Read | TokenKind::Edit | TokenKind::Take
        ) {
            bump_tok(cur);
        }
        consume_ident(cur, false); // parameter or variant field name
        if *cur_kind(cur) == TokenKind::Colon {
            bump_tok(cur);
            scan_type_expr(cur, 0);
        }
        skip_line_breaks(cur);
        if *cur_kind(cur) == TokenKind::Comma {
            bump_tok(cur);
            skip_line_breaks(cur);
        }
        if cur.idx == start {
            bump_tok(cur);
        }
    }
    if *cur_kind(cur) == TokenKind::RParen {
        bump_tok(cur);
    }
}

fn scan_fn_header(cur: &mut RenameCursor<'_>, top_level: bool) {
    bump_tok(cur); // `function`
    consume_ident(cur, top_level && cur.is_definition);
    if *cur_kind(cur) == TokenKind::LParen {
        scan_typed_field_list(cur);
    }
    if *next_non_newline(cur) == TokenKind::Returns {
        skip_line_breaks(cur);
        bump_tok(cur);
        scan_type_expr(cur, 0);
    }
    skip_line_breaks(cur);
    if *cur_kind(cur) == TokenKind::Effects {
        bump_tok(cur);
        if *cur_kind(cur) == TokenKind::NoneKw {
            bump_tok(cur);
        } else if *cur_kind(cur) == TokenKind::LBracket {
            bump_tok(cur);
            while !matches!(cur_kind(cur), TokenKind::RBracket | TokenKind::Eof) {
                bump_tok(cur);
            }
            if *cur_kind(cur) == TokenKind::RBracket {
                bump_tok(cur);
            }
        }
    }
}

fn scan_type_decl_block(cur: &mut RenameCursor<'_>, kind: &TokenKind) {
    bump_tok(cur); // `record` / `choice` / `interface`
    consume_ident(cur, cur.is_definition);
    skip_line_breaks(cur);
    while !matches!(cur_kind(cur), TokenKind::End | TokenKind::Eof) {
        let start = cur.idx;
        match kind {
            TokenKind::Record => {
                consume_ident(cur, false);
                if *cur_kind(cur) == TokenKind::Colon {
                    bump_tok(cur);
                    scan_type_expr(cur, 0);
                }
            }
            TokenKind::Choice => {
                consume_ident(cur, false);
                if *cur_kind(cur) == TokenKind::LParen {
                    scan_typed_field_list(cur);
                }
            }
            TokenKind::Interface if *cur_kind(cur) == TokenKind::Function => {
                scan_fn_header(cur, false);
            }
            _ => {}
        }
        if cur.idx == start {
            bump_tok(cur);
        }
        skip_line_breaks(cur);
    }
    if *cur_kind(cur) == TokenKind::End {
        bump_tok(cur);
    }
}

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

fn scan_body_tokens(cur: &mut RenameCursor<'_>, in_fn_body: bool) {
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
            TokenKind::Ident(word) => {
                let is_upper = word.as_bytes().first().is_some_and(u8::is_ascii_uppercase);
                let next = ahead_kind(cur, 1);
                if *next == TokenKind::LParen {
                    consume_ident(cur, true); // top-level fn call or record ctor
                } else if *next == TokenKind::Colon {
                    bump_tok(cur); // named argument / record field label
                    bump_tok(cur);
                } else if prev_expr_end && is_upper {
                    consume_ident(cur, true); // postfix unit wrap `100 Cents`
                    next_expr_end = true;
                } else {
                    bump_tok(cur); // bare `Expr::Var` (local or 0-field variant)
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

fn scan_sal_items(cur: &mut RenameCursor<'_>) {
    skip_line_breaks(cur);
    while *cur_kind(cur) != TokenKind::Eof {
        let start = cur.idx;
        match cur_kind(cur).clone() {
            TokenKind::Unit => {
                bump_tok(cur);
                consume_ident(cur, cur.is_definition);
                if *cur_kind(cur) == TokenKind::Colon {
                    bump_tok(cur);
                    scan_type_expr(cur, 0);
                }
            }
            TokenKind::Must => {
                bump_tok(cur);
                if *cur_kind(cur) == TokenKind::Record {
                    scan_type_decl_block(cur, &TokenKind::Record);
                }
            }
            kind @ (TokenKind::Record | TokenKind::Choice | TokenKind::Interface) => {
                scan_type_decl_block(cur, &kind);
            }
            TokenKind::Extern => {
                bump_tok(cur);
                if *cur_kind(cur) == TokenKind::Function {
                    scan_fn_header(cur, true);
                }
            }
            TokenKind::Function => {
                scan_fn_header(cur, true);
                scan_body_tokens(cur, true);
            }
            _ => scan_body_tokens(cur, false),
        }
        if cur.idx == start {
            bump_tok(cur);
        }
        skip_line_breaks(cur);
    }
}

/// Scope- and syntax-aware identifier rename powered by `sal_core::tokenize`.
///
/// Renames only top-level symbol references (types, unit wraps, call/constructor callees)
/// and, when `is_definition` is true, top-level declaration headers matching `old_name`.
pub fn rename_sal_body(
    body: &str,
    old_name: &str,
    new_name: &str,
    is_definition: bool,
) -> Result<(String, usize), String> {
    if old_name.is_empty() || old_name == new_name {
        return Ok((body.to_string(), 0));
    }
    let tokens = tokenize(body).map_err(|e| e.to_string())?;
    let mut cur = RenameCursor { tokens: &tokens, idx: 0, old_name, is_definition, hits: Vec::new() };
    scan_sal_items(&mut cur);
    if cur.hits.is_empty() {
        return Ok((body.to_string(), 0));
    }
    let mut line_starts = vec![0usize];
    for (idx, b) in body.bytes().enumerate() {
        if b == b'\n' {
            line_starts.push(idx + 1);
        }
    }
    let mut out = String::with_capacity(body.len());
    let mut cursor = 0usize;
    let mut count = 0usize;
    for &span in &cur.hits {
        let range = line_starts
            .get(span.line.saturating_sub(1) as usize)
            .and_then(|&ls| {
                let rel = body.get(ls..)?.char_indices().nth(span.col.saturating_sub(1) as usize)?.0;
                let start = ls.checked_add(rel)?;
                let end = start.checked_add(old_name.len())?;
                Some((start, end))
            });
        let Some((start, end)) = range else { continue };
        if start < cursor || body.get(start..end) != Some(old_name) {
            continue;
        }
        out.push_str(&body[cursor..start]);
        out.push_str(new_name);
        cursor = end;
        count += 1;
    }
    out.push_str(&body[cursor..]);
    Ok((out, count))
}
