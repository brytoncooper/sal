//! Scope- and syntax-aware identifier renaming for SAL symbol bodies.

mod body;

use body::scan_body_tokens;
use sal_core::{Span, Token, TokenKind, tokenize};

const MAX_TYPE_NESTING: usize = 128;

/// One matched reference: where it starts, its source text and its replacement.
struct Hit {
    span: Span,
    text: String,
    replacement: String,
}

struct RenameCursor<'a> {
    tokens: &'a [Token],
    idx: usize,
    old_name: &'a str,
    new_name: &'a str,
    is_definition: bool,
    /// Namespace of the scanned symbol (`namespace a.b` header), for unqualified references.
    namespace: Vec<String>,
    hits: Vec<Hit>,
}

/// Replacement for a (possibly qualified) reference `path`, if it names `old_name`.
/// Inside `old_name`'s own namespace the unqualified short name also refers to it.
fn rename_target(cur: &RenameCursor<'_>, path: &str) -> Option<String> {
    if path == cur.old_name {
        return Some(cur.new_name.to_string());
    }
    let (ns, short) = cur.old_name.rsplit_once("::")?;
    if path != short || cur.namespace.join("::") != ns {
        return None;
    }
    Some(match cur.new_name.rsplit_once("::") {
        Some((new_ns, new_short)) if new_ns == ns => new_short.to_string(),
        _ => cur.new_name.to_string(),
    })
}

/// Index just past the `a::b::c` path starting at the cursor.
fn path_end(cur: &RenameCursor<'_>) -> usize {
    let mut i = cur.idx.saturating_add(1);
    while matches!(cur.tokens.get(i).map(|t| &t.kind), Some(TokenKind::ColonColon))
        && matches!(cur.tokens.get(i + 1).map(|t| &t.kind), Some(TokenKind::Ident(_)))
    {
        i += 2;
    }
    i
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

/// Consumes an identifier or qualified `a::b::name` path, recording a rename hit.
// @sace-calls path_end
// @sace-calls rename_target
fn consume_ident(cur: &mut RenameCursor<'_>, rename: bool) {
    let span = cur.tokens.get(cur.idx).map_or(Span::default(), |t| t.span);
    if !matches!(cur_kind(cur), TokenKind::Ident(_)) {
        return;
    }
    // @sace-calls path_end
    let end = path_end(cur);
    let mut path = String::new();
    while cur.idx < end {
        match cur_kind(cur) {
            TokenKind::Ident(segment) => path.push_str(segment),
            _ => path.push_str("::"),
        }
        bump_tok(cur);
    }
    // @sace-calls rename_target
    if rename && let Some(replacement) = rename_target(cur, &path) {
        cur.hits.push(Hit { span, text: path, replacement });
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

/// True at a declaration keyword (after a `private` / `public` prefix).
fn at_decl_keyword(kind: &TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Unit
            | TokenKind::Must
            | TokenKind::Record
            | TokenKind::Choice
            | TokenKind::Interface
            | TokenKind::Extern
            | TokenKind::Function
    )
}

/// `namespace a.b` header line: remembers the namespace for unqualified references.
fn scan_namespace_header(cur: &mut RenameCursor<'_>) {
    bump_tok(cur); // `namespace`
    cur.namespace.clear();
    while let TokenKind::Ident(segment) = cur_kind(cur) {
        cur.namespace.push(segment.clone());
        bump_tok(cur);
        if *cur_kind(cur) != TokenKind::Dot {
            break;
        }
        bump_tok(cur);
    }
}

// @sace-calls at_decl_keyword
// @sace-calls scan_namespace_header
fn scan_sal_items(cur: &mut RenameCursor<'_>) {
    skip_line_breaks(cur);
    while *cur_kind(cur) != TokenKind::Eof {
        let start = cur.idx;
        match cur_kind(cur).clone() {
            TokenKind::Ident(word) if word == "namespace" && matches!(ahead_kind(cur, 1), TokenKind::Ident(_)) => {
                // @sace-calls scan_namespace_header
                scan_namespace_header(cur);
            }
            // @sace-calls at_decl_keyword
            TokenKind::Ident(word)
                if (word == "private" || word == "public") && at_decl_keyword(ahead_kind(cur, 1)) =>
            {
                bump_tok(cur); // visibility prefix; the declaration follows
            }
            TokenKind::Ident(word) if word == "test" && matches!(ahead_kind(cur, 1), TokenKind::Str(_)) => {
                bump_tok(cur); // `test`
                bump_tok(cur); // test name: never a symbol reference
                // @sace-calls scan_body_tokens
                scan_body_tokens(cur, false);
            }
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
            // @sace-calls scan_body_tokens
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
    let mut cur = RenameCursor {
        tokens: &tokens,
        idx: 0,
        old_name,
        new_name,
        is_definition,
        namespace: Vec::new(),
        hits: Vec::new(),
    };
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
    for hit in &cur.hits {
        let span = hit.span;
        let range = line_starts
            .get(span.line.saturating_sub(1) as usize)
            .and_then(|&ls| {
                let rel = body.get(ls..)?.char_indices().nth(span.col.saturating_sub(1) as usize)?.0;
                let start = ls.checked_add(rel)?;
                let end = start.checked_add(hit.text.len())?;
                Some((start, end))
            });
        let Some((start, end)) = range else { continue };
        if start < cursor || body.get(start..end) != Some(hit.text.as_str()) {
            continue;
        }
        out.push_str(&body[cursor..start]);
        out.push_str(&hit.replacement);
        cursor = end;
        count += 1;
    }
    out.push_str(&body[cursor..]);
    Ok((out, count))
}
