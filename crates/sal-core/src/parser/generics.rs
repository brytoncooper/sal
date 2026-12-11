//! Gleam-style lowercase opaque generics: declaration type parameters (`record Box<a>`,
//! `choice Pair<a, b>`, `function f<a>(...)`), Gleam-style inference of function type
//! parameters, and explicit call type arguments (`f<Int32>(x)`, `ns::Box<Int32>(value: 1)`).

use super::{ParseError, Parser};
use crate::ast::{FnSig, TypeExpr, is_lowercase_ident};
use crate::lexer::TokenKind;

impl Parser {
    /// Optional `<a, b>` after a declaration name. Every name must be a distinct lowercase
    /// identifier; uppercase or repeated names are rejected with a parse error.
    pub fn parse_type_params(&mut self) -> Result<Vec<String>, ParseError> {
        // @sace-calls consume_type_close
        if !matches!(self.peek_kind(), TokenKind::Lt) {
            return Ok(Vec::new());
        }
        self.advance();
        let mut params: Vec<String> = Vec::new();
        loop {
            let (name, span) = self.expect_ident("type parameter name")?;
            if !is_lowercase_ident(&name) {
                return Err(ParseError {
                    line: span.line,
                    col: span.col,
                    message: format!(
                        "type parameter `{name}` must be a lowercase identifier (Gleam-style, e.g. `a`, `elem`)"
                    ),
                });
            }
            if params.contains(&name) {
                return Err(ParseError {
                    line: span.line,
                    col: span.col,
                    message: format!("duplicate type parameter `{name}`"),
                });
            }
            params.push(name);
            if matches!(self.peek_kind(), TokenKind::Comma) {
                self.advance();
            } else {
                break;
            }
        }
        self.consume_type_close()?;
        Ok(params)
    }

    /// Start column just past the identifier token before the cursor, if any.
    fn prev_ident_end(&self) -> Option<(u32, u32)> {
        let tok = self.tokens.get(self.pos.checked_sub(1)?)?;
        let TokenKind::Ident(name) = &tok.kind else {
            return None;
        };
        let len = u32::try_from(name.chars().count()).ok()?;
        Some((tok.span.line, tok.span.col.checked_add(len)?))
    }

    /// True when the cursor starts `<T1, T2>(`: the `<` touches the callee, the list
    /// holds only type tokens, and its closing `>` touches `(`. Spaced comparisons such
    /// as `x < y` or `a < b and c > (d)` are never call type arguments.
    // @sace-calls prev_ident_end
    fn at_call_type_args(&self) -> bool {
        let Some((line, end_col)) = self.prev_ident_end() else {
            return false;
        };
        match self.tokens.get(self.pos) {
            Some(tok) if tok.kind == TokenKind::Lt && tok.span.line == line && tok.span.col == end_col => {}
            _ => return false,
        }
        let mut depth: i64 = 0;
        let mut idx = self.pos;
        while let Some(tok) = self.tokens.get(idx) {
            let width = match tok.kind {
                TokenKind::Lt => {
                    depth += 1;
                    0
                }
                TokenKind::Gt => {
                    depth -= 1;
                    1
                }
                TokenKind::Shr => {
                    depth -= 2;
                    2
                }
                TokenKind::Ident(_) | TokenKind::ColonColon | TokenKind::Comma => 0,
                // Only an `Array<T, N>` size: `x<1>(y)` stays a comparison.
                TokenKind::Int(_) if idx.checked_sub(1).and_then(|i| self.tokens.get(i)).is_some_and(|t| t.kind == TokenKind::Comma) => 0,
                _ => return false,
            };
            if depth < 0 {
                return false;
            }
            if depth == 0 {
                return self.tokens.get(idx + 1).is_some_and(|next| {
                    next.kind == TokenKind::LParen
                        && next.span.line == tok.span.line
                        && Some(next.span.col) == tok.span.col.checked_add(width)
                });
            }
            idx += 1;
        }
        false
    }

    /// Explicit call type arguments right after a callee path, when present.
    // @sace-calls at_call_type_args
    // @sace-calls parse_type
    pub fn parse_call_type_args(&mut self) -> Result<Option<Vec<TypeExpr>>, ParseError> {
        if !self.at_call_type_args() {
            return Ok(None);
        }
        self.advance();
        let mut args = Vec::new();
        loop {
            args.push(self.parse_type()?);
            if matches!(self.peek_kind(), TokenKind::Comma) {
                self.advance();
            } else {
                break;
            }
        }
        self.consume_type_close()?;
        Ok(Some(args))
    }
}

/// Gleam-style implicit generics: without an explicit `<...>`, a function's type
/// parameters are the lowercase names in its parameter and return types, in order of
/// first appearance.
pub(super) fn infer_fn_type_params(sig: &FnSig) -> Vec<String> {
    let mut found = Vec::new();
    for param in &sig.params {
        param.ty.collect_type_params(&mut found);
    }
    sig.ret.collect_type_params(&mut found);
    found
}
