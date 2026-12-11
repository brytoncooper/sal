mod exprs;
mod items;
mod pretty;
mod stmts;

use crate::ast::{Expr, FnSig, Item, Module, ParamMode, Span};
use crate::lexer::{Token, TokenKind, tokenize};
use thiserror::Error;

const MAX_PARSE_DEPTH: usize = 128;

#[derive(Debug, Clone, PartialEq, Eq, Error)]
#[error("parse error at {line}:{col}: {message}")]
pub struct ParseError {
    pub line: u32,
    pub col: u32,
    pub message: String,
}

pub fn parse_module(src: &str) -> Result<Module, ParseError> {
    let tokens = tokenize(src).map_err(|e| ParseError {
        line: e.line,
        col: e.col,
        message: e.message,
    })?;
    let mut p = Parser::new(tokens);
    p.parse_module()
}

pub fn parse_item(src: &str) -> Result<Item, ParseError> {
    let module = parse_module(src)?;
    if module.items.len() != 1 {
        return Err(ParseError {
            line: 1,
            col: 1,
            message: format!(
                "expected exactly 1 SAL symbol declaration, found {}",
                module.items.len()
            ),
        });
    }
    match module.items.into_iter().next() {
        Some(item) => Ok(item),
        None => Err(ParseError {
            line: 1,
            col: 1,
            message: "empty symbol source".to_string(),
        }),
    }
}

pub fn pretty_print_module(module: &Module) -> String {
    pretty::render_module(module)
}

pub fn pretty_print_item(item: &Item) -> String {
    pretty::render_item(item)
}

pub fn format_fn_sig(sig: &FnSig) -> String {
    pretty::render_signature(sig)
}

pub fn format_expr(expr: &Expr) -> String {
    pretty::render_expr(expr)
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    depth: usize,
    paren_depth: usize,
    last_expr_height: usize,
}

impl Parser {
    fn new(tokens: Vec<Token>) -> Self {
        Self {
            tokens,
            pos: 0,
            depth: 0,
            paren_depth: 0,
            last_expr_height: 0,
        }
    }

    pub fn enter_depth(&mut self) -> Result<(), ParseError> {
        if self.depth >= MAX_PARSE_DEPTH {
            return self.err(format!(
                "maximum nesting depth ({MAX_PARSE_DEPTH}) exceeded"
            ));
        }
        self.depth += 1;
        Ok(())
    }

    pub fn check_depth(&self, total: usize) -> Result<(), ParseError> {
        if total > MAX_PARSE_DEPTH {
            return self.err(format!(
                "maximum nesting depth ({MAX_PARSE_DEPTH}) exceeded"
            ));
        }
        Ok(())
    }

    pub fn exit_depth(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    pub fn u128_to_i128(&self, n: u128, span: Span) -> Result<i128, ParseError> {
        i128::try_from(n).map_err(|_| ParseError {
            line: span.line,
            col: span.col,
            message: format!("integer literal `{n}` exceeds signed 128-bit literal range"),
        })
    }

    pub fn neg_u128_to_i128(&self, n: u128, span: Span) -> Result<i128, ParseError> {
        let min_mag = i128::MIN.unsigned_abs();
        if n == min_mag {
            return Ok(i128::MIN);
        }
        i128::try_from(n)
            .ok()
            .and_then(i128::checked_neg)
            .ok_or_else(|| ParseError {
                line: span.line,
                col: span.col,
                message: format!("integer literal `-{n}` exceeds signed 128-bit literal range"),
            })
    }

    pub fn peek(&self) -> &Token {
        self.tokens
            .get(self.pos)
            .unwrap_or_else(|| &self.tokens[self.tokens.len() - 1])
    }

    pub fn peek_kind(&self) -> &TokenKind {
        &self.peek().kind
    }

    pub fn peek_non_newline_kind(&self) -> &TokenKind {
        let mut idx = self.pos;
        while let Some(t) = self.tokens.get(idx) {
            if t.kind != TokenKind::Newline {
                return &t.kind;
            }
            idx += 1;
        }
        &TokenKind::Eof
    }

    pub fn advance(&mut self) -> Token {
        let tok = self.peek().clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    pub fn skip_newlines(&mut self) {
        while *self.peek_kind() == TokenKind::Newline {
            self.advance();
        }
    }

    pub fn err<T>(&self, message: impl Into<String>) -> Result<T, ParseError> {
        let sp = self.peek().span;
        Err(ParseError {
            line: sp.line,
            col: sp.col,
            message: message.into(),
        })
    }

    pub fn consume(&mut self, expected: &TokenKind, label: &str) -> Result<Span, ParseError> {
        if self.peek_kind() == expected {
            Ok(self.advance().span)
        } else {
            self.err(format!("expected {label}, found `{:?}`", self.peek_kind()))
        }
    }

    pub fn expect_ident(&mut self, label: &str) -> Result<(String, Span), ParseError> {
        match self.peek_kind().clone() {
            TokenKind::Ident(s) => {
                let sp = self.advance().span;
                Ok((s, sp))
            }
            other => self.err(format!("expected {label}, found `{other:?}`")),
        }
    }

    pub fn take_mode(&mut self) -> ParamMode {
        match self.peek_kind() {
            TokenKind::Read => {
                self.advance();
                ParamMode::Read
            }
            TokenKind::Edit => {
                self.advance();
                ParamMode::Edit
            }
            TokenKind::Take => {
                self.advance();
                ParamMode::Take
            }
            _ => ParamMode::Read,
        }
    }

    fn parse_module(&mut self) -> Result<Module, ParseError> {
        let mut items = Vec::new();
        self.skip_newlines();
        while *self.peek_kind() != TokenKind::Eof {
            items.push(self.parse_decl()?);
            self.skip_newlines();
        }
        Ok(Module { items })
    }
}
