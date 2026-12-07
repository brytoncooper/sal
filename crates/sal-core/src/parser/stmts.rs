use super::{ParseError, Parser};
use crate::ast::{MatchArm, Pattern, Span, Stmt};
use crate::lexer::TokenKind;

impl Parser {
        fn parse_pattern(&mut self) -> Result<Pattern, ParseError> {
        match self.peek_kind().clone() {
            TokenKind::Ident(s) if s == "_" => {
                self.advance();
                Ok(Pattern::Wildcard)
            }
            TokenKind::Ident(name) => {
                self.advance();
                let mut bindings = Vec::new();
                if matches!(self.peek_kind(), TokenKind::LParen) {
                    self.advance();
                    if !matches!(self.peek_kind(), TokenKind::RParen) {
                        loop {
                            let (b, _) = self.expect_ident("pattern binding")?;
                            bindings.push(b);
                            if matches!(self.peek_kind(), TokenKind::Comma) {
                                self.advance();
                            } else {
                                break;
                            }
                        }
                    }
                    self.consume(&TokenKind::RParen, "`)`")?;
                }
                Ok(Pattern::Variant { name, bindings })
            }
            TokenKind::Int(n) => {
                let sp = self.advance().span;
                Ok(Pattern::Int(self.u128_to_i128(n, sp)?))
            }
            TokenKind::Minus => {
                let sp = self.advance().span;
                match self.peek_kind().clone() {
                    TokenKind::Int(n) => {
                        self.advance();
                        Ok(Pattern::Int(self.neg_u128_to_i128(n, sp)?))
                    }
                    other => self.err(format!(
                        "expected integer literal after `-` in pattern, found `{other:?}`"
                    )),
                }
            }
            TokenKind::True => {
                self.advance();
                Ok(Pattern::Bool(true))
            }
            TokenKind::False => {
                self.advance();
                Ok(Pattern::Bool(false))
            }
            other => self.err(format!("expected match pattern, found `{other:?}`")),
        }
    }

    fn parse_let(&mut self) -> Result<Stmt, ParseError> {
        let span = self.consume(&TokenKind::Let, "`let`")?;
        let mutable = if matches!(self.peek_kind(), TokenKind::Mut) {
            self.advance();
            true
        } else {
            false
        };
        let (name, _) = self.expect_ident("variable name")?;
        let ty = if matches!(self.peek_kind(), TokenKind::Colon) {
            self.advance();
            Some(self.parse_type()?)
        } else {
            None
        };
        self.consume(&TokenKind::Eq, "`=`")?;
        let value = self.parse_expr()?;
        Ok(Stmt::Let {
            mutable,
            name,
            ty,
            value,
            span,
        })
    }

    fn parse_return(&mut self) -> Result<Stmt, ParseError> {
        let span = self.consume(&TokenKind::Return, "`return`")?;
        if matches!(
            self.peek_kind(),
            TokenKind::Newline
                | TokenKind::End
                | TokenKind::Else
                | TokenKind::Case
                | TokenKind::Eof
        ) {
            Ok(Stmt::Return { value: None, span })
        } else {
            let expr = self.parse_expr()?;
            Ok(Stmt::Return {
                value: Some(expr),
                span,
            })
        }
    }

        pub fn parse_if_chain(&mut self, span: Span) -> Result<Stmt, ParseError> {
        self.enter_depth()?;
        let cond = self.parse_expr()?;
        let then_body = self.parse_block(&[TokenKind::Else, TokenKind::End])?;
        let else_body = if matches!(self.peek_kind(), TokenKind::Else) {
            self.advance();
            if matches!(self.peek_kind(), TokenKind::If) {
                let elif_span = self.advance().span;
                vec![self.parse_if_chain(elif_span)?]
            } else {
                self.parse_block(&[TokenKind::End])?
            }
        } else {
            Vec::new()
        };
        self.exit_depth();
        Ok(Stmt::If {
            cond,
            then_body,
            else_body,
            span,
        })
    }

    fn parse_if(&mut self) -> Result<Stmt, ParseError> {
        let span = self.consume(&TokenKind::If, "`if`")?;
        let stmt = self.parse_if_chain(span)?;
        self.consume(&TokenKind::End, "`end`")?;
        Ok(stmt)
    }

    fn parse_while(&mut self) -> Result<Stmt, ParseError> {
        let span = self.consume(&TokenKind::While, "`while`")?;
        let cond = self.parse_expr()?;
        let body = self.parse_block(&[TokenKind::End])?;
        self.consume(&TokenKind::End, "`end`")?;
        Ok(Stmt::While { cond, body, span })
    }

    fn parse_match(&mut self) -> Result<Stmt, ParseError> {
        let span = self.consume(&TokenKind::Match, "`match`")?;
        let scrutinee = self.parse_expr()?;
        self.skip_newlines();
        let mut arms = Vec::new();
        while !matches!(self.peek_kind(), TokenKind::End | TokenKind::Eof) {
            let arm_span = self.peek().span;
            let pattern = match self.peek_kind() {
                TokenKind::Case => {
                    self.advance();
                    self.parse_pattern()?
                }
                TokenKind::Else => {
                    self.advance();
                    Pattern::Wildcard
                }
                other => {
                    return self.err(format!(
                        "expected `case <pattern>` or `else` in `match`, found `{other:?}`"
                    ));
                }
            };
            let body = self.parse_block(&[TokenKind::Case, TokenKind::Else, TokenKind::End])?;
            arms.push(MatchArm {
                pattern,
                body,
                span: arm_span,
            });
            self.skip_newlines();
        }
        self.consume(&TokenKind::End, "`end`")?;
        Ok(Stmt::Match {
            scrutinee,
            arms,
            span,
        })
    }

    fn parse_stmt(&mut self) -> Result<Stmt, ParseError> {
        match self.peek_kind() {
            TokenKind::Let => self.parse_let(),
            TokenKind::If => self.parse_if(),
            TokenKind::While => self.parse_while(),
            TokenKind::Match => self.parse_match(),
            TokenKind::Return => self.parse_return(),
            _ => {
                let expr = self.parse_expr()?;
                let span = expr.span();
                if matches!(self.peek_kind(), TokenKind::Eq) {
                    self.advance();
                    let value = self.parse_expr()?;
                    Ok(Stmt::Assign {
                        target: expr,
                        value,
                        span,
                    })
                } else {
                    Ok(Stmt::Expr { expr, span })
                }
            }
        }
    }

        pub fn parse_block(&mut self, terminators: &[TokenKind]) -> Result<Vec<Stmt>, ParseError> {
        self.enter_depth()?;
        let mut stmts = Vec::new();
        self.skip_newlines();
        while !matches!(self.peek_kind(), TokenKind::Eof)
            && !terminators.contains(self.peek_kind())
        {
            stmts.push(self.parse_stmt()?);
            self.skip_newlines();
        }
        self.exit_depth();
        Ok(stmts)
    }
}
