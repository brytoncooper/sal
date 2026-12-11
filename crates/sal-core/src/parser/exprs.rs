use super::{ParseError, Parser};
use crate::ast::{BinOp, CallArg, Expr, Span, UnaryOp};
use crate::lexer::TokenKind;

pub(super) const UNARY_PRECEDENCE: u8 = 10;
pub(super) const POSTFIX_PRECEDENCE: u8 = 11;

pub(super) fn binary_precedence(op: BinOp) -> u8 {
    match op {
        BinOp::Or => 1,
        BinOp::And => 2,
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => 3,
        BinOp::BitOr => 4,
        BinOp::BitXor => 5,
        BinOp::BitAnd => 6,
        BinOp::Shl | BinOp::Shr => 7,
        BinOp::Add | BinOp::Sub => 8,
        BinOp::Mul | BinOp::Div | BinOp::Rem => 9,
    }
}

impl Parser {
    fn parse_args(&mut self) -> Result<Vec<CallArg>, ParseError> {
        self.consume(&TokenKind::LParen, "`(`")?;
        self.paren_depth += 1;
        let mut args = Vec::new();
        let mut max_h = 0_usize;
        self.skip_newlines();
        if !matches!(self.peek_kind(), TokenKind::RParen) {
            loop {
                self.skip_newlines();
                let sp = self.peek().span;
                let has_prefix_mode = matches!(
                    self.peek_kind(),
                    TokenKind::Read | TokenKind::Edit | TokenKind::Take
                );
                let mut mode = self.take_mode();

                // Named arg: `field: expr` or `field: take expr`
                let name = if matches!(self.peek_kind(), TokenKind::Ident(_))
                    && self
                        .tokens
                        .get(self.pos + 1)
                        .is_some_and(|t| t.kind == TokenKind::Colon)
                {
                    let (n, _) = self.expect_ident("argument name")?;
                    self.advance(); // `:`
                    self.skip_newlines();
                    if matches!(
                        self.peek_kind(),
                        TokenKind::Read | TokenKind::Edit | TokenKind::Take
                    ) {
                        if has_prefix_mode {
                            return self.err("duplicate parameter mode qualifier in named argument");
                        }
                        mode = self.take_mode();
                    }
                    Some(n)
                } else {
                    None
                };

                let expr = self.parse_expr()?;
                max_h = max_h.max(self.last_expr_height);
                args.push(CallArg {
                    mode,
                    name,
                    expr,
                    span: sp,
                });
                self.skip_newlines();
                if matches!(self.peek_kind(), TokenKind::Comma) {
                    self.advance();
                    self.skip_newlines();
                    if matches!(self.peek_non_newline_kind(), TokenKind::RParen) {
                        break;
                    }
                } else {
                    break;
                }
            }
        }
        self.paren_depth = self.paren_depth.saturating_sub(1);
        self.consume(&TokenKind::RParen, "`)`")?;
        self.last_expr_height = max_h;
        Ok(args)
    }

    /// `[e0, e1, ...]`; newlines and a trailing comma are allowed inside the brackets.
    fn parse_array_lit(&mut self) -> Result<Expr, ParseError> {
        let span = self.consume(&TokenKind::LBracket, "`[`")?;
        self.paren_depth += 1;
        let mut elements = Vec::new();
        let mut max_h = 0_usize;
        self.skip_newlines();
        while !matches!(self.peek_kind(), TokenKind::RBracket) {
            elements.push(self.parse_expr()?);
            max_h = max_h.max(self.last_expr_height);
            self.skip_newlines();
            if !matches!(self.peek_kind(), TokenKind::Comma) {
                break;
            }
            self.advance();
            self.skip_newlines();
        }
        self.paren_depth = self.paren_depth.saturating_sub(1);
        self.consume(&TokenKind::RBracket, "`]` to close the array literal")?;
        self.last_expr_height = max_h.saturating_add(1);
        Ok(Expr::ArrayLit { elements, span })
    }

    // @sace-calls parse_if_expr
    // @sace-calls parse_match_expr
    // @sace-calls parse_array_lit
    // @sace-calls qualified_tail
    fn parse_primary(&mut self) -> Result<Expr, ParseError> {
        match self.peek_kind().clone() {
            TokenKind::Int(n) => {
                let sp = self.advance().span;
                self.last_expr_height = 1;
                Ok(Expr::IntLit(self.u128_to_i128(n, sp)?, sp))
            }
            TokenKind::Float(f, raw) => {
                let sp = self.advance().span;
                self.last_expr_height = 1;
                Ok(Expr::FloatLit(f, raw, sp))
            }
            TokenKind::True => {
                let sp = self.advance().span;
                self.last_expr_height = 1;
                Ok(Expr::BoolLit(true, sp))
            }
            TokenKind::False => {
                let sp = self.advance().span;
                self.last_expr_height = 1;
                Ok(Expr::BoolLit(false, sp))
            }
            TokenKind::Str(s) => {
                let sp = self.advance().span;
                self.last_expr_height = 1;
                Ok(Expr::StrLit(s, sp))
            }
            TokenKind::Old => {
                let sp = self.advance().span;
                self.consume(&TokenKind::LParen, "`(`")?;
                self.paren_depth += 1;
                self.skip_newlines();
                let inner = self.parse_expr()?;
                let next_h = self.last_expr_height.saturating_add(1);
                self.skip_newlines();
                self.paren_depth = self.paren_depth.saturating_sub(1);
                self.consume(&TokenKind::RParen, "`)`")?;
                self.check_depth(self.depth.saturating_add(next_h))?;
                self.last_expr_height = next_h;
                Ok(Expr::Old {
                    expr: Box::new(inner),
                    span: sp,
                })
            }
            TokenKind::Ident(name) => {
                let sp = self.advance().span;
                let name = self.qualified_tail(name)?;
                // @sace-calls parse_call_type_args
                let type_args = self.parse_call_type_args()?;
                if type_args.is_some() || matches!(self.peek_kind(), TokenKind::LParen) {
                    let args = self.parse_args()?;
                    let next_h = self.last_expr_height.saturating_add(1);
                    self.check_depth(self.depth.saturating_add(next_h))?;
                    self.last_expr_height = next_h;
                    let type_args = type_args.unwrap_or_default();
                    Ok(Expr::Call { callee: name, args, span: sp, type_args })
                } else {
                    self.last_expr_height = 1;
                    Ok(Expr::Var(name, sp))
                }
            }
            TokenKind::If | TokenKind::Match => {
                let saved_parens = std::mem::take(&mut self.paren_depth);
                let expr = if matches!(self.peek_kind(), TokenKind::If) {
                    self.parse_if_expr()
                } else {
                    self.parse_match_expr()
                };
                self.paren_depth = saved_parens;
                self.last_expr_height = 1;
                expr
            }
            TokenKind::LBracket => self.parse_array_lit(),
            TokenKind::LParen => {
                self.advance();
                self.paren_depth += 1;
                self.skip_newlines();
                let inner = self.parse_expr()?;
                self.skip_newlines();
                self.paren_depth = self.paren_depth.saturating_sub(1);
                self.consume(&TokenKind::RParen, "`)`")?;
                Ok(inner)
            }
            other => self.err(format!("expected expression, found `{other:?}`")),
        }
    }

    /// True at a unit suffix: `Cents`, or a qualified path whose last segment is
    /// capitalised (`money::Cents`).
    fn at_unit_suffix(&self) -> bool {
        let mut idx = self.pos;
        while let Some(TokenKind::Ident(segment)) = self.tokens.get(idx).map(|t| &t.kind) {
            if matches!(self.tokens.get(idx + 1).map(|t| &t.kind), Some(TokenKind::ColonColon)) {
                idx += 2;
                continue;
            }
            return segment.chars().next().is_some_and(|c| c.is_ascii_uppercase());
        }
        false
    }

    fn parse_postfix(&mut self, initial: Option<Expr>) -> Result<Expr, ParseError> {
        let mut expr = match initial {
            Some(e) => {
                self.last_expr_height = 1;
                e
            }
            None => self.parse_primary()?,
        };
        let mut height = self.last_expr_height;
        loop {
            match self.peek_kind() {
                TokenKind::Dot => {
                    let sp = self.advance().span;
                    let (field, _) = self.expect_ident("field or method name")?;
                    if matches!(self.peek_kind(), TokenKind::LParen) {
                        let args = self.parse_args()?;
                        height = height.max(self.last_expr_height).saturating_add(1);
                        self.check_depth(self.depth.saturating_add(height))?;
                        expr = Expr::MethodCall {
                            receiver: Box::new(expr),
                            method: field,
                            args,
                            span: sp,
                        };
                    } else {
                        height = height.saturating_add(1);
                        self.check_depth(self.depth.saturating_add(height))?;
                        expr = Expr::FieldAccess {
                            base: Box::new(expr),
                            field,
                            span: sp,
                        };
                    }
                }
                TokenKind::As => {
                    height = height.saturating_add(1);
                    self.check_depth(self.depth.saturating_add(height))?;
                    let sp = self.advance().span;
                    let ty = self.parse_type()?;
                    expr = Expr::Cast {
                        expr: Box::new(expr),
                        ty,
                        span: sp,
                    };
                }
                // Unit suffix on the same line: e.g. `100 Cents`, `amount money::Cents`
                // @sace-calls at_unit_suffix
                TokenKind::Ident(_) if self.at_unit_suffix() => {
                    height = height.saturating_add(1);
                    self.check_depth(self.depth.saturating_add(height))?;
                    let sp = self.peek().span;
                    let (first, _) = self.expect_ident("unit name")?;
                    let unit = self.qualified_tail(first)?;
                    expr = Expr::UnitWrap {
                        expr: Box::new(expr),
                        unit,
                        span: sp,
                    };
                }
                _ => break,
            }
        }
        self.last_expr_height = height;
        Ok(expr)
    }

    fn parse_unary(&mut self) -> Result<Expr, ParseError> {
        match self.peek_kind() {
            TokenKind::Minus => {
                let sp = self.advance().span;
                if let TokenKind::Int(n) = *self.peek_kind() {
                    self.advance();
                    let neg = self.neg_u128_to_i128(n, sp)?;
                    return self.parse_postfix(Some(Expr::IntLit(neg, sp)));
                }
                self.enter_depth()?;
                let expr = self.parse_unary();
                self.exit_depth();
                let expr = expr?;
                let next_h = self.last_expr_height.saturating_add(1);
                self.check_depth(self.depth.saturating_add(next_h))?;
                self.last_expr_height = next_h;
                Ok(Expr::Unary {
                    op: UnaryOp::Neg,
                    expr: Box::new(expr),
                    span: sp,
                })
            }
            TokenKind::Not | TokenKind::Tilde => {
                let op = if matches!(self.peek_kind(), TokenKind::Not) {
                    UnaryOp::Not
                } else {
                    UnaryOp::BitNot
                };
                let sp = self.advance().span;
                self.enter_depth()?;
                let expr = self.parse_unary();
                self.exit_depth();
                let expr = expr?;
                let next_h = self.last_expr_height.saturating_add(1);
                self.check_depth(self.depth.saturating_add(next_h))?;
                self.last_expr_height = next_h;
                Ok(Expr::Unary {
                    op,
                    expr: Box::new(expr),
                    span: sp,
                })
            }
            TokenKind::Try => {
                let sp = self.advance().span;
                self.enter_depth()?;
                let inner = self.parse_unary();
                self.exit_depth();
                let inner = inner?;
                let next_h = self.last_expr_height.saturating_add(1);
                self.check_depth(self.depth.saturating_add(next_h))?;
                self.last_expr_height = next_h;
                Ok(Expr::Try {
                    expr: Box::new(inner),
                    span: sp,
                })
            }
            _ => self.parse_postfix(None),
        }
    }

    fn parse_or(&mut self) -> Result<Expr, ParseError> {
        // @sace-calls binary_precedence
        fn map_binop(kind: &TokenKind) -> Option<BinOp> {
            match kind {
                TokenKind::Or => Some(BinOp::Or),
                TokenKind::And => Some(BinOp::And),
                TokenKind::EqEq => Some(BinOp::Eq),
                TokenKind::NotEq => Some(BinOp::Ne),
                TokenKind::Lt => Some(BinOp::Lt),
                TokenKind::LtEq => Some(BinOp::Le),
                TokenKind::Gt => Some(BinOp::Gt),
                TokenKind::GtEq => Some(BinOp::Ge),
                TokenKind::Plus => Some(BinOp::Add),
                TokenKind::Minus => Some(BinOp::Sub),
                TokenKind::Star => Some(BinOp::Mul),
                TokenKind::Slash => Some(BinOp::Div),
                TokenKind::Percent => Some(BinOp::Rem),
                TokenKind::Amp => Some(BinOp::BitAnd),
                TokenKind::Pipe => Some(BinOp::BitOr),
                TokenKind::Caret => Some(BinOp::BitXor),
                TokenKind::Shl => Some(BinOp::Shl),
                TokenKind::Shr => Some(BinOp::Shr),
                _ => None,
            }
        }
        let first = self.parse_unary()?;
        let mut operands = vec![(first, self.last_expr_height)];
        let mut ops: Vec<(BinOp, u8, Span)> = Vec::new();
        loop {
            let op = if let Some(op) = map_binop(self.peek_kind()) {
                op
            } else if *self.peek_kind() == TokenKind::Newline
                && let Some(op) = map_binop(self.peek_non_newline_kind())
                && (op != BinOp::Sub || self.paren_depth > 0)
            {
                self.skip_newlines();
                op
            } else {
                break;
            };
            let prec = binary_precedence(op);
            let sp = self.advance().span;
            while ops.last().is_some_and(|&(_, top_prec, _)| top_prec >= prec) {
                if let Some((prev_op, _, prev_sp)) = ops.pop()
                    && let (Some((rhs, rh)), Some((lhs, lh))) = (operands.pop(), operands.pop())
                {
                    let next_h = lh.max(rh).saturating_add(1);
                    self.check_depth(self.depth.saturating_add(next_h))?;
                    operands.push((
                        Expr::Binary {
                            op: prev_op,
                            lhs: Box::new(lhs),
                            rhs: Box::new(rhs),
                            span: prev_sp,
                        },
                        next_h,
                    ));
                }
            }
            self.check_depth(self.depth.saturating_add(ops.len()).saturating_add(1))?;
            ops.push((op, prec, sp));
            self.skip_newlines();
            let rhs = self.parse_unary()?;
            operands.push((rhs, self.last_expr_height));
        }
        while let Some((prev_op, _, prev_sp)) = ops.pop() {
            if let (Some((rhs, rh)), Some((lhs, lh))) = (operands.pop(), operands.pop()) {
                let next_h = lh.max(rh).saturating_add(1);
                self.check_depth(self.depth.saturating_add(next_h))?;
                operands.push((
                    Expr::Binary {
                        op: prev_op,
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                        span: prev_sp,
                    },
                    next_h,
                ));
            }
        }
        match operands.pop() {
            Some((expr, h)) => {
                self.last_expr_height = h;
                Ok(expr)
            }
            None => self.err("expected expression"),
        }
    }

    pub fn parse_expr(&mut self) -> Result<Expr, ParseError> {
        self.enter_depth()?;
        let res = self.parse_or();
        self.exit_depth();
        res
    }
}
