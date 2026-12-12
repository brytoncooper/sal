//! A minimal SMT-LIB s-expression reader (solver responses, models, and the encoder's own
//! output for the in-process term evaluator).

/// One s-expression: an atom (symbol, numeral, `#b..` / `#x..` literal, `|quoted|` symbol, or
/// `"string"` with its quotes) or a list.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Sx {
    Atom(String),
    List(Vec<Sx>),
}

impl Sx {
    #[must_use]
    pub fn atom(&self) -> Option<&str> {
        if let Self::Atom(a) = self { Some(a) } else { None }
    }

    #[must_use]
    pub fn list(&self) -> Option<&[Sx]> {
        if let Self::List(l) = self { Some(l) } else { None }
    }

    /// The head symbol of a list (`(head ..)`).
    #[must_use]
    pub fn head(&self) -> Option<&str> {
        self.list().and_then(|l| l.first()).and_then(Self::atom)
    }
}

/// Splits `text` into tokens: `(`, `)`, quoted strings / symbols, and plain atoms (`;`
/// comments are skipped).
fn sx_tokens(text: &str) -> Result<Vec<String>, String> {
    let mut out = Vec::new();
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '(' | ')' => out.push(c.to_string()),
            ';' => {
                for n in chars.by_ref() {
                    if n == '\n' {
                        break;
                    }
                }
            }
            '"' | '|' => {
                let mut tok = c.to_string();
                loop {
                    let Some(n) = chars.next() else { return Err(format!("unterminated {c}")) };
                    tok.push(n);
                    if n == c {
                        if c == '"' && chars.peek() == Some(&'"') {
                            tok.push('"');
                            chars.next();
                            continue;
                        }
                        break;
                    }
                }
                out.push(tok);
            }
            c if c.is_whitespace() => {}
            c => {
                let mut tok = c.to_string();
                while let Some(&n) = chars.peek() {
                    if n.is_whitespace() || n == '(' || n == ')' || n == ';' {
                        break;
                    }
                    tok.push(n);
                    chars.next();
                }
                out.push(tok);
            }
        }
    }
    Ok(out)
}

/// Parses every top-level s-expression of `text`.
///
/// # Errors
/// Unbalanced parentheses or an unterminated string.
// @sace-calls sx_tokens
pub fn parse_sx(text: &str) -> Result<Vec<Sx>, String> {
    let mut stack: Vec<Vec<Sx>> = vec![Vec::new()];
    for tok in sx_tokens(text)? {
        match tok.as_str() {
            "(" => stack.push(Vec::new()),
            ")" => {
                let done = stack.pop().ok_or("unbalanced `)`")?;
                stack.last_mut().ok_or("unbalanced `)`")?.push(Sx::List(done));
            }
            _ => stack.last_mut().ok_or("unbalanced input")?.push(Sx::Atom(tok)),
        }
    }
    match (stack.pop(), stack.is_empty()) {
        (Some(top), true) => Ok(top),
        _ => Err("unbalanced `(`".to_string()),
    }
}

/// Renders an s-expression back to SMT-LIB text.
#[must_use]
pub fn sx_text(sx: &Sx) -> String {
    match sx {
        Sx::Atom(a) => a.clone(),
        Sx::List(l) => format!("({})", l.iter().map(sx_text).collect::<Vec<_>>().join(" ")),
    }
}
