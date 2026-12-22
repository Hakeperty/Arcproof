//! Text to tree. SPEC.md has the grammar.

use crate::ast::*;
use crate::bigint::Int;

/// Enough for any program written by a person, and little enough that the compiler's own recursion stays small.
const DEEPEST: u32 = 100;
pub const LONGEST: usize = 1 << 20;

#[derive(Clone, Debug, PartialEq)]
enum Token {
    Word(String),
    Num(Int),
    Text(String),
    Sign(&'static str),
    End,
}

const SIGNS: [&str; 26] = [
    "->", "==", "!=", "<=", ">=", "&&", "||", "(", ")", "{", "}", ",", ";", ":", "=", "<", ">", "+", "-", "*", "/", "%", "!", "&", "[", "]",
];
const RESERVED: [&str; 32] = [
    "fn", "requires", "ensures", "let", "mut", "if", "else", "return", "print", "true", "false", "and", "or", "not", "implies", "as",
    "bool", "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "while", "invariant", "decreases", // and words that later versions need
    "forall", "match", "struct", "enum",
];

const NO_PREFIX: &str = "`use math;` brings all functions of the library: call them by their own name, as in `max_i64(1, 2)`. The path of a file goes in quotes";

fn tokens(src: &str) -> Result<Vec<(Token, Pos)>, Problem> {
    if src.len() > LONGEST {
        return Err(problem("AP0002", Pos(1, 1), "this file is larger than 1 MB", "split the program into smaller files"));
    }
    let chars: Vec<char> = src.chars().collect();
    let (mut out, mut i, mut line, mut start) = (Vec::new(), 0, 1, 0);
    while i < chars.len() {
        let c = chars[i];
        let pos = Pos(line, (i - start) as u32 + 1);
        let end = |ok: fn(&char) -> bool| i + chars[i..].iter().take_while(|c| ok(c)).count();
        if c == '\n' {
            line += 1;
            i += 1;
            start = i;
        } else if c.is_ascii_whitespace() {
            i += 1;
        } else if chars[i..].starts_with(&['/', '/']) {
            i = end(|c| *c != '\n');
        } else if c.is_ascii_alphabetic() || c == '_' {
            let to = end(|c| c.is_ascii_alphanumeric() || *c == '_');
            out.push((Token::Word(chars[i..to].iter().collect()), pos));
            i = to;
        } else if c.is_ascii_digit() {
            let to = end(|c| c.is_ascii_alphanumeric() || *c == '_');
            let digits: String = chars[i..to].iter().filter(|c| **c != '_').collect();
            if chars[i..to].split(|c| *c == '_').any(|part| part.is_empty()) {
                return Err(problem("AP0001", pos, "`_` in a number goes between two digits", "write it like `1_000_000`"));
            }
            if chars.get(to) == Some(&'.') {
                return Err(problem("AP0001", pos, "numbers with a decimal point are not in ArcProof", "count in a smaller unit, such as cents instead of euros"));
            }
            if !digits.bytes().all(|b| b.is_ascii_digit()) {
                return Err(problem("AP0001", pos, "this is not a number", "write it in decimal digits; put a type after a name, as in `let n: u8 = 5;`"));
            }
            if digits.len() > 40 {
                return Err(problem("AP0105", pos, "this number is too large for every type", ""));
            }
            out.push((Token::Num(Int::parse(&digits)), pos));
            i = to;
        } else if c == '"' {
            let mut text = String::new();
            i += 1;
            loop {
                match (chars.get(i), chars.get(i + 1)) {
                    (Some('"'), _) => break,
                    (Some('\\'), Some(e)) => {
                        text.push(match e {
                            'n' => '\n',
                            't' => '\t',
                            '"' | '\\' => *e,
                            _ => return Err(problem("AP0001", Pos(line, (i - start) as u32 + 1), "unknown escape in a text", "use \\n, \\t, \\\" or \\\\")),
                        });
                        i += 2;
                    }
                    (None | Some('\n'), _) => return Err(problem("AP0001", pos, "this text has no closing \"", "")),
                    (Some(c), _) => {
                        text.push(*c);
                        i += 1;
                    }
                }
            }
            i += 1;
            out.push((Token::Text(text), pos));
        } else if chars[i..].starts_with(&[':', ':']) {
            return Err(problem("AP0001", pos, "unexpected `::`", NO_PREFIX));
        } else if let Some(s) = SIGNS.iter().find(|s| chars[i..].iter().take(s.len()).copied().eq(s.chars())) {
            out.push((Token::Sign(s), pos));
            i += s.len();
        } else {
            let hint = match c {
                '?' => "write `if test { a } else { b }`",
                '.' => NO_PREFIX,
                '\'' => "a text goes in double quotes, as in \"text\"",
                _ => "",
            };
            return Err(problem("AP0001", pos, format!("unexpected character {c:?}"), hint));
        }
    }
    out.push((Token::End, Pos(line, (i - start) as u32 + 1)));
    Ok(out)
}

struct Parser {
    tokens: Vec<(Token, Pos)>,
    at: usize,
    depth: u32,
}

type Parsed<T> = Result<T, Problem>;

fn show(t: &Token) -> String {
    match t {
        Token::Word(w) => format!("`{w}`"),
        Token::Num(n) => format!("`{n}`"),
        Token::Text(_) => "a text".into(),
        Token::Sign(s) => format!("`{s}`"),
        Token::End => "the end of the file".into(),
    }
}

impl Parser {
    fn peek(&self) -> &Token {
        &self.tokens[self.at].0
    }

    fn pos(&self) -> Pos {
        self.tokens[self.at].1
    }

    fn next(&mut self) -> Token {
        let t = self.peek().clone();
        self.at = (self.at + 1).min(self.tokens.len() - 1);
        t
    }

    fn sees(&self, s: &str) -> bool {
        match self.peek() {
            Token::Word(w) => w == s,
            Token::Sign(w) => *w == s,
            _ => false,
        }
    }

    fn take(&mut self, s: &str) -> bool {
        let yes = self.sees(s);
        if yes {
            self.next();
        }
        yes
    }

    fn wrong<T>(&self, wanted: &str) -> Parsed<T> {
        let hint = match self.peek() {
            Token::Sign("&&") => "write `and`",
            Token::Sign("||") => "write `or`",
            Token::Sign("!") => "write `not`",
            Token::Word(w) if ["import", "include", "from", "mod", "use"].contains(&w.as_str()) => {
                "at the top of the file, write `use math;` for the library or `use \"shapes.arcp\";` for a file"
            }
            Token::Word(w) if w == "not" => "put it in parentheses, as in `a == (not b)`",
            Token::Word(w) if ["forall", "match", "struct", "enum", "for", "loop"].contains(&w.as_str()) => {
                "this version does not have it yet"
            }
            _ => "",
        };
        Err(problem("AP0001", self.pos(), format!("expected {wanted}, found {}", show(self.peek())), hint))
    }

    fn expect(&mut self, s: &str) -> Parsed<()> {
        if self.take(s) { Ok(()) } else { self.wrong(&format!("`{s}`")) }
    }

    fn name(&mut self) -> Parsed<(String, Pos)> {
        let pos = self.pos();
        match self.peek().clone() {
            Token::Word(w) if !RESERVED.contains(&w.as_str()) => {
                self.next();
                Ok((w, pos))
            }
            _ => self.wrong("a name"),
        }
    }

    fn ty(&mut self) -> Parsed<Ty> {
        if let Token::Word(w) = self.peek() {
            if let Some(ty) = Ty::named(w) {
                self.next();
                return Ok(ty);
            }
        }
        self.wrong("a type (bool, i8 to i64, u8 to u64)")
    }

    fn deeper<T>(&mut self, f: impl FnOnce(&mut Self) -> Parsed<T>) -> Parsed<T> {
        if self.depth == DEEPEST {
            return Err(problem("AP0002", self.pos(), format!("more than {DEEPEST} levels inside each other"), "give parts a name with `let`, or move them to a function"));
        }
        self.depth += 1;
        let r = f(self);
        self.depth -= 1;
        r
    }

    fn function(&mut self) -> Parsed<Function> {
        self.expect("fn")?;
        let (name, pos) = self.name()?;
        self.expect("(")?;
        let mut params = Vec::new();
        while !self.take(")") {
            let (n, p) = self.name()?;
            self.expect(":")?;
            params.push((n, self.ty()?, p));
            if !self.sees(")") {
                self.expect(",")?;
            }
        }
        let result = if self.take("->") {
            if !self.sees("(") {
                return Err(problem("AP0001", self.pos(), "the result needs a name", "write `-> (result: i32)`, so that `ensures` can talk about it"));
            }
            self.expect("(")?;
            let (n, p) = self.name()?;
            self.expect(":")?;
            let ty = self.ty()?;
            self.expect(")")?;
            Some((n, ty, p))
        } else {
            None
        };
        let (mut requires, mut ensures) = (Vec::new(), Vec::new());
        loop {
            if self.take("requires") {
                requires.push(self.expr()?);
            } else if self.take("ensures") {
                ensures.push(self.expr()?);
            } else {
                break;
            }
        }
        Ok(Function { name, pos, params, result, requires, ensures, body: self.block()? })
    }

    fn block(&mut self) -> Parsed<Block> {
        self.deeper(|p| {
            p.expect("{")?;
            let mut out = Vec::new();
            while !p.take("}") {
                out.push(p.statement()?);
            }
            Ok(out)
        })
    }

    fn statement(&mut self) -> Parsed<Stmt> {
        let pos = self.pos();
        if self.sees("use") && matches!(self.tokens.get(self.at + 1), Some((Token::Word(_) | Token::Text(_), _))) {
            return self.wrong("a statement");
        }
        let kind = if self.take("let") {
            let mutable = self.take("mut");
            let (name, _) = self.name()?;
            let ty = if self.take(":") { Some(self.ty()?) } else { None };
            self.expect("=")?;
            StmtKind::Let { name, mutable, ty, value: self.expr()? }
        } else if self.sees("if") {
            return self.branch();
        } else if self.take("while") {
            return self.repeat(pos);
        } else if self.take("return") {
            StmtKind::Return(self.expr()?)
        } else if self.take("print") {
            self.expect("(")?;
            let mut pieces = Vec::new();
            loop {
                pieces.push(if let Token::Text(t) = self.peek().clone() {
                    self.next();
                    Piece::Text(t)
                } else {
                    Piece::Value(self.expr()?)
                });
                if !self.take(",") {
                    break;
                }
            }
            self.expect(")")?;
            StmtKind::Print(pieces)
        } else if matches!(self.peek(), Token::Word(w) if !RESERVED.contains(&w.as_str())) {
            let (name, _) = self.name()?;
            self.expect("=")?;
            StmtKind::Set(name, self.expr()?)
        } else {
            return self.wrong("a statement");
        };
        self.expect(";")?;
        Ok(Stmt { pos, kind })
    }

    fn branch(&mut self) -> Parsed<Stmt> {
        let pos = self.pos();
        self.expect("if")?;
        let test = self.expr()?;
        let then = self.block()?;
        let other = if !self.take("else") {
            Vec::new()
        } else if self.sees("if") {
            vec![self.deeper(|p| p.branch())?]
        } else {
            self.block()?
        };
        Ok(Stmt { pos, kind: StmtKind::If(test, then, other) })
    }

    fn repeat(&mut self, pos: Pos) -> Parsed<Stmt> {
        let test = self.expr()?;
        let mut invariants = Vec::new();
        while self.take("invariant") {
            invariants.push(self.expr()?);
        }
        let end = self.pos();
        if !self.take("decreases") {
            if !self.sees("{") {
                return self.wrong("`invariant`, `decreases` or `{`");
            }
            let what = counts_down(&test).map_or("a number that gets smaller in every pass, as in `decreases n - k`".into(), |d| format!("`decreases {d}`, or another number that gets smaller in every pass"));
            return Err(problem("AP0111", pos, "this loop does not say why it ends", format!("add {what}")));
        }
        let decreases = self.expr()?;
        if self.sees("invariant") {
            return Err(problem("AP0001", self.pos(), "an `invariant` goes in front of `decreases`", ""));
        }
        if self.sees("decreases") {
            return Err(problem("AP0001", self.pos(), "a loop has only one `decreases`", "one number has to get smaller in every pass; a sum can count several things"));
        }
        Ok(Stmt { pos, kind: StmtKind::While { test, invariants, end, decreases, body: self.block()? } })
    }

    fn expr(&mut self) -> Parsed<Expr> {
        self.deeper(|p| {
            let left = p.either()?;
            let pos = p.pos();
            if p.take("implies") {
                let right = p.expr()?;
                return Ok(two(pos, Op::Implies, left, right));
            }
            Ok(left)
        })
    }

    /// Operators of one level, grouped to the left. A long chain is deep too, so it counts.
    fn chain(&mut self, ops: &[Op], part: fn(&mut Self) -> Parsed<Expr>) -> Parsed<Expr> {
        let mut left = part(self)?;
        let mut long = 0;
        while let Some(op) = ops.iter().find(|o| self.sees(o.text())) {
            let pos = self.pos();
            self.next();
            long += 1;
            if self.depth + long > DEEPEST {
                return Err(problem("AP0002", pos, format!("more than {DEEPEST} parts in one calculation"), "give parts a name with `let`"));
            }
            left = two(pos, *op, left, part(self)?);
        }
        Ok(left)
    }

    fn either(&mut self) -> Parsed<Expr> {
        self.chain(&[Op::Or], |p| p.chain(&[Op::And], Self::negated))
    }

    fn negated(&mut self) -> Parsed<Expr> {
        let pos = self.pos();
        if self.take("not") {
            let e = self.deeper(Self::negated)?;
            return Ok(Expr { pos, kind: ExprKind::Not(Box::new(e)), ty: Ty::Bool });
        }
        let left = self.sum()?;
        const COMPARE: [Op; 6] = [Op::Eq, Op::Ne, Op::Lt, Op::Le, Op::Gt, Op::Ge];
        let Some(op) = COMPARE.iter().find(|o| self.sees(o.text())) else { return Ok(left) };
        let pos = self.pos();
        self.next();
        let right = self.sum()?;
        if COMPARE.iter().any(|o| self.sees(o.text())) {
            return Err(problem("AP0001", self.pos(), "comparisons cannot be chained", "write `0 <= x and x < 10` instead of `0 <= x < 10`"));
        }
        Ok(two(pos, *op, left, right))
    }

    fn sum(&mut self) -> Parsed<Expr> {
        self.chain(&[Op::Add, Op::Sub], |p| p.chain(&[Op::Mul, Op::Div, Op::Rem], Self::cast))
    }

    fn cast(&mut self) -> Parsed<Expr> {
        let mut e = self.unary()?;
        while self.sees("as") {
            let pos = self.pos();
            e = self.deeper(|p| {
                p.next();
                Ok(Expr { pos, kind: ExprKind::As(Box::new(e), p.ty()?), ty: Ty::Bool })
            })?;
        }
        Ok(e)
    }

    fn unary(&mut self) -> Parsed<Expr> {
        let pos = self.pos();
        if self.take("-") {
            let e = self.deeper(Self::unary)?;
            // "-128" is one number: 128 alone does not fit an i8.
            let kind = match e.kind {
                ExprKind::Num(n) => ExprKind::Num(-&n),
                _ => ExprKind::Neg(Box::new(e)),
            };
            return Ok(Expr { pos, kind, ty: Ty::Bool });
        }
        let kind = match self.peek().clone() {
            Token::Num(n) => {
                self.next();
                ExprKind::Num(n)
            }
            Token::Word(w) if w == "true" || w == "false" => {
                self.next();
                ExprKind::Bool(w == "true")
            }
            Token::Word(w) if w == "if" => {
                self.next();
                let test = self.expr()?;
                let one = |p: &mut Self| {
                    p.expect("{")?;
                    let e = p.expr()?;
                    p.expect("}")?;
                    Ok(e)
                };
                let then = one(self)?;
                if !self.sees("else") {
                    return self.wrong("`else`: an `if` that gives a value needs both sides");
                }
                self.next();
                let other = if self.sees("if") { self.deeper(Self::unary)? } else { one(self)? };
                ExprKind::If(Box::new(test), Box::new(then), Box::new(other))
            }
            Token::Sign("(") => {
                self.next();
                let e = self.expr()?;
                self.expect(")")?;
                return Ok(e);
            }
            Token::Word(w) if !RESERVED.contains(&w.as_str()) => {
                self.next();
                if self.take("(") {
                    let mut args = Vec::new();
                    while !self.take(")") {
                        args.push(self.expr()?);
                        if !self.sees(")") {
                            self.expect(",")?;
                        }
                    }
                    ExprKind::Call(w, args)
                } else {
                    ExprKind::Name(w)
                }
            }
            _ => return self.wrong("a value"),
        };
        Ok(Expr { pos, kind, ty: Ty::Bool })
    }
}

fn two(pos: Pos, op: Op, a: Expr, b: Expr) -> Expr {
    Expr { pos, kind: ExprKind::Two(op, Box::new(a), Box::new(b)), ty: Ty::Bool }
}

/// For `a < b` that is `b - a`: the usual reason that a loop ends. Only a suggestion.
fn counts_down(test: &Expr) -> Option<Expr> {
    let ExprKind::Two(op, a, b) = &test.kind else { return None };
    let (more, less) = match op {
        Op::Lt | Op::Le => (b, a),
        Op::Gt | Op::Ge => (a, b),
        Op::And => return counts_down(a).or_else(|| counts_down(b)),
        _ => return None,
    };
    let simple = |e: &Expr| matches!(e.kind, ExprKind::Num(_) | ExprKind::Name(_));
    match &less.kind {
        ExprKind::Num(n) if n.is_zero() && simple(more) => Some((**more).clone()),
        _ if simple(more) && simple(less) => Some(two(test.pos, Op::Sub, (**more).clone(), (**less).clone())),
        _ => None,
    }
}

/// A file: what it uses, and then its functions. Its places count on from `before` lines, see files.rs.
pub fn file(src: &str, before: u32) -> Result<(Vec<Use>, Vec<Function>), Problem> {
    let mut tokens = tokens(src).map_err(|p| Problem { pos: Pos(p.pos.0 + before, p.pos.1), ..p })?;
    tokens.iter_mut().for_each(|t| t.1.0 += before);
    let mut p = Parser { tokens, at: 0, depth: 0 };
    let (mut uses, mut functions) = (Vec::new(), Vec::new());
    while *p.peek() != Token::End {
        let pos = p.pos();
        if !p.take("use") {
            functions.push(p.function()?);
            continue;
        }
        if !functions.is_empty() {
            return Err(problem("AP0001", pos, "`use` goes at the top of the file, in front of the first function", ""));
        }
        let (name, library) = match p.peek().clone() {
            Token::Text(path) => (path, false),
            Token::Word(name) => (name, true),
            _ => return p.wrong("a library, as in `use math;`, or a file, as in `use \"shapes.arcp\";`"),
        };
        p.next();
        if p.sees("as") {
            return Err(problem("AP0001", p.pos(), "a library or file cannot get another name here", "write only `use math;`, and call its functions by their own name"));
        }
        p.expect(";")?;
        uses.push(Use { pos, name, library });
    }
    Ok((uses, functions))
}

/// Only the functions, for tests and tools.
pub fn parse(src: &str) -> Result<Vec<Function>, Problem> {
    file(src, 0).map(|f| f.1)
}
