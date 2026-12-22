//! Text to tree. SPEC.md has the grammar.
//!
//! A slip that is easy to recognise, such as `&&` for `and`, is noted, and then reading goes on as if it was written right. So one
//! run can show several mistakes. A file with a note is never accepted, whatever the rest of the compiler says about it.

use crate::ast::*;
use crate::bigint::Int;
use crate::help;
use std::collections::HashSet;

/// Enough for any program written by a person, and little enough that the compiler's own recursion stays small.
const DEEPEST: u32 = 100;
pub const LONGEST: usize = 1 << 20;
/// Parts that chained comparisons may hold twice, all together. No program written by a person comes near it.
const COPIED: usize = 100_000;
/// After this many slips the rest of the file is not looked at.
const MANY: usize = 100;
/// Stands for a value that could not be read. Only in files that are refused.
pub const LOST: &str = "?";

#[derive(Clone, Debug, PartialEq)]
enum Token {
    Word(String),
    Num(Int),
    Text(String),
    /// With its type, as in `5u8`.
    Typed(Int, Ty),
    Sign(&'static str),
    /// Something that is no word of ArcProof. It is noted already.
    Broken,
    End,
}

const SIGNS: [&str; 34] = [
    "::", "+=", "-=", "*=", "/=", "%=", "++", "=>", "->", "==", "!=", "<=", ">=", "&&", "||", "(", ")", "{", "}", ",", ";", ":", "=", "<", ">", "+", "-", "*", "/", "%", "!", "&", "[", "]",
];
pub const RESERVED: [&str; 32] = [
    "fn", "requires", "ensures", "let", "mut", "if", "else", "return", "print", "true", "false", "and", "or", "not", "implies", "as",
    "bool", "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "while", "invariant", "decreases", // and words that later versions need
    "forall", "match", "struct", "enum",
];

fn slip(pos: Pos, text: impl Into<String>, hint: impl Into<String>) -> Problem {
    problem("AP0001", pos, text, hint)
}

/// Each token with the place where it starts and the place behind it.
fn tokens(src: &str, notes: &mut Vec<Problem>) -> Vec<(Token, Pos, Pos)> {
    let chars: Vec<char> = src.chars().collect();
    let (mut out, mut i, mut line, mut start) = (Vec::new(), 0, 1, 0);
    while i < chars.len() && notes.len() < MANY {
        let c = chars[i];
        let pos = Pos(line, (i - start) as u32 + 1);
        let end = |ok: fn(&char) -> bool| i + chars[i..].iter().take_while(|c| ok(c)).count();
        let token = if c == '\n' {
            line += 1;
            i += 1;
            start = i;
            None
        } else if c.is_ascii_whitespace() {
            i += 1;
            None
        } else if chars[i..].starts_with(&['/', '/']) {
            i = end(|c| *c != '\n');
            None
        } else if c == '#' {
            notes.push(slip(pos, "a comment starts with `//`", "write `//` instead of `#`"));
            i = end(|c| *c != '\n');
            None
        } else if c.is_ascii_alphabetic() || c == '_' {
            let to = end(|c| c.is_ascii_alphanumeric() || *c == '_');
            let word = chars[i..to].iter().collect();
            i = to;
            Some(Token::Word(word))
        } else if c.is_ascii_digit() {
            let to = end(|c| c.is_ascii_alphanumeric() || *c == '_');
            let part = &chars[i..to];
            if part.ends_with(&['_']) || part.windows(2).any(|w| w[0] == '_' && !w[1].is_ascii_digit() || w[1] == '_' && !w[0].is_ascii_digit()) {
                notes.push(slip(pos, "`_` in a number goes between two digits", "write it like `1_000_000`"));
            }
            let word: String = part.iter().filter(|c| **c != '_').collect();
            let digits: String = word.chars().take_while(|c| c.is_ascii_digit()).collect();
            let ty = Ty::named(&word[digits.len()..]).filter(|t| *t != Ty::Bool);
            i = to;
            if chars.get(i) == Some(&'.') && chars.get(i + 1).is_some_and(|c| c.is_ascii_digit()) {
                notes.push(slip(pos, "numbers with a decimal point are not in ArcProof", "count in a smaller unit, such as cents instead of euros"));
                i += 1 + chars[i + 1..].iter().take_while(|c| c.is_ascii_alphanumeric()).count();
            } else if ty.is_none() && digits.len() < word.len() {
                notes.push(slip(pos, "this is not a number", "write it in decimal digits. Its type can stand behind it, as in `5u8`"));
            }
            Some(if digits.len() > 40 {
                notes.push(problem("AP0105", pos, "this number is too large for every type", ""));
                Token::Broken
            } else {
                match ty { Some(ty) => Token::Typed(Int::parse(&digits), ty), None => Token::Num(Int::parse(&digits)) }
            })
        } else if c == '"' {
            let mut text = String::new();
            i += 1;
            Some(loop {
                match (chars.get(i), chars.get(i + 1)) {
                    (Some('"'), _) => { i += 1; break Token::Text(text) }
                    (Some('\\'), Some(e)) if *e != '\n' => {
                        match e {
                            'n' => text.push('\n'),
                            't' => text.push('\t'),
                            '"' | '\\' => text.push(*e),
                            _ => notes.push(slip(Pos(line, (i - start) as u32 + 1), "unknown escape in a text", "use \\n, \\t, \\\" or \\\\")),
                        }
                        i += 2;
                    }
                    (None | Some('\n' | '\\'), _) => {
                        notes.push(slip(pos, "this text has no closing \"", "a text ends on the line where it starts"));
                        i = chars[i..].iter().position(|c| *c == '\n').map_or(chars.len(), |n| i + n);
                        break Token::Broken;
                    }
                    (Some(c), _) => {
                        text.push(*c);
                        i += 1;
                    }
                }
            })
        } else if let (true, Some(n)) = (c == '\'', chars[i + 1..].iter().take_while(|c| **c != '\n').position(|c| *c == '\'')) {
            notes.push(slip(pos, "a text stands between two \"", "a text goes in double quotes: write \" instead of '"));
            let text = chars[i + 1..i + 1 + n].iter().collect();
            i += n + 2;
            Some(Token::Text(text))
        } else if let Some(s) = SIGNS.iter().find(|s| chars[i..].iter().take(s.len()).copied().eq(s.chars())) {
            i += s.len();
            Some(Token::Sign(s))
        } else {
            let hint = if c.is_alphabetic() { "names have the letters a to z, digits and `_`" } else { help::instead(&c.to_string()) };
            notes.push(slip(pos, format!("unexpected character {c:?}"), hint));
            i = if c.is_alphabetic() { end(|c| c.is_alphanumeric() || *c == '_') } else { i + 1 };
            Some(Token::Broken)
        };
        out.extend(token.map(|t| (t, pos, Pos(line, (i - start) as u32 + 1))));
    }
    let pos = Pos(line, (i - start) as u32 + 1);
    out.push((Token::End, pos, pos));
    out
}

struct Parser {
    tokens: Vec<(Token, Pos, Pos)>,
    at: usize,
    depth: u32,
    notes: Vec<Problem>,
    /// Reading the last part of a contract, where a `=` can start the body of a one-line function.
    head: bool,
    in_main: bool,
    /// The place of the last `}`.
    closed: Pos,
    copied: usize,
    /// What was written where the reader puts something right, to take it back after a trial.
    replaced: Vec<(usize, Token)>,
    /// The lines in the files before this one. All places count them, but a text that names a line must not.
    before: u32,
}

type Parsed<T> = Result<T, Problem>;

fn show(t: &Token) -> String {
    match t {
        Token::Word(w) => format!("`{w}`"),
        Token::Num(n) => format!("`{n}`"),
        Token::Typed(n, ty) => format!("`{n}{ty}`"),
        Token::Text(_) => "a text".into(),
        Token::Sign(s) => format!("`{s}`"),
        Token::Broken => "something else".into(),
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

    fn is(&self, ahead: usize, s: &str) -> bool {
        match self.tokens.get(self.at + ahead).map(|t| &t.0) {
            Some(Token::Word(w)) => w == s,
            Some(Token::Sign(w)) => *w == s,
            _ => false,
        }
    }

    fn sees(&self, s: &str) -> bool {
        self.is(0, s)
    }

    fn sees_name(&self, ahead: usize) -> bool {
        matches!(self.tokens.get(self.at + ahead), Some((Token::Word(w), ..)) if !RESERVED.contains(&w.as_str()))
    }

    fn sees_statement(&self) -> bool {
        ["let", "if", "while", "return", "print"].iter().any(|w| self.sees(w))
    }

    /// The place behind the last token.
    fn behind(&self) -> Pos {
        self.at.checked_sub(1).map_or(self.pos(), |i| self.tokens[i].2)
    }

    fn new_line(&self) -> bool {
        self.pos().0 > self.behind().0
    }

    fn note(&mut self, pos: Pos, text: impl Into<String>, hint: impl Into<String>) {
        self.notes.push(slip(pos, text, hint));
    }

    /// Take something that ArcProof writes in another way.
    fn take_slip(&mut self, s: &str, text: &str) -> bool {
        let yes = self.sees(s);
        if yes {
            self.note(self.pos(), text, help::instead(s));
            self.next();
        }
        yes
    }

    fn take(&mut self, s: &str) -> bool {
        let yes = self.sees(s);
        if yes {
            self.next();
        }
        yes
    }

    fn wrong<T>(&self, wanted: &str) -> Parsed<T> {
        let found = match self.peek() {
            // It has been noted, and an empty code says so.
            Token::Broken => return Err(problem("", self.pos(), "", "")),
            Token::Word(w) => w.as_str(),
            Token::Sign(s) => s,
            _ => "",
        };
        let hint = match help::small_word(found) {
            Some(small) => format!("write `{small}` with small letters"),
            None if wanted == "a value" && *self.peek() == Token::Sign("{") => "a value has no `{`, except in `if test { a } else { b }`".into(),
            None if wanted == "a value" && matches!(self.peek(), Token::Text(_)) => "a text can only be printed, as in `print(\"text\");`".into(),
            None if wanted == "a value" && Ty::named(found).is_some() => format!("to change the type of a value, write it behind: `x as {found}`"),
            None if wanted == "a value" && found == "return" => "in `if test { a } else { b }` the sides are only values".into(),
            None if wanted == "a name" && RESERVED.contains(&found) => format!("`{found}` has a meaning of its own in ArcProof, so choose another name"),
            None if wanted == "a value" && found == "print" => "`print` gives no value. Write it as a statement of its own in `main`: `print(...);`".into(),
            None => help::instead(found).into(),
        };
        Err(slip(self.pos(), format!("expected {wanted}, found {}", show(self.peek())), hint))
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
        if let Token::Word(w) = self.peek().clone() {
            if let Some(ty) = Ty::named(&w) {
                self.next();
                return Ok(ty);
            }
            if let Some(ty) = help::type_meant(&w).and_then(Ty::named) {
                self.note(self.pos(), format!("there is no type `{w}`"), format!("write `{ty}`, or another one of bool, i8 to i64 and u8 to u64"));
                self.next();
                return Ok(ty);
            }
        }
        self.wrong("a type (bool, i8 to i64, u8 to u64)")
    }

    /// The `;` at the end of something. When the next thing clearly starts there, it was only forgotten.
    fn semicolon(&mut self) -> Parsed<()> {
        if self.take(";") {
            return Ok(());
        }
        if self.sees("if") && !self.new_line() {
            return Err(slip(self.pos(), "expected `;`, found `if`", "to choose between two values, write `if test { a } else { b }`"));
        }
        let ends = self.sees_statement() || self.sees("}") || self.sees("fn") || *self.peek() == Token::End;
        if !ends && !(self.new_line() && self.sees_name(0)) {
            return self.wrong("`;`");
        }
        self.note(self.behind(), "a `;` is missing here", "write `;` at the end of this line");
        Ok(())
    }

    /// After one of several values: is there another? A forgotten `,` is noted.
    fn another(&mut self) -> bool {
        if self.take(",") {
            return true;
        }
        let value = matches!(self.peek(), Token::Text(_) | Token::Num(_) | Token::Typed(..)) || self.sees_name(0) || ["true", "false", "not", "("].iter().any(|s| self.sees(s));
        if value {
            self.note(self.behind(), "a `,` is missing here", "write `,` between two values");
        }
        value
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

    /// `use` with something to use behind it, or how other languages say it. All of these words can also be names.
    fn sees_use(&self) -> bool {
        help::USES.iter().any(|w| self.sees(w)) && matches!(self.tokens.get(self.at + 1), Some((Token::Word(_) | Token::Text(_), ..)))
    }

    /// One `use` line. `top`: is it in front of all functions?
    fn uses(&mut self, top: bool) -> Parsed<Use> {
        let pos = self.pos();
        if !self.take("use") {
            self.note(pos, format!("expected `use`, found {}", show(self.peek())), help::instead("use"));
            self.next();
        }
        if !top {
            self.note(pos, "`use` goes at the top of the file, in front of the first function", "");
        }
        let (name, library) = match self.peek().clone() {
            Token::Text(path) => (path, false),
            Token::Word(name) => (name, true),
            _ => return self.wrong("a library, as in `use math;`, or a file, as in `use \"shapes.arcp\";`"),
        };
        self.next();
        if self.sees("as") {
            return Err(slip(self.pos(), "a library or file cannot get another name here", "write only `use math;`, and call its functions by their own name"));
        }
        self.semicolon()?;
        Ok(Use { pos, name, library })
    }

    fn function(&mut self) -> Parsed<Function> {
        if let Token::Word(w) = self.peek() {
            if ["func", "function", "def", "Fn", "FN"].contains(&w.as_str()) && self.sees_name(1) {
                self.note(self.pos(), format!("expected `fn`, found `{w}`"), "a function starts with `fn`");
                self.next();
            } else if !self.sees("fn") && self.closed.0 > 0 {
                let hint = format!("the `}}` on line {} has ended the function before this", self.closed.0 - self.before);
                return self.wrong("`fn`").map_err(|p| if p.code.is_empty() { p } else { Problem { hint, ..p } });
            }
        }
        if self.sees("}") {
            return Err(slip(self.pos(), "expected `fn`, found `}`", "there is one `}` too many"));
        }
        self.expect("fn")?;
        let (name, pos) = self.name()?;
        self.in_main = name == "main";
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
                return Err(slip(self.pos(), "the result needs a name", "write `-> (result: i32)`, so that `ensures` can talk about it"));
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
            let to = if self.sees("requires") { &mut requires } else if self.sees("ensures") { &mut ensures } else { break };
            self.next();
            to.push(self.clause()?);
            while self.sees(",") {
                self.note(self.pos(), "expected `and`, found `,`", "write `and`, or start another `requires` or `ensures`");
                self.next();
                to.push(self.clause()?);
            }
            if self.sees(";") {
                self.note(self.pos(), "there is no `;` after `requires` and `ensures`", "leave it out");
                self.next();
            }
        }
        let mut short = false;
        let body = if self.sees("=") && !self.is(1, "{") {
            self.next();
            let at = self.pos();
            let value = self.expr()?;
            self.semicolon()?;
            if let Some((r, ..)) = &result {
                let r = Expr { pos: at, kind: ExprKind::Name(r.clone()), ty: Ty::Bool };
                ensures.insert(0, two(at, Op::Eq, r, sizeless(&value)));
                short = true;
            }
            self.closed = self.behind();
            vec![Stmt { pos: at, kind: StmtKind::Return(value) }]
        } else {
            if self.sees("=") {
                self.note(self.pos(), "expected `{`, found `=`", "`=` starts a body that is one value. In front of a `{` it is left out");
                self.next();
            }
            if self.sees_statement() {
                self.note(self.behind(), "a `{` is missing here", "the body of a function stands between `{` and `}`");
                self.deeper(|p| p.statements(p.behind()))?
            } else {
                self.block()?
            }
        };
        Ok(Function { name, pos, params, result, requires, ensures, body, end: self.closed, short })
    }

    /// One `requires` or `ensures`. A `=` after it can start the body of a one-line function, or be a slip for `==`.
    fn clause(&mut self) -> Parsed<Expr> {
        let (from, notes, put) = (self.at, self.notes.len(), self.replaced.len());
        self.head = true;
        let e = self.expr();
        self.head = false;
        let (own, own_put) = (self.notes.len(), self.replaced.len());
        if e.is_ok() && self.sees("=") && !self.is(1, "{") {
            let here = self.at;
            self.next();
            let one_line = self.expr().is_ok() && { self.take(";"); self.sees("fn") || *self.peek() == Token::End };
            self.at = if one_line { here } else { from };
            self.notes.truncate(if one_line { own } else { notes });
            // With the message goes what was put right, or the slip would be gone when the text is read again.
            for (at, was) in self.replaced.drain(if one_line { own_put } else { put }..).rev() {
                self.tokens[at].0 = was;
            }
            if !one_line {
                return self.expr();
            }
        }
        e
    }

    fn block(&mut self) -> Parsed<Block> {
        self.deeper(|p| {
            let at = p.pos();
            if p.sees_statement() && !p.sees("if") && p.at > 0 {
                p.note(p.behind(), "a `{` is missing here", "write `{` and `}` around what depends on the condition");
                return Ok(vec![p.statement()?]);
            }
            p.expect("{")?;
            p.statements(at)
        })
    }

    fn statements(&mut self, at: Pos) -> Parsed<Block> {
        let mut out = Vec::new();
        while !self.take("}") {
            if self.sees("fn") || *self.peek() == Token::End {
                // Said once, for the innermost one.
                if self.notes.last().is_none_or(|n| n.pos != self.behind()) {
                    self.note(self.behind(), "a `}` is missing here", format!("the `{{` on line {} is still open", at.0 - self.before));
                }
                break;
            }
            out.push(self.statement()?);
        }
        self.closed = self.tokens[self.at.saturating_sub(1)].1;
        Ok(out)
    }

    fn statement(&mut self) -> Parsed<Stmt> {
        let pos = self.pos();
        if let Token::Word(w) = self.peek().clone() {
            let stores = ["=", "+=", "-=", "*="].iter().any(|s| self.is(1, s));
            if let Some(small) = help::small_word(&w).filter(|_| !stores) {
                self.note(pos, format!("`{w}` starts with a capital letter"), format!("write `{small}`"));
                self.tokens[self.at].0 = Token::Word(small);
            } else if help::makes_a_name(&w) && self.sees_name(1) && (self.is(2, "=") || self.is(2, ":")) {
                self.note(pos, format!("`{w}` does not make a name"), "write `let`, or `let mut` for a name that changes later");
                self.next();
                return self.make(pos, true);
            } else if w == "for" || w == "loop" || self.sees_use() {
                return self.wrong("a statement");
            } else if self.is(1, ":") && self.sees_name(0) {
                self.note(pos, format!("`{w}` has not been made yet"), format!("write `let` in front of it: `let {w}: ...`"));
                return self.make(pos, true);
            }
        }
        let kind = if self.take("let") {
            let mutable = self.take("mut");
            return self.make(pos, mutable);
        } else if self.sees("if") {
            return self.branch();
        } else if self.take("while") {
            return self.repeat(pos);
        } else if self.take("return") {
            if self.sees(";") || self.sees("}") {
                let hint = if self.in_main { "`main` returns nothing and ends by itself. Leave the `return` out" } else { "write `return value;`" };
                self.note(pos, "`return` needs a value", hint);
                self.take(";");
                return Ok(Stmt { pos, kind: StmtKind::Return(lost(pos)) });
            }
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
                if !self.another() {
                    break;
                }
            }
            self.expect(")")?;
            StmtKind::Print(pieces)
        } else if self.sees_name(0) && ["=", "+=", "-=", "*="].iter().any(|s| self.is(1, s)) {
            let (name, _) = self.name()?;
            let at = self.pos();
            let op = match self.next() { Token::Sign("+=") => Some(Op::Add), Token::Sign("-=") => Some(Op::Sub), Token::Sign("*=") => Some(Op::Mul), _ => None };
            let value = self.expr()?;
            StmtKind::Set(name.clone(), match op {
                // `x += y` is `x = x + y`.
                Some(op) => two(at, op, Expr { pos, kind: ExprKind::Name(name), ty: Ty::Bool }, value),
                None => value,
            })
        } else {
            return self.stray(pos);
        };
        self.semicolon()?;
        Ok(Stmt { pos, kind })
    }

    /// The rest of a `let`.
    fn make(&mut self, pos: Pos, mutable: bool) -> Parsed<Stmt> {
        let (name, _) = self.name()?;
        let ty = if self.take(":") { Some(self.ty()?) } else { None };
        if self.sees(";") {
            return Err(slip(self.pos(), format!("`{name}` needs a value"), format!("a name gets its value at once, as in `let mut {name} = 0;`")));
        }
        self.expect("=")?;
        let value = self.expr()?;
        self.semicolon()?;
        Ok(Stmt { pos, kind: StmtKind::Let { name, mutable, ty, value } })
    }

    /// Something that is no statement. Often it is a value that nothing is done with.
    fn stray(&mut self, pos: Pos) -> Parsed<Stmt> {
        let give = |e: &Expr, main: bool| if main { format!("to show it, write `print({e});`") } else { format!("a function gives its result with `return`: write `return {e};`") };
        let starts = matches!(self.peek(), Token::Num(_) | Token::Typed(..)) || self.sees_name(0) || ["(", "-", "not", "!", "true", "false"].iter().any(|s| self.sees(s));
        if !starts {
            return self.wrong("a statement");
        }
        // `c--;` would be read as a value that is not finished.
        if self.sees_name(0) && self.is(1, "-") && self.is(2, "-") && self.is(3, ";") {
            let (name, _) = self.name()?;
            return Err(slip(self.pos(), "expected `=`, found `-`", format!("write `{name} -= 1;`")));
        }
        let e = self.expr()?;
        let is_name = match &e.kind { ExprKind::Name(n) => Some(n.clone()), _ => None };
        if let Some(n) = &is_name {
            let how = match self.peek() {
                Token::Sign("++") => format!("write `{n} += 1;`"),
                Token::Sign("/=") => format!("write `{n} = {n} / ...;`"),
                Token::Sign("%=") => format!("write `{n} = {n} % ...;`"),
                Token::Sign("}" | ";") => String::new(),
                _ => return self.wrong("`=`").map_err(|p| Problem { hint: match help::instead(n) { "" => p.hint, h => h.into() }, ..p }),
            };
            if !how.is_empty() {
                return Err(slip(self.pos(), format!("expected `=`, found {}", show(self.peek())), how));
            }
        }
        if self.sees("}") || (self.sees(";") && self.is(1, "}") && !matches!(e.kind, ExprKind::Call(..) | ExprKind::Two(Op::Eq, ..))) {
            self.note(pos, "nothing is done with this value", give(&e, self.in_main));
            self.take(";");
            return Ok(Stmt { pos, kind: if self.in_main { StmtKind::Print(vec![Piece::Value(e)]) } else { StmtKind::Return(e) } });
        }
        if !self.sees(";") {
            return self.wrong("`;`");
        }
        self.next();
        let hint = match &e.kind {
            ExprKind::Two(Op::Eq, a, b) => match &a.kind {
                ExprKind::Name(n) => format!("`==` only compares. To store the value, write `{n} = {b};`"),
                _ => give(&e, self.in_main),
            },
            ExprKind::Call(..) => format!("functions change nothing, they only give a result: write `let result = {e};`, or leave it out"),
            _ => give(&e, self.in_main),
        };
        self.note(pos, match &e.kind { ExprKind::Call(..) => format!("the result of `{e}` is not used"), _ => "nothing is done with this value".into() }, hint);
        // Whatever name it gets, nothing can use it.
        Ok(Stmt { pos, kind: StmtKind::Let { name: LOST.into(), mutable: false, ty: None, value: e } })
    }

    /// Read something else than what is written here. There is always a message about it.
    fn put(&mut self, token: Token) {
        let was = std::mem::replace(&mut self.tokens[self.at].0, token);
        self.replaced.push((self.at, was));
    }

    /// The word `else`, also when it is written as `elif`.
    fn take_else(&mut self) -> bool {
        match self.peek() {
            Token::Word(w) if ["elif", "elsif", "elseif", "elseIf"].contains(&w.as_str()) => {
                self.note(self.pos(), format!("there is no `{w}`"), "write `else if`");
                self.put(Token::Word("if".into()));
                true
            }
            _ => self.take("else"),
        }
    }

    fn branch(&mut self) -> Parsed<Stmt> {
        let pos = self.pos();
        self.expect("if")?;
        let test = self.expr()?;
        let then = self.block()?;
        let other = if !self.take_else() {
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
        let decreases = if !self.take("decreases") {
            if !self.sees("{") {
                return self.wrong("`invariant`, `decreases` or `{`");
            }
            let what = counts_down(&test).map_or("a number that gets smaller in every pass, as in `decreases n - k`".into(), |d| format!("`decreases {d}`, or another number that gets smaller in every pass"));
            self.notes.push(problem("AP0111", pos, "this loop does not say why it ends", format!("add {what}")));
            lost(end)
        } else {
            self.expr()?
        };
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
            if p.take_slip("=>", "expected `implies`, found `=>`") || p.take("implies") {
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
        while let Some(op) = ops.iter().find(|o| self.sees(o.text()) || self.sees(match o { Op::And => "&&", Op::Or => "||", _ => o.text() })) {
            let pos = self.pos();
            if !self.take(op.text()) {
                let found = show(self.peek());
                self.note(pos, format!("expected `{}`, found {found}", op.text()), format!("write `{}`", op.text()));
                self.next();
            }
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
        if self.take_slip("!", "expected `not`, found `!`") || self.take("not") {
            let e = self.deeper(Self::negated)?;
            return Ok(Expr { pos, kind: ExprKind::Not(Box::new(e)), ty: Ty::Bool });
        }
        let left = self.sum()?;
        let Some(first) = self.compares() else { return Ok(left) };
        let pos = self.pos();
        self.next();
        let mut right = self.sum()?;
        let mut all = two(pos, first, left, right.clone());
        // `0 <= x < 10` is `0 <= x and x < 10`, so the x is in the tree twice.
        let mut long = 0;
        while let Some(op) = self.compares() {
            let pos = self.pos();
            let up = |o| matches!(o, Op::Lt | Op::Le);
            let down = |o| matches!(o, Op::Gt | Op::Ge);
            if !(up(first) && up(op) || down(first) && down(op)) {
                return Err(slip(pos, "these comparisons cannot follow each other", "only `<` with `<=`, or `>` with `>=`, as in `0 <= x < 10`. Write `a == b and b == c` for others"));
            }
            long += 1;
            self.copied += size(&right);
            if self.depth + long > DEEPEST || self.copied > COPIED {
                return Err(problem("AP0002", pos, "too many comparisons follow each other or stand inside each other", "give parts a name with `let`"));
            }
            self.next();
            let next = self.sum()?;
            all = two(pos, Op::And, all, two(pos, op, right, next.clone()));
            right = next;
        }
        Ok(all)
    }

    /// The comparison that is next. A `=` between two values is taken for `==`.
    fn compares(&mut self) -> Option<Op> {
        if self.sees("=") && !self.head {
            self.note(self.pos(), "expected `==`, found `=`", help::instead("="));
            self.put(Token::Sign("=="));
        }
        [Op::Eq, Op::Ne, Op::Lt, Op::Le, Op::Gt, Op::Ge].into_iter().find(|o| self.sees(o.text()))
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
        let head = std::mem::replace(&mut self.head, false);
        let e = self.tight()?;
        self.head = head;
        Ok(e)
    }

    fn tight(&mut self) -> Parsed<Expr> {
        let pos = self.pos();
        if self.take("-") {
            let e = self.deeper(Self::unary)?;
            let ty = e.ty;
            // "-128" is one number: 128 alone does not fit an i8.
            let kind = match e.kind {
                ExprKind::Num(n) => ExprKind::Num(-&n),
                _ => ExprKind::Neg(Box::new(e)),
            };
            return Ok(Expr { pos, kind, ty });
        }
        let kind = match self.peek().clone() {
            Token::Typed(n, ty) => {
                self.next();
                return Ok(Expr { pos, kind: ExprKind::Num(n), ty });
            }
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
                    if p.sees("return") {
                        p.note(p.pos(), "this `if` gives a value, and `return` cannot stand in it", "leave the `return` out, or put it in front of the `if`");
                        p.next();
                    }
                    let e = p.expr()?;
                    if p.sees(";") {
                        p.note(p.pos(), "there is no `;` behind a value in `if test { a } else { b }`", "leave it out");
                        p.next();
                    }
                    p.expect("}")?;
                    Ok(e)
                };
                let then = one(self)?;
                if !self.take_else() {
                    return self.wrong("`else`: an `if` that gives a value needs both sides");
                }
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
                        if !self.sees(")") && !self.another() {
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

fn lost(pos: Pos) -> Expr {
    Expr { pos, kind: ExprKind::Name(LOST.into()), ty: Ty::Bool }
}

/// The value as a contract says it. Numbers have no size there, so `as`, which keeps the value, is left out. It does not matter
/// for a proof whether this is right: the body has to be proven to return exactly this.
fn sizeless(e: &Expr) -> Expr {
    let part = |e: &Expr| Box::new(sizeless(e));
    let kind = match &e.kind {
        ExprKind::As(a, _) => return sizeless(a),
        ExprKind::Neg(a) => ExprKind::Neg(part(a)),
        ExprKind::Not(a) => ExprKind::Not(part(a)),
        ExprKind::Two(op, a, b) => ExprKind::Two(*op, part(a), part(b)),
        ExprKind::If(t, a, b) => ExprKind::If(part(t), part(a), part(b)),
        ExprKind::Call(n, args) => ExprKind::Call(n.clone(), args.iter().map(sizeless).collect()),
        ExprKind::Num(_) | ExprKind::Bool(_) | ExprKind::Name(_) => e.kind.clone(),
    };
    Expr { pos: e.pos, kind, ty: e.ty }
}

fn size(e: &Expr) -> usize {
    1 + match &e.kind {
        ExprKind::As(a, _) | ExprKind::Neg(a) | ExprKind::Not(a) => size(a),
        ExprKind::Two(_, a, b) => size(a) + size(b),
        ExprKind::If(t, a, b) => size(t) + size(a) + size(b),
        ExprKind::Call(_, args) => args.iter().map(size).sum(),
        ExprKind::Num(_) | ExprKind::Bool(_) | ExprKind::Name(_) => 0,
    }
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

/// All that could be read of a file.
pub struct Read {
    /// Those that could be read. When there are problems, some may hold slips that were put right.
    pub uses: Vec<Use>,
    /// Those that were read to their end, with the same said about slips.
    pub functions: Vec<Function>,
    /// In the order of the file. When there are any, the file is refused.
    pub problems: Vec<Problem>,
    /// The names of the functions that were not read to their end, or "" when it is not known what is missing.
    pub lost: HashSet<String>,
}

/// A file: what it uses, and then its functions. Its places count on from `before` lines, see files.rs.
pub fn read(src: &str, before: u32) -> Read {
    let (mut uses, mut functions, mut lost, mut notes) = (Vec::new(), Vec::new(), HashSet::new(), Vec::new());
    if src.len() > LONGEST {
        notes.push(problem("AP0002", Pos(before + 1, 1), "this file is larger than 1 MB", "split the program into smaller files"));
        return Read { uses, functions, problems: notes, lost: [String::new()].into() };
    }
    // Some editors put this in front of a text. It is no part of it.
    let mut tokens = tokens(src.strip_prefix('\u{feff}').unwrap_or(src), &mut notes);
    tokens.iter_mut().for_each(|t| (t.1.0, t.2.0) = (t.1.0 + before, t.2.0 + before));
    notes.iter_mut().for_each(|n| n.pos.0 += before);
    let mut p = Parser { tokens, at: 0, depth: 0, notes, head: false, in_main: false, closed: Pos(0, 0), copied: 0, replaced: Vec::new(), before };
    let mut top = true;
    while *p.peek() != Token::End && p.notes.len() < MANY {
        let from = p.at;
        if p.sees("use") || p.sees_use() {
            match p.uses(top) {
                Ok(u) => uses.push(u),
                Err(e) => {
                    p.notes.extend(Some(e).filter(|e| !e.code.is_empty()));
                    lost.insert(String::new());
                    // The next thing starts behind the `;`, or on the next line when there is none.
                    p.at = p.at.max(from + 1).min(p.tokens.len() - 1);
                    while !p.new_line() && !p.sees("fn") && *p.peek() != Token::End && !p.take(";") {
                        p.next();
                    }
                }
            }
            continue;
        }
        top = false;
        match p.function() {
            Ok(f) => functions.push(f),
            Err(e) => {
                if !e.code.is_empty() {
                    p.notes.push(e);
                }
                lost.insert(match (p.tokens.get(from), p.tokens.get(from + 1)) {
                    (Some((Token::Word(f), ..)), Some((Token::Word(name), ..))) if f == "fn" => name.clone(),
                    _ => String::new(),
                });
                // The next function starts at the next `fn`: no other thing has this word.
                (p.depth, p.head) = (0, false);
                p.at = p.at.max(from + 1).min(p.tokens.len() - 1);
                while !p.sees("fn") && *p.peek() != Token::End {
                    p.next();
                }
            }
        }
    }
    if p.notes.len() >= MANY {
        lost.insert(String::new());
    }
    // One slip makes others on the same line look wrong, so only the first of each line counts.
    p.notes.sort_by_key(|n| n.pos);
    p.notes.dedup_by_key(|n| n.pos.0);
    Read { uses, functions, problems: p.notes, lost }
}

/// Only the functions, or the first thing that is wrong with the text. For tests and tools.
pub fn parse(src: &str) -> Result<Vec<Function>, Problem> {
    let r = read(src, 0);
    match r.problems.into_iter().next() {
        Some(p) => Err(p),
        None => Ok(r.functions),
    }
}
