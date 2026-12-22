//! A program as a tree.

use crate::bigint::Int;
use std::fmt;

/// Line and column, from 1.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Pos(pub u32, pub u32);

/// Something to tell the user. The first digit after "AP" says what kind it is: 0 to 2 this is not ArcProof, 3 not proven.
#[derive(Clone, Debug)]
pub struct Problem {
    pub code: &'static str,
    /// The file it is in, as the user would write it. Empty when the program is only a text.
    pub file: String,
    pub pos: Pos,
    pub text: String,
    /// Values that make it go wrong, by name. When a whole pass of a loop goes wrong: the values at its start.
    pub values: Vec<(String, String)>,
    /// And what the loop has made of them at the end of that pass.
    pub after: Vec<(String, String)>,
    /// The values are possible as far as the invariants tell, but the program may never have them.
    pub unsure: bool,
    pub hint: String,
    /// Lines to put into the source, each in front of what is at its place now. With all of them it is proven.
    pub add: Vec<(Pos, String)>,
}

pub fn problem(code: &'static str, pos: Pos, text: impl Into<String>, hint: impl Into<String>) -> Problem {
    Problem { code, file: String::new(), pos, text: text.into(), values: Vec::new(), after: Vec::new(), unsure: false, hint: hint.into(), add: Vec::new() }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ty {
    Bool,
    /// Signed or not, and the number of bits.
    Num(bool, u32),
    /// A number whose type is not known yet. Only while types are being worked out.
    Open(usize),
}

impl Ty {
    pub fn named(s: &str) -> Option<Ty> {
        Some(match s {
            "bool" => Ty::Bool,
            "i8" => Ty::Num(true, 8),
            "i16" => Ty::Num(true, 16),
            "i32" => Ty::Num(true, 32),
            "i64" => Ty::Num(true, 64),
            "u8" => Ty::Num(false, 8),
            "u16" => Ty::Num(false, 16),
            "u32" => Ty::Num(false, 32),
            "u64" => Ty::Num(false, 64),
            _ => return None,
        })
    }

    /// Lowest and highest value.
    pub fn range(self) -> (Int, Int) {
        match self {
            Ty::Num(true, b) => (Int::from(-(1i128 << (b - 1))), Int::from((1i128 << (b - 1)) - 1)),
            Ty::Num(false, b) => (Int::ZERO, Int::from((1i128 << b) - 1)),
            _ => unreachable!("only number types have a range"),
        }
    }
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Ty::Bool => write!(f, "bool"),
            Ty::Num(signed, bits) => write!(f, "{}{bits}", if *signed { "i" } else { "u" }),
            Ty::Open(_) => write!(f, "a number"),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op { Add, Sub, Mul, Div, Rem, Eq, Ne, Lt, Le, Gt, Ge, And, Or, Implies }

impl Op {
    pub fn text(self) -> &'static str {
        use Op::*;
        match self {
            Add => "+", Sub => "-", Mul => "*", Div => "/", Rem => "%", Eq => "==", Ne => "!=", Lt => "<", Le => "<=",
            Gt => ">", Ge => ">=", And => "and", Or => "or", Implies => "implies",
        }
    }
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub pos: Pos,
    pub kind: ExprKind,
    pub ty: Ty,
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Num(Int),
    Bool(bool),
    Name(String),
    Neg(Box<Expr>),
    Not(Box<Expr>),
    Two(Op, Box<Expr>, Box<Expr>),
    Call(String, Vec<Expr>),
    As(Box<Expr>, Ty),
    /// `if test { a } else { b }` as a value.
    If(Box<Expr>, Box<Expr>, Box<Expr>),
}

pub type Block = Vec<Stmt>;

#[derive(Clone, Debug)]
pub struct Stmt {
    pub pos: Pos,
    pub kind: StmtKind,
}

#[derive(Clone, Debug)]
pub enum StmtKind {
    Let { name: String, mutable: bool, ty: Option<Ty>, value: Expr },
    Set(String, Expr),
    If(Expr, Block, Block),
    /// `end` is the place of the word `decreases`, where another invariant can go.
    While { test: Expr, invariants: Vec<Expr>, end: Pos, decreases: Expr, body: Block },
    Return(Expr),
    Print(Vec<Piece>),
}

#[derive(Clone, Debug)]
pub enum Piece {
    Text(String),
    Value(Expr),
}

/// `use math;` or `use "shapes.arcp";`
pub struct Use {
    pub pos: Pos,
    pub name: String,
    pub library: bool,
}

#[derive(Clone, Debug)]
pub struct Function {
    pub name: String,
    pub pos: Pos,
    pub params: Vec<(String, Ty, Pos)>,
    /// None for `main`.
    pub result: Option<(String, Ty, Pos)>,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub body: Block,
}

impl fmt::Display for Expr {
    /// The expression as source text, with parentheses only around parts of parts.
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let part = |e: &Expr| match e.kind {
            ExprKind::Two(..) | ExprKind::As(..) | ExprKind::Not(_) | ExprKind::If(..) => format!("({e})"),
            _ => e.to_string(),
        };
        match &self.kind {
            ExprKind::Num(n) => write!(f, "{n}"),
            ExprKind::Bool(b) => write!(f, "{b}"),
            ExprKind::Name(n) => write!(f, "{n}"),
            ExprKind::Neg(e) => write!(f, "-{}", part(e)),
            ExprKind::Not(e) => write!(f, "not {}", part(e)),
            ExprKind::Two(op, a, b) => write!(f, "{} {} {}", part(a), op.text(), part(b)),
            ExprKind::Call(n, args) => write!(f, "{n}({})", args.iter().map(|a| a.to_string()).collect::<Vec<_>>().join(", ")),
            ExprKind::If(t, a, b) => write!(f, "if {t} {{ {a} }} else {{ {b} }}"),
            ExprKind::As(e, ty) => write!(f, "{} as {ty}", part(e)),
        }
    }
}
