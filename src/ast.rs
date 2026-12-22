//! A program as a tree.

use crate::bigint::Int;
use std::fmt;
use std::sync::Arc;

/// Line and column, from 1.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Pos(pub u32, pub u32);

/// Something to tell the user. The first digit after "AP" says what kind it is: 0 to 2 this is not ArcProof, 3 not proven.
#[derive(Clone, Debug)]
pub struct Problem {
    pub code: &'static str,
    /// The file it is in, as the user would write it. Empty when the program is only a text.
    pub file: String,
    /// That line of the file, and a mark for the place below it. Both are filled in last, together with the file.
    pub source: (String, String),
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
    Problem { code, file: String::new(), source: Default::default(), pos, text: text.into(), values: Vec::new(), after: Vec::new(), unsure: false, hint: hint.into(), add: Vec::new() }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ty {
    Bool,
    /// Signed or not, and the number of bits.
    Num(bool, u32),
    /// A number whose type is not known yet. Only while types are being worked out.
    Open(usize),
    /// Many values of one type, in a row.
    Array(Flat, Length),
}

/// The type of one element of an array. An array holds no arrays.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Flat { Bool, Num(bool, u32), Open(usize) }

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Length {
    Fixed(u64),
    /// As long as this input of the function, counted from 0. An input `a: [u8]` is as long as itself.
    Of(usize),
}

/// The most elements that an array can have. With it, the sum of two indexes always fits an i32.
pub const LONGEST: u64 = 1 << 30;

impl Flat {
    pub fn ty(self) -> Ty {
        match self {
            Flat::Bool => Ty::Bool,
            Flat::Num(s, b) => Ty::Num(s, b),
            Flat::Open(i) => Ty::Open(i),
        }
    }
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

    pub fn flat(self) -> Option<Flat> {
        match self {
            Ty::Bool => Some(Flat::Bool),
            Ty::Num(s, b) => Some(Flat::Num(s, b)),
            Ty::Open(i) => Some(Flat::Open(i)),
            Ty::Array(..) => None,
        }
    }

    pub fn is_number(self) -> bool {
        matches!(self, Ty::Num(..) | Ty::Open(_))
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
            Ty::Array(of, Length::Fixed(n)) => write!(f, "[{}; {n}]", of.ty()),
            Ty::Array(of, Length::Of(i)) => write!(f, "[{}] as long as input {}", of.ty(), i + 1),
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
    /// A constant and its value: a number, a yes/no value, or an array of those.
    Const(String, Arc<Expr>),
    /// `a[i]`. The array is a name or a constant.
    At(Box<Expr>, Box<Expr>),
    /// `a.len`
    Len(Box<Expr>),
    /// `[1, 2, 3]`
    List(Vec<Expr>),
    /// `[0; 200]`
    Fill(Box<Expr>, Length),
    /// `forall i in 0..n: test`. Later names can have earlier ones in their ends.
    Forall(Vec<(String, Expr, Expr)>, Box<Expr>),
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
    /// `a[i] = value;`
    Put(String, Expr, Expr),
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
    /// Where its body ends.
    pub end: Pos,
    /// Written as `= value;`. Then the first of `ensures` is `result == value`, and the body only returns the value.
    pub short: bool,
}

impl Function {
    /// What a one-line function calculates, as its contract says it.
    pub fn one_line(&self) -> Option<&Expr> {
        match self.ensures.first().map(|e| &e.kind) {
            Some(ExprKind::Two(Op::Eq, _, value)) if self.short => Some(value),
            _ => None,
        }
    }
}

impl Expr {
    /// How tightly it holds together, as in the grammar: a part of something tighter needs parentheses.
    fn level(&self) -> u8 {
        match &self.kind {
            ExprKind::Two(op, ..) => op.level(),
            ExprKind::Not(_) => 4,
            ExprKind::As(..) => 8,
            ExprKind::Neg(_) => 9,
            ExprKind::Num(_) | ExprKind::Bool(_) | ExprKind::Name(_) | ExprKind::Call(..) | ExprKind::If(..) => 10,
            ExprKind::Const(..) | ExprKind::At(..) | ExprKind::Len(_) | ExprKind::List(_) | ExprKind::Fill(..) => 10,
            // Its test goes on as far as it can, so nothing may follow it.
            ExprKind::Forall(..) => 0,
        }
    }
}

impl Op {
    fn level(self) -> u8 {
        match self {
            Op::Implies => 1,
            Op::Or => 2,
            Op::And => 3,
            Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge => 5,
            Op::Add | Op::Sub => 6,
            Op::Mul | Op::Div | Op::Rem => 7,
        }
    }
}

impl fmt::Display for Expr {
    /// The expression as source text, with only the parentheses that it needs. Read again it is the same tree, except that the
    /// type at the end of a number, as in `5u8`, is left out.
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let part = |e: &Expr, level: u8| if e.level() < level { format!("({e})") } else { e.to_string() };
        match &self.kind {
            ExprKind::Num(n) => write!(f, "{n}"),
            ExprKind::Bool(b) => write!(f, "{b}"),
            ExprKind::Name(n) => write!(f, "{n}"),
            ExprKind::Neg(e) => write!(f, "-{}", part(e, 9)),
            ExprKind::Not(e) => write!(f, "not {}", part(e, 4)),
            ExprKind::Two(op, a, b) => {
                // Most group to the left, `implies` to the right, and comparisons not at all.
                let (x, y) = match op { Op::Implies => (2, 1), _ if op.level() == 5 => (6, 6), _ => (op.level(), op.level() + 1) };
                write!(f, "{} {} {}", part(a, x), op.text(), part(b, y))
            }
            ExprKind::Call(n, args) => write!(f, "{n}({})", args.iter().map(|a| a.to_string()).collect::<Vec<_>>().join(", ")),
            ExprKind::If(t, a, b) => match b.kind {
                ExprKind::If(..) => write!(f, "if {t} {{ {a} }} else {b}"),
                _ => write!(f, "if {t} {{ {a} }} else {{ {b} }}"),
            },
            ExprKind::As(e, ty) => write!(f, "{} as {ty}", part(e, 8)),
            ExprKind::Const(n, _) => write!(f, "{n}"),
            ExprKind::At(a, i) => write!(f, "{a}[{i}]"),
            ExprKind::Len(a) => write!(f, "{a}.len"),
            ExprKind::List(all) => write!(f, "[{}]", all.iter().map(|a| a.to_string()).collect::<Vec<_>>().join(", ")),
            ExprKind::Fill(v, Length::Fixed(n)) => write!(f, "[{v}; {n}]"),
            ExprKind::Fill(v, Length::Of(_)) => write!(f, "[{v}; ...]"),
            ExprKind::Forall(names, e) => {
                let names: Vec<String> = names.iter().map(|(n, lo, hi)| format!("{n} in {lo}..{hi}")).collect();
                write!(f, "forall {}: {e}", names.join(", "))
            }
        }
    }
}
