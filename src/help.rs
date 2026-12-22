//! Words for people: what a slip was probably meant to be, and how to put it right. Not trusted: only messages come from here,
//! and none of them decides whether a program is accepted. What stands between backquotes is meant to be pasted, and
//! tests/hints.rs checks that it then works.

use crate::ast::*;
use crate::bigint::Int;
use crate::types::fixed;
use std::collections::HashMap;

/// How `use` is called elsewhere.
pub const USES: [&str; 5] = ["use", "import", "include", "from", "mod"];

/// What to write instead of something that other languages have.
pub fn instead(found: &str) -> &'static str {
    match found {
        "&&" => "write `and`",
        "||" | "|" => "write `or`",
        "!" => "write `not`",
        "=>" => "write `implies`",
        "=" => "`=` stores a value; `==` compares",
        "not" => "put it in parentheses, as in `a == (not b)`",
        "for" | "loop" | "do" | "until" | "repeat" => "the only loop is `while`, as in `let mut i = 0; while i < 3 decreases 3 - i { i += 1; }`",
        "forall" => "it stands for a yes/no value in a contract: `forall i in 0..a.len: a[i] > 0`",
        "const" => "a constant stands outside of all functions, as in `const WIDTH = 10;`",
        "[" => "an array is `[1, 2, 3]` or `[0; 200]`, and one element of it `a[i]`",
        "match" | "struct" | "enum" => "this version does not have it yet",
        "switch" | "case" => "write `if a == 1 { ... } else if a == 2 { ... } else { ... }`",
        "then" | "?" => "write `if test { a } else { b }`",
        "break" | "continue" => "ArcProof does not have it. Put it into the condition of the loop, or use `return`",
        "requires" | "ensures" => "it goes in front of the `{` of the function",
        "invariant" | "decreases" => "it goes between the condition of a `while` and its `{`",
        "else" => "it goes right behind the `}` of an `if`",
        "++" => "write `x += 1;`",
        "/=" => "write `x = x / n;`",
        "%=" => "write `x = x % n;`",
        "." => "whole numbers have no decimal point, and nothing has methods or parts, except that `a.len` is the length of an array. Functions of a library or a file are called by their own name, as in `max_i64(1, 2)`",
        "::" => "`use math;` brings all functions of the library: call them by their own name, as in `max_i64(1, 2)`. The path of a file goes in quotes",
        w if USES.contains(&w) => "at the top of the file, write `use math;` for the library or `use \"shapes.arcp\";` for a file",
        "^" => "to multiply, write `a * a`",
        "\u{201c}" | "\u{201d}" => "write the plain sign \"",
        "`" => "leave it out",
        _ => "",
    }
}

/// The type that a name of another language stands for.
pub fn type_meant(w: &str) -> Option<&'static str> {
    Some(match w.to_ascii_lowercase().as_str() {
        "boolean" | "bool" => "bool",
        "int" | "integer" | "int32" | "i32" | "number" | "num" => "i32",
        "long" | "int64" | "i64" | "isize" => "i64",
        "short" | "int16" | "i16" => "i16",
        "int8" | "i8" => "i8",
        "uint" | "uint32" | "u32" | "unsigned" => "u32",
        "usize" | "uint64" | "u64" | "size_t" => "u64",
        "uint16" | "u16" => "u16",
        "byte" | "uint8" | "u8" => "u8",
        _ => return None,
    })
}

/// Is this how another language starts to make a name?
pub fn makes_a_name(w: &str) -> bool {
    ["var", "const", "val", "auto", "local", "dim", "my", "final"].contains(&w) || type_meant(w).is_some()
}

/// How many letters have to be put in, left out, changed or swapped to get from one name to the other.
fn distance(a: &str, b: &str) -> usize {
    let (a, b): (Vec<char>, Vec<char>) = (a.to_lowercase().chars().collect(), b.to_lowercase().chars().collect());
    let mut rows = vec![(0..=b.len()).collect::<Vec<_>>()];
    for i in 1..=a.len() {
        let mut row = vec![i];
        for j in 1..=b.len() {
            let mut n = (rows[i - 1][j] + 1).min(row[j - 1] + 1).min(rows[i - 1][j - 1] + (a[i - 1] != b[j - 1]) as usize);
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                n = n.min(rows[i - 2][j - 2] + 1);
            }
            row.push(n);
        }
        rows.push(row);
    }
    rows[a.len()][b.len()]
}

/// The name that is almost the same, if there is one. Short names have to be closer, or everything looks alike.
pub fn nearest<'a>(name: &str, all: impl Iterator<Item = &'a str>) -> Option<&'a str> {
    if name.len() > 60 {
        return None;
    }
    let most = match name.chars().count() { 0..=2 => 0, 3..=5 => 1, 6..=8 => 2, _ => 3 };
    all.filter(|n| *n != name && n.len() <= 80).map(|n| (distance(name, n), n)).filter(|(d, _)| *d <= most).min().map(|(_, n)| n)
}

/// A word with a capital letter that ArcProof writes small, such as `False`.
pub fn small_word(name: &str) -> Option<String> {
    let small = name.to_ascii_lowercase();
    (small != name && crate::parser::RESERVED.contains(&small.as_str())).then_some(small)
}

pub fn no_function(name: &str) -> &'static str {
    match name {
        "println" | "printf" => "write `print(...)`",
        "assert" | "assume" => "what has to be true goes into `requires`, `ensures` or `invariant`",
        "len" => "the length of an array is `a.len`",
        "sum" | "floor" | "round" => "ArcProof does not have it ready-made: write it yourself",
        _ => "",
    }
}

fn expr(kind: ExprKind) -> Expr {
    Expr { pos: Pos(0, 0), kind, ty: Ty::Bool }
}

fn number(n: Int) -> Expr {
    expr(ExprKind::Num(n))
}

fn two(op: Op, a: &Expr, b: &Expr) -> Expr {
    expr(ExprKind::Two(op, Box::new(a.clone()), Box::new(b.clone())))
}

/// Does every value of the first type fit the second?
fn always_fits(a: Ty, b: Ty) -> bool {
    match (a, b) {
        (Ty::Num(..), Ty::Num(..)) => a.range().0 >= b.range().0 && a.range().1 <= b.range().1,
        _ => false,
    }
}

/// The value in another type, for places where it always fits. A plain number takes the type of what it is used with.
fn widened(e: &Expr, to: Ty) -> Expr {
    match &e.kind {
        ExprKind::Num(_) => e.clone(),
        // The narrow step in between is not needed.
        ExprKind::As(a, _) if a.ty == to => (**a).clone(),
        ExprKind::As(a, _) if always_fits(a.ty, to) => widened(a, to),
        _ => expr(ExprKind::As(Box::new(e.clone()), to)),
    }
}

/// Without an `as` that changes nothing.
fn plain(e: &Expr) -> Expr {
    match &e.kind {
        ExprKind::As(a, ty) if a.ty == *ty => plain(a),
        _ => e.clone(),
    }
}

/// How to use a value of one type where another is needed. The types inside the value are not all known yet: `inner` is what
/// stands in front of its last `as`.
pub fn into(e: &Expr, found: Ty, wanted: Ty, inner: Option<Ty>) -> String {
    if let ExprKind::As(a, ty) = &e.kind {
        if inner == Some(wanted) {
            return format!("remove `as {ty}`: `{a}` is {wanted} already");
        }
    }
    let cast = expr(ExprKind::As(Box::new(e.clone()), wanted));
    match (found, wanted) {
        (Ty::Num(..), Ty::Num(..)) if always_fits(found, wanted) => format!("write `{cast}`: every {found} fits {wanted}"),
        (Ty::Num(..), Ty::Num(..)) => {
            let (lo, hi) = wanted.range();
            format!("`{cast}` changes the type, but not every {found} fits: it has to be proven to be from {lo} to {hi}")
        }
        (Ty::Bool, Ty::Num(..) | Ty::Open(_)) => format!("to make a number of it, write `if {e} {{ 1 }} else {{ 0 }}`"),
        (Ty::Array(..), _) | (_, Ty::Array(..)) => String::new(),
        (_, Ty::Bool) => match &e.kind {
            ExprKind::Num(n) if n.is_zero() => "write `false`".into(),
            ExprKind::Num(n) if *n == Int::ONE => "write `true`".into(),
            _ => format!("compare it, as in `{}`", two(Op::Ne, e, &number(Int::ZERO))),
        },
        _ => String::new(),
    }
}

/// How to use two numbers of different types together.
pub fn together(op: Option<Op>, a: &Expr, x: Ty, b: &Expr, y: Ty) -> String {
    if matches!(x, Ty::Array(..)) || matches!(y, Ty::Array(..)) {
        return String::new();
    }
    if x == Ty::Bool || y == Ty::Bool {
        return "a yes/no value and a number do not go together".into();
    }
    // `a + b / 2 as u8` changes only the 2.
    if let (Some(op), ExprKind::As(n, ty)) = (op, &b.kind) {
        if matches!(n.kind, ExprKind::Num(_)) {
            let whole = expr(ExprKind::As(Box::new(two(op, a, n)), *ty));
            return format!("`as {ty}` belongs only to `{n}` here. Remove it, or write `{whole}` to change the whole");
        }
    }
    let cast = |e: &Expr, t| expr(ExprKind::As(Box::new(e.clone()), t));
    if always_fits(x, y) {
        return format!("write `{}`: every {x} fits {y}", cast(a, y));
    }
    if always_fits(y, x) {
        return format!("write `{}`: every {y} fits {x}", cast(b, x));
    }
    match ["i16", "i32", "i64"].iter().filter_map(|t| Ty::named(t)).find(|t| always_fits(x, *t) && always_fits(y, *t)) {
        Some(t) => format!("write `{}` and `{}`: both always fit {t}", cast(a, t), cast(b, t)),
        None => format!("no type holds every {x} and every {y}. `{}` works where it is proven to fit", cast(b, x)),
    }
}

/// What to do about a number that is outside its type.
pub fn other_type(n: &Int, ty: Ty) -> String {
    let holds = |t: &Ty| t.range().0 <= *n && *n <= t.range().1;
    let signed = matches!(ty, Ty::Num(true, _));
    let find = |s: bool| [8, 16, 32, 64].iter().map(|b| Ty::Num(s, *b)).find(holds);
    match find(signed).or_else(|| find(!signed)) {
        Some(t) if n.signum() < 0 && !signed => {
            let near = Ty::Num(true, match ty { Ty::Num(_, bits) => bits, _ => 64 });
            format!("{ty} has no negative numbers. Types that start with `i` have them, such as {}", if holds(&near) { near } else { t })
        }
        Some(t) => format!("use a larger type, such as {t}"),
        None => "no type is large enough for it".into(),
    }
}

/// `fee(cents: u32, member: bool)`
pub fn head(name: &str, params: &[(String, Ty)]) -> String {
    format!("{name}({})", params.iter().map(|(n, t)| format!("{n}: {t}")).collect::<Vec<_>>().join(", "))
}

/// What to do when this calculation may not fit its type. Needs the types that the type checker has filled in.
pub fn does_not_fit(e: &Expr) -> String {
    let ty = e.ty;
    let Ty::Num(signed, bits) = ty else { return String::new() };
    let (lo, hi) = ty.range();
    let zero = number(Int::ZERO);
    let first = |bad: Expr| format!("Check first: when `{bad}` is true, it does not fit");
    let bigger = Ty::Num(true, 64);
    let advice = match &e.kind {
        ExprKind::Neg(a) if bits < 64 => format!("Write `{}` to calculate in {bigger}", expr(ExprKind::Neg(Box::new(widened(a, bigger))))),
        ExprKind::Neg(a) if signed => first(two(Op::Eq, a, &number(lo))),
        ExprKind::Neg(_) => format!("{ty} has no negative numbers"),
        ExprKind::Two(op, a, b) => {
            let (a, b) = (&plain(a), &plain(b));
            let wide = |to: Ty| {
                // A calculation with only numbers in it needs one type to start from.
                let (x, y) = (widened(a, to), widened(b, to));
                let x = if matches!((&x.kind, &y.kind), (ExprKind::Num(_), ExprKind::Num(_))) { expr(ExprKind::As(Box::new(x), to)) } else { x };
                format!("`{}`", two(*op, &x, &y))
            };
            let fixed_number = |e: &Expr| match &e.kind { ExprKind::Num(n) => Some(n.clone()), _ => None };
            let (above, below) = (|x: &Expr, n: Int| two(Op::Gt, x, &number(n)), |x: &Expr, n: Int| two(Op::Lt, x, &number(n)));
            match op {
                Op::Sub if !signed => {
                    let enough = match fixed_number(b) { Some(n) if n == Int::ONE => two(Op::Gt, a, &zero), _ => two(Op::Ge, a, b) };
                    let or = if bits < 64 { format!(", or write {} to calculate in {bigger}", wide(bigger)) } else { String::new() };
                    format!("Check `{enough}` first{or}")
                }
                // Two of the largest u32 fit only u64.
                Op::Mul if ty == Ty::Num(false, 32) => format!("Write {} to calculate in u64", wide(Ty::Num(false, 64))),
                Op::Add | Op::Sub | Op::Mul | Op::Div if bits < 64 => format!("Write {} to calculate in {bigger}", wide(bigger)),
                Op::Add => match (fixed_number(a), fixed_number(b)) {
                    (Some(n), _) | (None, Some(n)) => {
                        let x = if fixed_number(a).is_some() { b } else { a };
                        first(if n.signum() > 0 { above(x, &hi - &n) } else { below(x, &lo - &n) })
                    }
                    _ if !signed => first(two(Op::Gt, a, &two(Op::Sub, &number(hi), b))),
                    _ => first(two(Op::Or, &two(Op::And, &two(Op::Gt, b, &zero), &two(Op::Gt, a, &two(Op::Sub, &number(hi), b))),
                        &two(Op::And, &two(Op::Lt, b, &zero), &two(Op::Lt, a, &two(Op::Sub, &number(lo), b))))),
                },
                Op::Sub => match fixed_number(b) {
                    Some(n) => first(if n.signum() > 0 { below(a, &lo + &n) } else { above(a, &hi + &n) }),
                    None => first(two(Op::Or, &two(Op::And, &two(Op::Lt, b, &zero), &two(Op::Gt, a, &two(Op::Add, &number(hi), b))),
                        &two(Op::And, &two(Op::Gt, b, &zero), &two(Op::Lt, a, &two(Op::Add, &number(lo), b))))),
                },
                Op::Mul => match (fixed_number(a), fixed_number(b)) {
                    (Some(n), _) | (None, Some(n)) if !n.is_zero() => {
                        let x = if fixed_number(a).is_some() { b } else { a };
                        if n == Int::from(-1) {
                            first(two(Op::Eq, x, &number(lo)))
                        } else if !signed {
                            first(above(x, hi.div_rem(&n).0))
                        } else {
                            let (one, other) = (hi.div_rem(&n).0, lo.div_rem(&n).0);
                            first(two(Op::Or, &above(x, one.clone().max(other.clone())), &below(x, one.min(other))))
                        }
                    }
                    // The largest number whose square fits.
                    _ if signed => "There is no larger type. It always fits when both sides are from -3037000499 to 3037000499".into(),
                    _ => "There is no larger type. It always fits when both sides are at most 4294967295".into(),
                },
                Op::Div | Op::Rem => match fixed_number(b) {
                    Some(_) => first(two(Op::Eq, a, &number(lo))),
                    None => first(two(Op::And, &two(Op::Eq, b, &number(Int::from(-1))), &two(Op::Eq, a, &number(lo)))),
                },
                _ => String::new(),
            }
        }
        _ => String::new(),
    };
    let (lo, hi) = ty.range();
    format!("{ty} goes from {lo} to {hi}. {advice}")
}

/// What to do when `e as ty` may change the value: only the limits that the type of e does not have already.
pub fn may_change(e: &Expr, ty: Ty) -> String {
    let ((lo, hi), a) = (ty.range(), plain(e));
    let Ty::Num(..) = e.ty else { return String::new() };
    let low = (e.ty.range().0 < lo).then(|| two(Op::Le, &number(lo.clone()), &a));
    let high = (e.ty.range().1 > hi).then(|| two(Op::Le, &a, &number(hi.clone())));
    let range = match (low, high) {
        (Some(x), Some(y)) => two(Op::And, &x, &y),
        (Some(x), None) | (None, Some(x)) => x,
        (None, None) => return String::new(),
    };
    format!("{ty} goes from {lo} to {hi}. Check `{range}` first")
}

/// The value of an expression, as far as it follows from values that are known. Numbers have no size here.
#[derive(Clone, PartialEq)]
enum Known {
    Num(Int),
    Bool(bool),
}

fn known(e: &Expr, values: &HashMap<String, Known>) -> Option<Known> {
    use Known::*;
    Some(match &e.kind {
        ExprKind::Num(n) => Num(n.clone()),
        ExprKind::Bool(b) => Bool(*b),
        ExprKind::Name(n) => values.get(n)?.clone(),
        ExprKind::Const(_, v) => known(v, values)?,
        ExprKind::Len(_) => match fixed(e) { Some(n) => Num(n), None => values.get(&e.to_string())?.clone() },
        ExprKind::At(a, i) => match (&a.kind, known(i, values)?) {
            (ExprKind::Name(a), Num(i)) => values.get(&format!("{a}[{i}]"))?.clone(),
            _ => return None,
        },
        ExprKind::Neg(a) => match known(a, values)? { Num(n) => Num(-&n), Bool(_) => return None },
        ExprKind::Not(a) => match known(a, values)? { Bool(b) => Bool(!b), Num(_) => return None },
        ExprKind::As(a, _) => known(a, values)?,
        ExprKind::If(t, a, b) => known(if known(t, values)? == Bool(true) { a } else { b }, values)?,
        ExprKind::Two(op, a, b) => match (op, known(a, values)?, known(b, values)?) {
            (Op::Eq, a, b) => Bool(a == b),
            (Op::Ne, a, b) => Bool(a != b),
            (Op::And, Bool(a), Bool(b)) => Bool(a && b),
            (Op::Or, Bool(a), Bool(b)) => Bool(a || b),
            (Op::Implies, Bool(a), Bool(b)) => Bool(!a || b),
            (Op::Lt, Num(a), Num(b)) => Bool(a < b),
            (Op::Le, Num(a), Num(b)) => Bool(a <= b),
            (Op::Gt, Num(a), Num(b)) => Bool(a > b),
            (Op::Ge, Num(a), Num(b)) => Bool(a >= b),
            (Op::Add, Num(a), Num(b)) => Num(&a + &b),
            (Op::Sub, Num(a), Num(b)) => Num(&a - &b),
            (Op::Mul, Num(a), Num(b)) => Num(&a * &b),
            (Op::Div, Num(a), Num(b)) if !b.is_zero() => Num(a.div_rem(&b).0),
            (Op::Rem, Num(a), Num(b)) if !b.is_zero() => Num(a.div_rem(&b).1),
            _ => return None,
        },
        _ => return None,
    })
}

fn call_at(e: &Expr, pos: Pos) -> Option<(&str, &[Expr])> {
    match &e.kind {
        ExprKind::Call(n, args) if e.pos == pos => Some((n, args)),
        ExprKind::Call(_, args) | ExprKind::List(args) => args.iter().find_map(|a| call_at(a, pos)),
        ExprKind::Neg(a) | ExprKind::Not(a) | ExprKind::As(a, _) | ExprKind::Fill(a, _) => call_at(a, pos),
        ExprKind::Two(_, a, b) | ExprKind::At(a, b) => call_at(a, pos).or_else(|| call_at(b, pos)),
        ExprKind::If(t, a, b) => [t, a, b].into_iter().find_map(|e| call_at(e, pos)),
        _ => None,
    }
}

fn call_in(block: &Block, pos: Pos) -> Option<(&str, &[Expr])> {
    block.iter().find_map(|s| match &s.kind {
        StmtKind::Let { value: e, .. } | StmtKind::Set(_, e) | StmtKind::Return(e) => call_at(e, pos),
        StmtKind::Put(_, i, e) => call_at(i, pos).or_else(|| call_at(e, pos)),
        StmtKind::If(t, a, b) => call_at(t, pos).or_else(|| call_in(a, pos)).or_else(|| call_in(b, pos)),
        StmtKind::While { test, body, .. } => call_at(test, pos).or_else(|| call_in(body, pos)),
        StmtKind::Print(all) => all.iter().find_map(|p| match p { Piece::Value(e) => call_at(e, pos), Piece::Text(_) => None }),
    })
}

/// `a and b` as two parts.
pub fn parts<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    match &e.kind {
        ExprKind::Two(Op::And, a, b) => { parts(a, out); parts(b, out) }
        _ => out.push(e),
    }
}

/// For a call that breaks a `requires`: which part of it, and by which value. None when the values do not settle it.
pub fn broken_rule(p: &Problem, f: &Function, functions: &HashMap<&str, &Function>) -> Option<String> {
    let value = |v: &str| match v {
        "true" | "false" => Known::Bool(v == "true"),
        n => Known::Num(match n.strip_prefix('-') { Some(n) => -&Int::parse(n), None => Int::parse(n) }),
    };
    let text = |v: &Known| match v { Known::Num(n) => n.to_string(), Known::Bool(b) => b.to_string() };
    let here: HashMap<String, Known> = p.values.iter().map(|(n, v)| (n.clone(), value(v))).collect();
    let (name, args) = call_in(&f.body, p.pos)?;
    let g = functions.get(name)?;
    let mut given: HashMap<String, Known> = g.params.iter().zip(args).filter_map(|(q, a)| Some((q.0.clone(), known(a, &here)?))).collect();
    // What is shown of an array has names such as `a.len` and `a[3]`.
    for (q, a) in g.params.iter().zip(args) {
        if let ExprKind::Name(a) = &a.kind {
            given.extend(here.iter().filter_map(|(n, v)| Some((format!("{}{}", q.0, n.strip_prefix(a.as_str()).filter(|r| r.starts_with(['.', '[']))?), v.clone()))));
        }
        if let Some(n) = fixed(&expr(ExprKind::Len(Box::new(a.clone())))) {
            given.insert(format!("{}.len", q.0), Known::Num(n));
        }
    }
    let mut rules = Vec::new();
    g.requires.iter().filter(|r| p.text.ends_with(&format!("requires {r}"))).for_each(|r| parts(r, &mut rules));
    let rule = rules.into_iter().find(|r| known(r, &given) == Some(Known::Bool(false)))?;
    if let ExprKind::Two(op, a, b) = &rule.kind {
        let (x, y) = (known(a, &given)?, known(b, &given)?);
        let limit = |e: &Expr, v: &Known| if matches!(e.kind, ExprKind::Num(_) | ExprKind::Bool(_)) { text(v) } else { format!("`{e}`, which is {}", text(v)) };
        let how = match op {
            Op::Le => "is above", Op::Lt => "is not below", Op::Ge => "is below", Op::Gt => "is not above", Op::Eq => "is not", Op::Ne => "is",
            _ => return None,
        };
        // `1 <= x` says something about x, so x comes first.
        return Some(match (&a.kind, op) {
            (ExprKind::Num(_), Op::Le) => format!("`{b}` is {} here, and that is below {}", text(&y), text(&x)),
            (ExprKind::Num(_), Op::Lt) => format!("`{b}` is {} here, and that is not above {}", text(&y), text(&x)),
            _ => format!("`{a}` is {} here, and that {how} {}", text(&x), limit(b, &y)),
        });
    }
    let used: Vec<String> = g.params.iter().filter_map(|q| Some(format!("`{}` is {}", q.0, text(given.get(&q.0)?)))).collect();
    Some(format!("{} here, so `{rule}` is false", used.join(", ")))
}

/// The line at a place, and a mark under it: the word or number that starts there, or one sign.
pub fn shown(src: &str, pos: Pos) -> Option<(String, String)> {
    let src = src.strip_prefix('\u{feff}').unwrap_or(src);
    // Nothing in a file may change what a terminal shows around it.
    let plain = |c: char| match c {
        '\t' => ' ',
        '\u{200b}'..='\u{200f}' | '\u{202a}'..='\u{202e}' | '\u{2066}'..='\u{2069}' | '\u{feff}' => '?',
        c if c.is_control() => '?',
        c => c,
    };
    let line: Vec<char> = src.split('\n').nth(pos.0.checked_sub(1)? as usize)?.trim_end_matches('\r').chars().map(plain).collect();
    let at = (pos.1.checked_sub(1)? as usize).min(line.len());
    let same = line[at..].iter().take_while(|c| c.is_alphanumeric() || **c == '_').count();
    let signs = ["==", "!=", "<=", ">=", "&&", "||", "->", "=>", "+=", "-=", "*=", "/=", "%=", "++"];
    let two: String = line[at..].iter().take(2).collect();
    let long = if same > 0 { same } else if signs.contains(&two.as_str()) { 2 } else { 1 };
    // Only a part of a very long line.
    let from = if at > 100 { at - 60 } else { 0 };
    let to = line.len().min(from + 160);
    let mark: String = " ".repeat(at - from) + &"^".repeat(long.min(from + 161 - at));
    Some((line[from..to].iter().collect::<String>().trim_end().to_string(), mark))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn near_names_are_found_and_far_ones_not() {
        let all = ["cents", "member", "total", "a", "b", "is_leap"];
        for (name, want) in [("cent", Some("cents")), ("mebmer", Some("member")), ("totla", Some("total")), ("isleap", Some("is_leap")), ("c", None), ("price", None), ("Cents", Some("cents"))] {
            assert_eq!(nearest(name, all.into_iter()), want, "{name}");
        }
    }

    #[test]
    fn a_line_is_shown_without_what_moves_the_terminal() {
        assert_eq!(shown("a\n\tb \u{1b}[31m\u{202e}c;", Pos(2, 2)), Some((" b ?[31m?c;".into(), " ^".into())));
        assert_eq!(shown("return 1", Pos(1, 9)), Some(("return 1".into(), "        ^".into())));
        assert_eq!(shown("a", Pos(5, 1)), None);
        let (line, mark) = shown(&("x".repeat(500) + " bad"), Pos(1, 502)).unwrap();
        assert!(line.ends_with("bad") && mark.trim() == "^^^");
    }
}
