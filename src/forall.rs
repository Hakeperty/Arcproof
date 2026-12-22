//! What may stand inside a `forall`. Trusted: vcgen.rs puts another number in the place of a name of the `forall`, and that is
//! right only for what is let through here.

use crate::ast::*;
use crate::types::fixed;

fn any(e: &Expr, yes: &dyn Fn(&ExprKind) -> bool) -> bool {
    let of = |e: &Expr| any(e, yes);
    yes(&e.kind) || match &e.kind {
        ExprKind::Num(_) | ExprKind::Bool(_) | ExprKind::Name(_) | ExprKind::Const(..) => false,
        ExprKind::Neg(a) | ExprKind::Not(a) | ExprKind::As(a, _) | ExprKind::Len(a) | ExprKind::Fill(a, _) => of(a),
        ExprKind::Two(_, a, b) | ExprKind::At(a, b) => of(a) || of(b),
        ExprKind::Call(_, all) | ExprKind::List(all) => all.iter().any(of),
        ExprKind::If(t, a, b) => of(t) || of(a) || of(b),
        ExprKind::Forall(names, e) => names.iter().any(|(_, lo, hi)| of(lo) || of(hi)) || of(e),
    }
}

/// Is one of these names in it?
pub fn mentions(e: &Expr, names: &[&str]) -> bool {
    any(e, &|k| matches!(k, ExprKind::Name(n) if names.contains(&n.as_str())))
}

/// The first place that needs the value of this name, and not only the length of the array that it is.
pub fn needs(e: &Expr, name: &str) -> Option<Pos> {
    let of = |e: &Expr| needs(e, name);
    match &e.kind {
        ExprKind::Name(n) => (n == name).then_some(e.pos),
        ExprKind::Num(_) | ExprKind::Bool(_) | ExprKind::Const(..) | ExprKind::Len(_) => None,
        ExprKind::Neg(a) | ExprKind::Not(a) | ExprKind::As(a, _) | ExprKind::Fill(a, _) => of(a),
        ExprKind::Two(_, a, b) | ExprKind::At(a, b) => of(a).or_else(|| of(b)),
        ExprKind::Call(_, all) | ExprKind::List(all) => all.iter().find_map(of),
        ExprKind::If(t, a, b) => of(t).or_else(|| of(a)).or_else(|| of(b)),
        ExprKind::Forall(names, e) => names.iter().find_map(|(_, lo, hi)| of(lo).or_else(|| of(hi))).or_else(|| of(e)),
    }
}

/// Does it read an array, in a `forall` or not?
pub fn reads(e: &Expr) -> bool {
    any(e, &|k| matches!(k, ExprKind::At(..)))
}

/// The functions that are called in it.
pub fn calls(e: &Expr) -> Vec<&str> {
    let (mut left, mut out) = (vec![e], Vec::new());
    while let Some(e) = left.pop() {
        match &e.kind {
            ExprKind::Num(_) | ExprKind::Bool(_) | ExprKind::Name(_) | ExprKind::Const(..) => {}
            ExprKind::Neg(a) | ExprKind::Not(a) | ExprKind::As(a, _) | ExprKind::Len(a) | ExprKind::Fill(a, _) => left.push(a),
            ExprKind::Two(_, a, b) | ExprKind::At(a, b) => left.extend([&**a, &**b]),
            ExprKind::Call(n, all) => { out.push(n.as_str()); left.extend(all) }
            ExprKind::List(all) => left.extend(all),
            ExprKind::If(t, a, b) => left.extend([&**t, &**a, &**b]),
            ExprKind::Forall(names, e) => { names.iter().for_each(|(_, lo, hi)| left.extend([lo, hi])); left.push(e) }
        }
    }
    out
}

fn refused(e: &Expr, hint: &str) -> Problem {
    problem("AP0206", e.pos, format!("`{e}` cannot stand in a `forall`"), hint)
}

fn inside(e: &Expr, names: &[&str]) -> Result<(), Problem> {
    if !mentions(e, names) {
        return Ok(());
    }
    match &e.kind {
        ExprKind::Name(_) => Ok(()),
        ExprKind::Neg(a) | ExprKind::Not(a) => inside(a, names),
        ExprKind::Two(Op::Add | Op::Sub | Op::And | Op::Or | Op::Implies | Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge, a, b) => {
            inside(a, names)?;
            inside(b, names)
        }
        ExprKind::Two(Op::Mul, a, b) if fixed(a).is_some() || fixed(b).is_some() => {
            inside(a, names)?;
            inside(b, names)
        }
        ExprKind::Two(Op::Div | Op::Rem, a, b) if fixed(b).is_some_and(|n| !n.is_zero()) => inside(a, names),
        ExprKind::At(_, i) if names.iter().filter(|n| mentions(i, &[n])).count() > 1 => {
            Err(refused(e, "an index can have only one name of the `forall` in it. For every cell of a grid, write `forall i in 0..a.len: ...`; its row is `i / WIDTH` and its column `i % WIDTH`"))
        }
        ExprKind::At(_, i) if reads(i) => Err(refused(e, "an index in a `forall` cannot be an element itself")),
        ExprKind::At(_, i) => inside(i, names),
        ExprKind::Call(..) => Err(refused(e, "a function that is called here cannot get a name of the `forall`. Write out what it calculates")),
        _ => Err(refused(e, "the names of a `forall` can be compared, added, subtracted, multiplied or divided by a fixed number, and used as an index")),
    }
}

pub fn check(names: &[(String, Expr, Expr)], test: &Expr) -> Result<(), Problem> {
    let all: Vec<&str> = names.iter().map(|n| n.0.as_str()).collect();
    for e in names.iter().flat_map(|(_, lo, hi)| [lo, hi]).chain([test]) {
        if any(e, &|k| matches!(k, ExprKind::Forall(..))) {
            return Err(refused(e, "a `forall` cannot stand in another one. One with two names is `forall i in 0..n, j in i..n: ...`"));
        }
    }
    for (_, lo, hi) in names {
        for e in [lo, hi] {
            if mentions(e, &all) && reads(e) {
                return Err(refused(e, "where the second name starts and ends cannot be an element that depends on the first"));
            }
            inside(e, &all)?;
        }
    }
    inside(test, &all)
}
