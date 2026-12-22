//! Looks for invariants that are missing. Not trusted: what it finds is only text for the user, and is proven like any other
//! invariant once it is in the program.
//!
//! It guesses many comparisons per loop and puts all of them in. Then it takes out those that are not proven, again and again,
//! because the others may have needed them. What stays holds together. (As in "Houdini, an annotation assistant", 2001.)
//! If that is enough to prove the function, it takes out what is not needed.

use crate::ast::*;
use crate::bigint::Int;
use crate::logic::{Formula, Lin, Var};
use crate::instances::settle;
use crate::products::Settled;
use crate::prove::Effort;
use crate::types::fixed;
use crate::vcgen::questions;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// One guess has to be proven quickly, or it is not a simple one.
const QUICK: u64 = 80_000_000;
/// Guesses for one loop, and for all loops of a function together. Every question about a guess holds all the guesses before
/// it, so ten times as many need a hundred times the memory.
const MOST: usize = 200;
const ALL: usize = 400;

type Functions<'a> = HashMap<&'a str, &'a Function>;
/// Lowest and highest value.
type Range = (Int, Int);
/// How much a pass adds to each name that it changes, or None when that is not clear.
type Steps = BTreeMap<Var, Option<Range>>;

fn number(n: Int) -> Expr {
    Expr { pos: Pos(0, 0), kind: ExprKind::Num(n), ty: Ty::Bool }
}

fn two(op: Op, a: Expr, b: Expr) -> Expr {
    Expr { pos: Pos(0, 0), kind: ExprKind::Two(op, Box::new(a), Box::new(b)), ty: Ty::Bool }
}

fn add(a: &Range, b: &Range) -> Range {
    (&a.0 + &b.0, &a.1 + &b.1)
}

fn negative(a: &Range) -> Range {
    (-&a.1, -&a.0)
}

fn times(a: &Range, n: &Int) -> Range {
    let (x, y) = (&a.0 * n, &a.1 * n);
    if x <= y { (x, y) } else { (y, x) }
}

/// Is every name in it one of these, and nothing in it that a contract cannot say?
fn sayable(e: &Expr, names: &HashSet<&str>) -> bool {
    match &e.kind {
        ExprKind::Num(_) | ExprKind::Bool(_) => true,
        ExprKind::Name(n) => names.contains(n.as_str()),
        ExprKind::Neg(a) | ExprKind::Not(a) => sayable(a, names),
        ExprKind::Two(_, a, b) => sayable(a, names) && sayable(b, names),
        ExprKind::If(t, a, b) => [t, a, b].iter().all(|e| sayable(e, names)),
        ExprKind::Call(..) | ExprKind::As(..) | ExprKind::List(_) | ExprKind::Fill(..) => false,
        ExprKind::Const(..) => true,
        ExprKind::At(a, b) => sayable(a, names) && sayable(b, names),
        ExprKind::Len(a) => sayable(a, names),
        ExprKind::Forall(bound, test) => {
            let mut names = names.clone();
            bound.iter().all(|(n, lo, hi)| { let ok = sayable(lo, &names) && sayable(hi, &names); names.insert(n); ok }) && sayable(test, &names)
        }
    }
}

/// The expression with other expressions for some names, and without `as`, which keeps the value anyway.
fn put_in(e: &Expr, with: &HashMap<&str, Expr>) -> Expr {
    let kind = match &e.kind {
        ExprKind::Name(n) => return with.get(n.as_str()).unwrap_or(e).clone(),
        ExprKind::As(a, _) => return put_in(a, with),
        ExprKind::Neg(a) => ExprKind::Neg(Box::new(put_in(a, with))),
        ExprKind::Not(a) => ExprKind::Not(Box::new(put_in(a, with))),
        ExprKind::Two(op, a, b) => ExprKind::Two(*op, Box::new(put_in(a, with)), Box::new(put_in(b, with))),
        ExprKind::If(t, a, b) => ExprKind::If(Box::new(put_in(t, with)), Box::new(put_in(a, with)), Box::new(put_in(b, with))),
        ExprKind::At(a, i) => ExprKind::At(Box::new(put_in(a, with)), Box::new(put_in(i, with))),
        ExprKind::Len(a) => ExprKind::Len(Box::new(put_in(a, with))),
        ExprKind::Forall(names, test) => ExprKind::Forall(names.iter().map(|(n, lo, hi)| (n.clone(), put_in(lo, with), put_in(hi, with))).collect(), Box::new(put_in(test, with))),
        k => k.clone(),
    };
    Expr { pos: e.pos, kind, ty: e.ty }
}

/// Give every name in an expression another one.
fn rename(e: &mut Expr, to: &dyn Fn(&str) -> String) {
    match &mut e.kind {
        ExprKind::Name(n) => *n = to(n),
        ExprKind::Neg(a) | ExprKind::Not(a) | ExprKind::As(a, _) | ExprKind::Len(a) | ExprKind::Fill(a, _) => rename(a, to),
        ExprKind::Two(_, a, b) | ExprKind::At(a, b) => { rename(a, to); rename(b, to) }
        ExprKind::If(t, a, b) => [t, a, b].into_iter().for_each(|e| rename(e, to)),
        ExprKind::Call(_, args) | ExprKind::List(args) => args.iter_mut().for_each(|a| rename(a, to)),
        ExprKind::Forall(names, e) => {
            // Its own names can also be names of a block that has ended.
            let own: Vec<String> = names.iter().map(|n| n.0.clone()).collect();
            let to = |n: &str| if own.iter().any(|o| o == n) { n.into() } else { to(n) };
            names.iter_mut().for_each(|(_, lo, hi)| { rename(lo, &to); rename(hi, &to) });
            rename(e, &to);
        }
        ExprKind::Num(_) | ExprKind::Bool(_) | ExprKind::Const(..) => {}
    }
}

/// The same function, where a name that was used before in a block that has ended is a new one, `x#2`: here every name of the
/// function is in one list.
fn apart(f: &Function) -> Function {
    fn go(b: &mut Block, seen: &mut Vec<(String, String)>, had: &mut HashMap<String, usize>) {
        let outside = seen.len();
        for s in b {
            let now = |seen: &[(String, String)], e: &mut Expr| rename(e, &|n| seen.iter().find(|s| s.0 == n).map_or(n.into(), |s| s.1.clone()));
            match &mut s.kind {
                StmtKind::Let { name, value, .. } => {
                    now(seen, value);
                    let times = had.entry(name.clone()).or_default();
                    *times += 1;
                    let new = if *times == 1 { name.clone() } else { format!("{name}#{times}") };
                    seen.push((std::mem::replace(name, new.clone()), new));
                }
                StmtKind::Set(name, value) => {
                    now(seen, value);
                    if let Some(s) = seen.iter().find(|s| s.0 == *name) {
                        *name = s.1.clone();
                    }
                }
                StmtKind::Put(name, at, value) => {
                    now(seen, at);
                    now(seen, value);
                    if let Some(s) = seen.iter().find(|s| s.0 == *name) {
                        *name = s.1.clone();
                    }
                }
                StmtKind::If(test, then, other) => { now(seen, test); go(then, seen, had); go(other, seen, had) }
                StmtKind::While { test, invariants, decreases, body, .. } => {
                    invariants.iter_mut().chain([test, decreases]).for_each(|e| now(seen, e));
                    go(body, seen, had);
                }
                StmtKind::Return(e) => now(seen, e),
                StmtKind::Print(all) => all.iter_mut().for_each(|p| if let Piece::Value(e) = p { now(seen, e) }),
            }
        }
        seen.truncate(outside);
    }
    let mut f = f.clone();
    go(&mut f.body, &mut Vec::new(), &mut HashMap::new());
    f
}

/// The comparisons in a condition, and the yes/no parts that are none.
fn atoms<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    match &e.kind {
        ExprKind::Two(Op::And | Op::Or, a, b) => { atoms(a, out); atoms(b, out) }
        ExprKind::Not(a) => atoms(a, out),
        _ => out.push(e),
    }
}

/// Every `forall` with one name in it.
fn foralls<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    match &e.kind {
        ExprKind::Forall(names, _) if names.len() == 1 => out.push(e),
        ExprKind::Not(a) => foralls(a, out),
        ExprKind::Two(_, a, b) => { foralls(a, out); foralls(b, out) }
        _ => {}
    }
}

/// Gives every part of a guess the place of the guess, so that a question about any of them is one about the guess.
fn mark(e: &mut Expr, pos: Pos) {
    e.pos = pos;
    match &mut e.kind {
        ExprKind::Neg(a) | ExprKind::Not(a) | ExprKind::As(a, _) | ExprKind::Len(a) | ExprKind::Fill(a, _) => mark(a, pos),
        ExprKind::Two(_, a, b) | ExprKind::At(a, b) => { mark(a, pos); mark(b, pos) }
        ExprKind::If(t, a, b) => [t, a, b].into_iter().for_each(|e| mark(e, pos)),
        ExprKind::Call(_, all) | ExprKind::List(all) => all.iter_mut().for_each(|e| mark(e, pos)),
        ExprKind::Forall(names, e) => { names.iter_mut().for_each(|(_, lo, hi)| { mark(lo, pos); mark(hi, pos) }); mark(e, pos) }
        ExprKind::Num(_) | ExprKind::Bool(_) | ExprKind::Name(_) | ExprKind::Const(..) => {}
    }
}

/// A name, or `a.len`, which is in the list of names as one.
fn named(name: &str) -> Expr {
    let of = |n: &str| Expr { pos: Pos(0, 0), kind: ExprKind::Name(n.into()), ty: Ty::Bool };
    match name.strip_suffix(".len") {
        Some(a) => Expr { pos: Pos(0, 0), kind: ExprKind::Len(Box::new(of(a))), ty: Ty::Bool },
        None => of(name),
    }
}

struct Finder<'a> {
    f: &'a Function,
    names: Vec<(&'a str, Ty)>,
    /// Which of `names` can be seen here, by their place in it.
    seen: Vec<Var>,
    /// What a name was last given, in names that never change. Often right, never relied on.
    start: HashMap<Var, Lin>,
    /// Which array an array was made from.
    copy: HashMap<Var, &'a str>,
    /// Comparisons that were true at some time before.
    before: Vec<Expr>,
    /// What the function returns.
    returned: Vec<Expr>,
    out: Vec<(Pos, Vec<Expr>)>,
}

impl<'a> Finder<'a> {
    fn var(&self, name: &str) -> Option<Var> {
        self.names.iter().position(|n| n.0 == name)
    }

    /// The expression as a sum, when it is one.
    fn sum(&self, e: &Expr) -> Option<Lin> {
        Some(match &e.kind {
            _ if fixed(e).is_some() => Lin::num(fixed(e)?),
            ExprKind::Name(n) => match self.names[self.var(n)?].1 { ty if !ty.is_number() => return None, _ => Lin::var(self.var(n)?) },
            ExprKind::Len(a) => match &a.kind { ExprKind::Name(n) => Lin::var(self.var(&format!("{n}.len"))?), _ => return None },
            ExprKind::Neg(a) => self.sum(a)?.times(&Int::from(-1)),
            ExprKind::As(a, _) => self.sum(a)?,
            ExprKind::Two(Op::Add, a, b) => self.sum(a)?.add(&self.sum(b)?),
            ExprKind::Two(Op::Sub, a, b) => self.sum(a)?.sub(&self.sum(b)?),
            ExprKind::Two(Op::Mul, a, b) => match (fixed(a), fixed(b)) {
                (_, Some(n)) => self.sum(a)?.times(&n),
                (Some(n), _) => self.sum(b)?.times(&n),
                _ => return None,
            },
            _ => return None,
        })
    }

    /// The comparison as "this sum is at most 0". For `==` and `!=` both directions, because either may be meant.
    fn sums(&self, e: &Expr) -> Vec<Lin> {
        let ExprKind::Two(op, a, b) = &e.kind else { return Vec::new() };
        let (Some(a), Some(b)) = (self.sum(a), self.sum(b)) else { return Vec::new() };
        let one = Lin::num(Int::ONE);
        match op {
            Op::Lt => vec![a.sub(&b).add(&one)],
            Op::Le => vec![a.sub(&b)],
            Op::Gt => vec![b.sub(&a).add(&one)],
            Op::Ge => vec![b.sub(&a)],
            Op::Eq | Op::Ne => vec![a.sub(&b), b.sub(&a)],
            _ => Vec::new(),
        }
    }

    /// The values that an expression can have, from the types and from comparisons with one name in them.
    fn range(&self, e: &Expr) -> Option<Range> {
        Some(match &e.kind {
            _ if fixed(e).is_some() => (fixed(e)?, fixed(e)?),
            ExprKind::Name(n) => {
                let v = self.var(n)?;
                if !self.names[v].1.is_number() {
                    return None;
                }
                let (mut lo, mut hi) = self.names[v].1.range();
                for s in self.before.iter().filter(|b| !matches!(b.kind, ExprKind::Two(Op::Ne, ..))).flat_map(|b| self.sums(b)) {
                    match s.terms.get(&v) {
                        Some(c) if s.terms.len() == 1 && *c == Int::ONE => hi = hi.min(-&s.k),
                        Some(c) if s.terms.len() == 1 && *c == Int::from(-1) => lo = lo.max(s.k),
                        _ => {}
                    }
                }
                (lo, hi)
            }
            ExprKind::Neg(a) => negative(&self.range(a)?),
            ExprKind::As(a, _) => self.range(a)?,
            ExprKind::Two(Op::Add, a, b) => add(&self.range(a)?, &self.range(b)?),
            ExprKind::Two(Op::Sub, a, b) => add(&self.range(a)?, &negative(&self.range(b)?)),
            ExprKind::Two(Op::Mul, a, b) => match (fixed(a), fixed(b)) {
                (_, Some(n)) => times(&self.range(a)?, &n),
                (Some(n), _) => times(&self.range(b)?, &n),
                _ => return None,
            },
            ExprKind::Two(Op::Div, a, b) => {
                let (r, n) = (self.range(a)?, fixed(b)?);
                let (x, y) = (r.0.div_rem(&n).0, r.1.div_rem(&n).0);
                if x <= y { (x, y) } else { (y, x) }
            }
            ExprKind::Two(Op::Rem, a, b) => {
                let (r, most) = (self.range(a)?, &fixed(b)?.abs() - &Int::ONE);
                (if r.0.signum() < 0 { r.0.max(-&most) } else { Int::ZERO }, if r.1.signum() > 0 { r.1.min(most) } else { Int::ZERO })
            }
            _ => return None,
        })
    }

    /// What `name = e` adds to the name.
    fn step(&self, v: Var, e: &Expr) -> Option<Range> {
        match &e.kind {
            ExprKind::Name(n) if self.var(n) == Some(v) => Some((Int::ZERO, Int::ZERO)),
            ExprKind::As(a, _) => self.step(v, a),
            ExprKind::Two(Op::Add, a, b) => match self.step(v, a) {
                Some(s) => Some(add(&s, &self.range(b)?)),
                None => Some(add(&self.step(v, b)?, &self.range(a)?)),
            },
            ExprKind::Two(Op::Sub, a, b) => Some(add(&self.step(v, a)?, &negative(&self.range(b)?))),
            // x / n is less than x by more the larger x is.
            ExprKind::Two(Op::Div, a, b) if self.step(v, a) == Some((Int::ZERO, Int::ZERO)) => {
                let ((lo, hi), n) = (self.range(a)?, fixed(b)?);
                (lo.signum() >= 0 && n > Int::ONE).then(|| (&hi.div_rem(&n).0 - &hi, &lo.div_rem(&n).0 - &lo))
            }
            _ => None,
        }
    }

    /// For each name that moves by the same amount in every pass: its value, when `y` counts the passes from `y0` on.
    fn moved(&self, steps: &Steps, y: Var) -> Vec<(Var, Lin)> {
        let (Some(Some((dy, same))), Some(y0)) = (steps.get(&y), self.start.get(&y)) else { return Vec::new() };
        if dy != same || dy.abs() != Int::ONE {
            return Vec::new();
        }
        let passes = Lin::var(y).sub(y0).times(dy);
        steps.iter().filter_map(|(x, by)| {
            let (lo, hi) = by.as_ref()?;
            (*x != y && lo == hi).then_some(())?;
            Some((*x, self.start.get(x)?.add(&passes.times(lo))))
        }).collect()
    }

    /// The name that a condition like `k < n` or `k > n` compares, and where it stops when it moves one at a time.
    fn stops(&self, test: &Expr, steps: &Steps) -> Vec<(Var, Lin)> {
        let mut tests = Vec::new();
        atoms(test, &mut tests);
        tests.iter().filter_map(|t| {
            let ExprKind::Two(op, a, b) = &t.kind else { return None };
            let (ExprKind::Name(a), b) = (&a.kind, self.sum(b)?) else { return None };
            let v = self.var(a)?;
            let by = Int::from(match op { Op::Le => 1, Op::Ge => -1, Op::Lt | Op::Gt | Op::Ne => 0, _ => return None });
            (steps.contains_key(&v) && !b.terms.keys().any(|w| steps.contains_key(w))).then(|| (v, b.add(&Lin::num(by))))
        }).collect()
    }

    /// How often a loop inside another one runs, when that is a fixed number: from `let mut c = 0;` in `block` to `c < 8`.
    fn passes(&self, block: &Block, test: &Expr, steps: &Steps) -> Option<Int> {
        let (c, end) = self.stops(test, steps).into_iter().next()?;
        let first = block.iter().find_map(|s| match &s.kind {
            StmtKind::Let { name, value, .. } if self.var(name) == Some(c) => fixed(value),
            _ => None,
        })?;
        let (dy, same) = steps.get(&c)?.as_ref()?;
        let n = &(&end.k - &first) * dy;
        (end.terms.is_empty() && dy == same && dy.abs() == Int::ONE && n.signum() >= 0).then_some(n)
    }

    /// What a block adds to each name it changes. None when every path returns.
    fn steps(&self, block: &Block) -> Option<Steps> {
        let mut out = Steps::new();
        let follow = |out: &mut Steps, v: Var, by: Option<Range>| {
            let zero = Some((Int::ZERO, Int::ZERO));
            let old = out.get(&v).cloned().unwrap_or(zero);
            out.insert(v, old.and_then(|o| by.map(|b| add(&o, &b))));
        };
        for s in block {
            match &s.kind {
                StmtKind::Set(n, e) => { let v = self.var(n)?; follow(&mut out, v, self.step(v, e)) }
                StmtKind::If(_, then, other) => match (self.steps(then), self.steps(other)) {
                    (None, None) => return None,
                    (Some(one), None) | (None, Some(one)) => one.into_iter().for_each(|(v, by)| follow(&mut out, v, by)),
                    (Some(a), Some(b)) => {
                        let zero = Some((Int::ZERO, Int::ZERO));
                        let all: HashSet<Var> = a.keys().chain(b.keys()).copied().collect();
                        for v in all {
                            let (x, y) = (a.get(&v).unwrap_or(&zero), b.get(&v).unwrap_or(&zero));
                            let by = x.as_ref().zip(y.as_ref()).map(|(x, y)| ((&x.0).min(&y.0).clone(), (&x.1).max(&y.1).clone()));
                            follow(&mut out, v, by);
                        }
                    }
                },
                StmtKind::While { test, body, .. } => {
                    let inner = self.steps(body).unwrap_or_default();
                    let n = self.passes(block, test, &inner);
                    inner.iter().for_each(|(v, by)| follow(&mut out, *v, by.as_ref().zip(n.as_ref()).map(|(by, n)| times(by, n))));
                }
                StmtKind::Return(_) => return None,
                StmtKind::Put(n, ..) => { let v = self.var(n)?; out.insert(v, None); }
                StmtKind::Let { .. } | StmtKind::Print(_) => {}
            }
        }
        Some(out)
    }

    /// `sum <= 0`, or `sum == 0`, as a person would write it: `k < n` and not `k - n + 1 <= 0`.
    fn written(&self, sum: &Lin, op: Op) -> Option<Expr> {
        let g = sum.terms.values().fold(Int::ZERO, |g, c| g.gcd(c));
        if g.is_zero() || (op == Op::Eq && !sum.k.div_rem(&g).1.is_zero()) {
            return None;
        }
        let k = sum.k.div_ceil(&g);
        let side = |sign: i32, k: Int| {
            let parts = sum.terms.iter().filter(|(_, c)| c.signum() == sign).map(|(v, c)| {
                let name = named(self.names[*v].0);
                let c = c.div_rem(&g).0.abs();
                if c == Int::ONE { name } else { two(Op::Mul, number(c), name) }
            });
            let sum = parts.reduce(|a, b| two(Op::Add, a, b));
            match sum {
                None => number(k),
                Some(s) if k.is_zero() => s,
                Some(s) => two(Op::Add, s, number(k)),
            }
        };
        let left = sum.terms.values().any(|c| c.signum() > 0);
        let right = sum.terms.values().any(|c| c.signum() < 0);
        let alone = |sign| sum.terms.iter().filter(|(_, c)| c.signum() == sign).map(|(_, c)| c.clone()).eq([&g * &Int::from(sign as i128)]);
        Some(match (left, right) {
            // `cells == 8 * row` and not the other way round.
            (true, true) if op == Op::Eq && !(alone(1) && k.signum() <= 0) && alone(-1) && k.signum() >= 0 => two(op, side(-1, Int::ZERO), side(1, k)),
            // One side has only a number, which may be below zero.
            (true, false) => two(op, side(1, Int::ZERO), number(-&k)),
            (false, true) => two(op, number(k), side(-1, Int::ZERO)),
            _ if op == Op::Le && k == Int::ONE => two(Op::Lt, side(1, Int::ZERO), side(-1, Int::ZERO)),
            _ if k.signum() > 0 => two(op, side(1, k), side(-1, Int::ZERO)),
            _ => two(op, side(1, Int::ZERO), side(-1, -&k)),
        })
    }

    fn guesses(&self, test: &Expr, body: &Block) -> Vec<Expr> {
        let steps = self.steps(body).unwrap_or_default();
        let is_changed = |v: Var| steps.contains_key(&v);
        let here: HashSet<&str> = self.seen.iter().map(|v| self.names[*v].0).collect();
        let mine: Vec<Var> = steps.keys().copied().filter(|v| self.seen.contains(v)).collect();
        let nums: Vec<Var> = mine.iter().copied().filter(|v| self.names[*v].1.is_number()).collect();
        let name = |v: Var| named(self.names[v].0);
        let (one, mut out) = (Lin::num(Int::ONE), Vec::new());
        // Short and likely ones first: what is not needed is taken out from the back.
        let mut say = |e: Option<Expr>| out.extend(e.into_iter().filter(|e| sayable(e, &here)));

        // The condition was true a pass ago, so it is off by at most what one pass adds.
        let mut tests = Vec::new();
        atoms(test, &mut tests);
        let own = tests.len();
        fn inside<'b>(b: &'b Block, out: &mut Vec<&'b Expr>) {
            for s in b {
                if let StmtKind::If(t, a, b) = &s.kind {
                    atoms(t, out);
                    inside(a, out);
                    inside(b, out);
                }
            }
        }
        inside(body, &mut tests);
        for (i, t) in tests.iter().enumerate() {
            for s in self.sums(t) {
                let by = s.terms.iter().try_fold(Int::ZERO, |n, (v, c)| match steps.get(v) {
                    None => Some(n),
                    Some(r) => r.as_ref().map(|r| &n + &times(r, c).1),
                });
                if !s.terms.keys().any(|v| is_changed(*v)) {
                    continue;
                }
                if i < own {
                    if let Some(by) = by.filter(|b| b.signum() > 0) {
                        say(self.written(&s.sub(&Lin::num(by)), Op::Le));
                    }
                }
                say(self.written(&s.sub(&one), Op::Le));
                say(self.written(&s, Op::Le));
            }
        }

        // `if 3 * mid <= a { low = mid; } else { high = mid; }`: what was tested is then true of low, and its opposite of high.
        let mut given = Vec::new();
        fn gives<'b>(b: &'b Block, out: &mut Vec<(&'b str, &'b Expr)>) {
            for s in b {
                match &s.kind {
                    StmtKind::Set(n, e) => out.push((n, e)),
                    StmtKind::If(_, a, b) => { gives(a, out); gives(b, out) }
                    _ => {}
                }
            }
        }
        gives(body, &mut given);
        for t in &tests[own..] {
            for s in self.sums(t) {
                for (x, e) in &given {
                    let (Some(x), Some(e)) = (self.var(x), self.sum(e)) else { continue };
                    for (y, c) in &s.terms {
                        // e is y plus a fixed number, so y is x minus that.
                        let rest = e.sub(&Lin::var(*y));
                        if rest.terms.is_empty() && *y != x {
                            let s = s.plus(c, &Lin::var(x).sub(&e));
                            say(self.written(&s, Op::Le));
                            say(self.written(&one.sub(&s), Op::Le));
                        }
                    }
                }
            }
        }

        // The value at the start, when it only goes one way from there.
        for v in &nums {
            if let Some(s) = self.start.get(v) {
                say(self.written(&s.sub(&Lin::var(*v)), Op::Le));
                say(self.written(&Lin::var(*v).sub(s), Op::Le));
            }
        }

        // One name changes by the same amount in every pass, so it counts the passes: the others have moved by so many steps.
        for y in &nums {
            let Some(Some((dy, same))) = steps.get(y) else { continue };
            let Some(y0) = self.start.get(y) else { continue };
            if dy != same || dy.is_zero() {
                continue;
            }
            // size * passes
            let passes = Lin::var(*y).sub(y0).times(&Int::from(dy.signum() as i128));
            let size = dy.abs();
            if size > Int::ONE && y0.terms.is_empty() {
                say(Some(two(Op::Eq, two(Op::Rem, name(*y), number(size.clone())), number(y0.k.div_rem(&size).1))));
            }
            for x in nums.iter().filter(|x| *x != y) {
                let (Some(Some((lo, hi))), Some(x0)) = (steps.get(x), self.start.get(x)) else { continue };
                let moved = Lin::var(*x).sub(x0).times(&size);
                if lo == hi {
                    say(self.written(&moved.sub(&passes.times(lo)), Op::Eq));
                } else {
                    say(self.written(&moved.sub(&passes.times(hi)), Op::Le));
                    say(self.written(&passes.times(lo).sub(&moved), Op::Le));
                }
            }
        }

        // What was true before, about the value that a changed name had then.
        for b in &self.before {
            for s in self.sums(b) {
                if s.terms.keys().any(|v| is_changed(*v)) {
                    say(self.written(&s, Op::Le));
                }
                for (x, x0) in nums.iter().filter_map(|x| Some((*x, self.start.get(x)?))) {
                    if x0.terms.len() == 1 && x0.k.is_zero() {
                        let p = *x0.terms.keys().next().unwrap();
                        if let Some(c) = s.terms.get(&p) {
                            say(self.written(&s.sub(&Lin::var(p).times(c)).add(&Lin::var(x).times(c)), Op::Le));
                        }
                    }
                }
            }
        }

        // What the function promises, about what it will return, and for the passes so far instead of all of them.
        if let Some((r, ..)) = &self.f.result {
            let mut promises = Vec::new();
            for e in &self.f.ensures {
                fn both<'b>(e: &'b Expr, out: &mut Vec<&'b Expr>) {
                    match &e.kind {
                        ExprKind::Two(Op::And, a, b) => { both(a, out); both(b, out) }
                        _ => out.push(e),
                    }
                }
                both(e, &mut promises);
            }
            // `k < n` in the condition: k goes where n is.
            let mut goes: Vec<Option<(&str, Expr)>> = vec![None];
            for t in &tests[..own] {
                if let ExprKind::Two(_, a, b) = &t.kind {
                    if let (Some(k), ExprKind::Name(n)) = (self.sum(a).filter(|k| k.terms.keys().any(|v| is_changed(*v))), &b.kind) {
                        if k.terms.len() == 1 {
                            goes.push(Some((n, (**a).clone())));
                        }
                    }
                }
            }
            for e in &promises {
                for back in &self.returned {
                    for go in &goes {
                        let mut with = HashMap::from([(r.as_str(), back.clone())]);
                        if let Some((n, k)) = go {
                            with.insert(*n, k.clone());
                        }
                        let e = put_in(e, &with);
                        let sums = self.sums(&e);
                        match &e.kind {
                            ExprKind::Two(Op::Eq, ..) if sums.len() == 2 => say(self.written(&sums[0], Op::Eq)),
                            _ if sums.len() == 1 => say(self.written(&sums[0], Op::Le)),
                            _ => say(Some(e)),
                        }
                    }
                }
            }
        }

        // Order between a name that changes and every other.
        for x in &nums {
            for y in self.seen.iter().filter(|y| self.names[**y].1.is_number() && *y != x && (!is_changed(**y) || x < y)) {
                let d = Lin::var(*x).sub(&Lin::var(*y));
                for s in [d.clone(), d.times(&Int::from(-1))] {
                    say(self.written(&s, Op::Le));
                    say(self.written(&s.add(&one), Op::Le));
                }
            }
            say(self.written(&Lin::var(*x).times(&Int::from(-1)), Op::Le));
        }
        for b in mine.iter().filter(|v| self.names[**v].1 == Ty::Bool) {
            say(Some(name(*b)));
            say(Some(Expr { pos: Pos(0, 0), kind: ExprKind::Not(Box::new(name(*b))), ty: Ty::Bool }));
        }

        out.extend(self.about_arrays(&tests[..own], &steps, &mine).into_iter().filter(|e| sayable(e, &here)));
        let mut had = HashSet::new();
        out.retain(|e| had.insert(e.to_string()));
        out
    }

    /// Each `forall` of the contract, for the places that the loop has done so far. And what it has not reached is still what it
    /// was: `forall i in k..a.len: r[i] == a[i]`.
    fn about_arrays(&self, tests: &[&Expr], steps: &Steps, mine: &[Var]) -> Vec<Expr> {
        let mut out = Vec::new();
        let one = |e: Expr| two(Op::Add, e, number(Int::ONE));
        // The names that count the passes, and where what is done ends: k when it goes up, k + 1 when it goes down.
        let mut ends = Vec::new();
        for t in tests {
            let ExprKind::Two(op, a, b) = &t.kind else { continue };
            for (e, up) in [(a, matches!(op, Op::Lt | Op::Le | Op::Ne)), (b, matches!(op, Op::Gt | Op::Ge))] {
                if let ExprKind::Name(k) = &e.kind {
                    if self.var(k).is_some_and(|k| steps.contains_key(&k)) {
                        ends.push(((**e).clone(), up));
                        ends.push((one((**e).clone()), !up));
                    }
                }
            }
        }
        let other = |n: &str| if self.names.iter().any(|m| m.0 == n) { format!("{n}_") } else { n.to_string() };
        let say = |lo: &Expr, hi: &Expr, n: &str, test: &Expr, out: &mut Vec<Expr>| {
            out.push(Expr { pos: Pos(0, 0), kind: ExprKind::Forall(vec![(n.into(), lo.clone(), hi.clone())], Box::new(test.clone())), ty: Ty::Bool });
        };
        let arrays: Vec<Var> = mine.iter().copied().filter(|v| matches!(self.names[*v].1, Ty::Array(..))).collect();
        // `r` in the contract is what is returned, and in a `requires` the array that the changed one was made from.
        let mut said: Vec<(&Expr, HashMap<&str, Expr>)> = Vec::new();
        for e in &self.f.ensures {
            let (mut all, r) = (Vec::new(), &self.f.result.as_ref().expect("it has an `ensures`").0);
            foralls(e, &mut all);
            for f in all {
                self.returned.iter().for_each(|back| said.push((f, HashMap::from([(r.as_str(), back.clone())]))));
            }
        }
        for e in &self.f.requires {
            let mut all = Vec::new();
            foralls(e, &mut all);
            for f in all {
                arrays.iter().filter_map(|a| self.copy.get(a).map(|from| (*from, named(self.names[*a].0)))).for_each(|w| said.push((f, HashMap::from([w]))));
            }
        }
        for (f, with) in &mut said {
            let ExprKind::Forall(names, test) = &f.kind else { unreachable!() };
            let (n, lo, hi) = &names[0];
            let new = other(n);
            with.insert(n, named(&new));
            let (lo, hi, test) = (put_in(lo, with), put_in(hi, with), put_in(test, with));
            say(&lo, &hi, &new, &test, &mut out);
            for (k, _) in &ends {
                say(&lo, k, &new, &test, &mut out);
                say(k, &hi, &new, &test, &mut out);
            }
        }
        for a in &arrays {
            let Some(from) = self.copy.get(a).filter(|f| self.var(f).is_none_or(|f| !steps.contains_key(&f))) else { continue };
            let i = other("i");
            let at = |a: &str| Expr { pos: Pos(0, 0), kind: ExprKind::At(Box::new(named(a)), Box::new(named(&i))), ty: Ty::Bool };
            let test = two(Op::Eq, at(self.names[*a].0), at(from));
            for (k, _) in &ends {
                say(k, &named(&format!("{from}.len")), &i, &test, &mut out);
                say(&number(Int::ZERO), k, &i, &test, &mut out);
            }
        }
        out
    }

    /// Goes through the body as vcgen.rs does, but only remembers what may help with a guess.
    fn walk(&mut self, block: &'a Block) {
        let outside = self.seen.len();
        for s in block {
            match &s.kind {
                StmtKind::Let { name, value, .. } => {
                    let v = self.var(name).expect("all names are listed");
                    if let (Ty::Array(..), ExprKind::Name(from)) = (value.ty, &value.kind) {
                        self.copy.insert(v, from);
                    }
                    self.seen.push(v);
                    self.set(v, value);
                }
                StmtKind::Set(name, value) => {
                    let v = self.var(name).expect("all names are listed");
                    self.set(v, value);
                }
                StmtKind::If(test, then, other) => {
                    let start = self.start.clone();
                    self.learn(test);
                    self.walk(then);
                    let one = std::mem::replace(&mut self.start, start);
                    self.walk(other);
                    self.start.retain(|v, s| one.get(v) == Some(s));
                }
                StmtKind::While { test, invariants, end, body, .. } => {
                    self.learn(test);
                    let guesses = self.guesses(test, body);
                    self.out.push((*end, guesses));
                    let steps = self.steps(body).unwrap_or_default();
                    // The usual end of `k < n` is `k == n`. What moves along with k is then known too.
                    let stops = self.stops(test, &steps);
                    let (mut during, mut after) = (Vec::new(), Vec::new());
                    for (k, end) in &stops {
                        during = self.moved(&steps, *k);
                        after.extend(during.iter().map(|(x, s)| (*x, s.plus(s.terms.get(k).unwrap_or(&Int::ZERO), &end.sub(&Lin::var(*k))))));
                    }
                    after.extend(stops);
                    self.start.retain(|v, _| !steps.contains_key(v));
                    self.start.extend(during);
                    invariants.iter().for_each(|e| self.learn(e));
                    self.walk(body);
                    self.start.retain(|v, _| !steps.contains_key(v));
                    self.start.extend(after);
                }
                StmtKind::Put(name, ..) => { let v = self.var(name).expect("all names are listed"); self.start.remove(&v); }
                StmtKind::Return(_) | StmtKind::Print(_) => {}
            }
        }
        self.seen.truncate(outside);
    }

    fn learn(&mut self, e: &Expr) {
        let mut all = Vec::new();
        atoms(e, &mut all);
        self.before.extend(all.into_iter().cloned());
    }

    fn set(&mut self, v: Var, value: &Expr) {
        let Some(sum) = self.sum(value) else { self.start.remove(&v); return };
        let mut fresh = Lin::num(sum.k.clone());
        for (w, c) in &sum.terms {
            fresh = fresh.plus(c, self.start.get(w).unwrap_or(&Lin::var(*w)));
        }
        self.start.insert(v, fresh);
    }
}

/// Every name and every returned value of a block.
fn listed<'a>(block: &'a Block, names: &mut Vec<(&'a str, Ty)>, returned: &mut Vec<Expr>) {
    for s in block {
        match &s.kind {
            StmtKind::Let { name, value, .. } => names.push((name, value.ty)),
            StmtKind::If(_, a, b) => { listed(a, names, returned); listed(b, names, returned) }
            StmtKind::While { body, .. } => listed(body, names, returned),
            StmtKind::Return(e) => returned.push(put_in(e, &HashMap::new())),
            StmtKind::Set(..) | StmtKind::Put(..) | StmtKind::Print(_) => {}
        }
    }
}

/// The function with more invariants in its loops, which are found by the place of their `decreases`.
fn with(f: &Function, add: &[(Pos, Vec<Expr>)]) -> Function {
    fn fill(block: &mut Block, add: &[(Pos, Vec<Expr>)]) {
        for s in block {
            match &mut s.kind {
                StmtKind::If(_, a, b) => { fill(a, add); fill(b, add) }
                StmtKind::While { invariants, end, body, .. } => {
                    add.iter().filter(|a| a.0 == *end).for_each(|a| invariants.extend(a.1.iter().cloned()));
                    fill(body, add);
                }
                _ => {}
            }
        }
    }
    let mut f = f.clone();
    fill(&mut f.body, add);
    f
}

/// Is all of it proven?
fn holds(f: &Function, functions: &Functions, left: &mut Effort) -> bool {
    let mut all = true;
    questions(f, functions, &mut |q| {
        all = q.possible || !left.over() && matches!(settle(&q, left).0, Settled::Proven);
        all
    });
    all
}

/// Invariants that are enough to prove the function, by the place where they go. None when there are none, or it takes too long.
pub fn invariants(f: &Function, functions: &Functions, left: &mut Effort) -> Option<Vec<(Pos, Vec<Expr>)>> {
    let f = &apart(f);
    let lengths: Vec<String> = f.params.iter().filter(|p| matches!(p.1, Ty::Array(_, Length::Of(_)))).map(|p| format!("{}.len", p.0)).collect();
    let names: Vec<(&str, Ty)> = f.params.iter().map(|p| (p.0.as_str(), p.1)).chain(lengths.iter().map(|l| (l.as_str(), Ty::Num(false, 64)))).collect();
    let mut finder = Finder {
        f, seen: (0..names.len()).collect(), names, copy: HashMap::new(), start: HashMap::new(), before: Vec::new(), returned: Vec::new(), out: Vec::new(),
    };
    listed(&f.body, &mut finder.names, &mut finder.returned);
    f.requires.iter().for_each(|e| finder.learn(e));
    finder.walk(&f.body);
    let mut add = finder.out;
    if add.is_empty() {
        return None;
    }
    let most = MOST.min(ALL / add.len());
    for (_, all) in &mut add {
        // Those about arrays come last, and are few.
        let arrays = all.iter().position(|e| matches!(e.kind, ExprKind::Forall(..))).unwrap_or(all.len());
        let last = all.split_off(arrays);
        all.truncate(most.saturating_sub(last.len()));
        all.extend(last);
        all.truncate(most);
    }
    // Each guess gets a place on line 0, where no program has anything: that tells which one a question is about.
    let mut n = 0;
    for e in add.iter_mut().flat_map(|a| &mut a.1) {
        n += 1;
        mark(e, Pos(0, n));
    }

    // Leave out what is wrong, until nothing is.
    loop {
        let mut wrong = BTreeSet::new();
        // The values that showed the last guess to be wrong are tried on the next ones: that is much faster than a proof.
        // It only says something when the facts are the same, with nothing but other guesses added.
        let mut last: Option<(Vec<Formula>, Vec<Int>)> = None;
        let mut late = false;
        questions(&with(f, &add), functions, &mut |q| {
            if q.problem.pos.0 != 0 {
                return true;
            }
            late = left.over();
            if late {
                return false;
            }
            if last.as_ref().is_some_and(|(facts, m)| m.len() == q.condition.vars.len() && q.condition.facts.starts_with(facts) && !q.condition.goal.eval(m)) {
                wrong.insert(q.problem.pos);
                return true;
            }
            let quick = Effort { work: QUICK, until: left.until };
            match left.part(quick, |e| settle(&q, e)).0 {
                Settled::Proven => {}
                Settled::Wrong(m) => {
                    wrong.insert(q.problem.pos);
                    // With arrays there can be more variables in it than the next question has.
                    if m.len() == q.condition.vars.len() { last = Some((q.condition.facts, m)) }
                }
                _ => { wrong.insert(q.problem.pos); }
            }
            true
        });
        if late {
            return None;
        }
        add.iter_mut().for_each(|a| a.1.retain(|e| !wrong.contains(&e.pos)));
        if wrong.is_empty() {
            break;
        }
    }
    if !holds(&with(f, &add), functions, left) {
        return None;
    }

    // Leave out what is not needed, the least likely first.
    for l in (0..add.len()).rev() {
        for i in (0..add[l].1.len()).rev() {
            let e = add[l].1.remove(i);
            if !holds(&with(f, &add), functions, left) {
                add[l].1.insert(i, e);
            }
        }
    }
    add.retain(|a| !a.1.is_empty());
    add.iter_mut().flat_map(|a| &mut a.1).for_each(|e| rename(e, &|n| n.split('#').next().unwrap_or(n).into()));
    Some(add)
}
