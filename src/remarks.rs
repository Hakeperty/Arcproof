//! Remarks on programs that are proven: what is allowed, but probably not meant. Not trusted: whether a program is accepted is
//! settled before this, and no remark changes it.
//!
//! Each remark is itself proven, by asking the same questions about a changed copy of the function. So a remark is true; when no
//! proof is found in a short time, nothing is said. Only the one about copies needs no proof: x86/arrays.rs says what it does.

use crate::ast::*;
use crate::bigint::Int;
use crate::forall::mentions;
use crate::help::parts;
use crate::logic::Formula;
use crate::instances::{settle, Picture};
use crate::products::Settled;
use crate::prove::Effort;
use crate::vcgen::{questions, Question};
use std::collections::HashMap;
use std::time::Duration;

type Functions<'a> = HashMap<&'a str, &'a Function>;

/// What all remarks may take, and one question for them. See prove::Effort.
const ALL: (u64, Duration) = (300_000_000, Duration::from_secs(30));
const QUICK: (u64, Duration) = (ALL.0 / 10, ALL.1);

fn expr(kind: ExprKind, ty: Ty) -> Expr {
    Expr { pos: Pos(0, 0), kind, ty }
}

fn name(n: &str, ty: Ty) -> Expr {
    expr(ExprKind::Name(n.into()), ty)
}

fn opposite(e: &Expr) -> Expr {
    expr(ExprKind::Not(Box::new(e.clone())), Ty::Bool)
}

fn quick(q: &Question, left: &mut Effort) -> (Settled, Option<Picture>) {
    left.part(Effort::new(QUICK.0, QUICK.1), |e| settle(q, e))
}

fn proven(q: &Question, left: &mut Effort) -> bool {
    matches!(quick(q, left).0, Settled::Proven)
}

/// Is the `ensures` of this function proven at each `return`?
fn keeps(f: &Function, functions: &Functions, left: &mut Effort) -> bool {
    keeps_with(f, functions, left, true)
}

/// `products`: may facts about products of variables be used for it?
fn keeps_with(f: &Function, functions: &Functions, left: &mut Effort, products: bool) -> bool {
    let (mut all, mut some) = (true, false);
    questions(f, functions, &mut |q| {
        if q.problem.code == "AP0303" {
            some = true;
            all = (products || q.products.is_empty()) && proven(&q, left);
        }
        all = all && !left.over();
        all
    });
    all && some
}

/// A function with the same inputs and `requires` that does nothing. With `result`, that is one more input, and can be anything.
fn nothing(f: &Function, result: bool, ensures: Vec<Expr>) -> Function {
    let mut params = f.params.clone();
    params.extend(f.result.clone().filter(|_| result));
    let back = Stmt { pos: f.pos, kind: StmtKind::Return(expr(ExprKind::Bool(false), Ty::Bool)) };
    // No program can have a name with a space in it.
    Function { params, ensures, result: Some(("the answer".into(), Ty::Bool, f.pos)), body: vec![back], short: false, ..f.clone() }
}

/// `f(on, value)` gives the value back and asks for `on`. When `on` is an input about which nothing is known, that can only be
/// proven at a place where nothing ever comes.
fn probe(ty: Ty) -> Function {
    let at = Pos(0, 0);
    let same = expr(ExprKind::Two(Op::Eq, Box::new(name("r", ty)), Box::new(name("value", ty))), Ty::Bool);
    Function {
        name: format!("probe {ty}"), pos: at, params: vec![("on".into(), Ty::Bool, at), ("value".into(), ty, at)], result: Some(("r".into(), ty, at)),
        requires: vec![name("on", Ty::Bool)], ensures: vec![same], body: Vec::new(), end: at, short: false,
    }
}

/// What a probe is about: both sides of something with a condition, or the place in front of a loop and its body.
struct Fork {
    pos: Pos,
    loops: bool,
    /// Whether there is an `else` in the program.
    other: bool,
    /// The fork and the side of it that this one is in.
    inside: Option<(usize, bool)>,
}

struct Probes {
    forks: Vec<Fork>,
    inside: Option<(usize, bool)>,
}

const ON: &str = "on ";

impl Probes {
    fn fork(&mut self, pos: Pos, loops: bool, other: bool) -> usize {
        self.forks.push(Fork { pos, loops, other, inside: self.inside });
        self.forks.len() - 1
    }

    /// Each side has a place of its own on line 0, where no program has anything.
    fn call(fork: usize, side: bool, value: Expr) -> Expr {
        let n = 2 * fork + side as usize;
        let ty = value.ty;
        let args = vec![name(&format!("{ON}{n}"), Ty::Bool), value];
        Expr { pos: Pos(0, n as u32), kind: ExprKind::Call(format!("probe {ty}"), args), ty }
    }

    fn statement(fork: usize, side: bool) -> Stmt {
        let value = Self::call(fork, side, expr(ExprKind::Bool(true), Ty::Bool));
        Stmt { pos: value.pos, kind: StmtKind::Let { name: format!("probe {}", value.pos.1), mutable: false, ty: None, value } }
    }

    fn within<T>(&mut self, fork: usize, side: bool, go: impl FnOnce(&mut Self) -> T) -> T {
        let before = self.inside.replace((fork, side));
        let r = go(self);
        self.inside = before;
        r
    }

    fn value(&mut self, e: &mut Expr) {
        match &mut e.kind {
            ExprKind::Num(_) | ExprKind::Bool(_) | ExprKind::Name(_) | ExprKind::Const(..) | ExprKind::Len(_) => {}
            // Only in contracts.
            ExprKind::Forall(..) => {}
            ExprKind::Neg(a) | ExprKind::Not(a) | ExprKind::As(a, _) | ExprKind::Fill(a, _) => self.value(a),
            ExprKind::Two(_, a, b) => { self.value(a); self.value(b) }
            ExprKind::At(_, i) => self.value(i),
            ExprKind::Call(_, args) | ExprKind::List(args) => args.iter_mut().for_each(|a| self.value(a)),
            // A probe cannot say that it gives back a whole array, so nothing is said about this choice itself.
            ExprKind::If(t, a, b) if matches!(e.ty, Ty::Array(..)) => [t, a, b].into_iter().for_each(|e| self.value(e)),
            ExprKind::If(t, a, b) => {
                self.value(t);
                let n = self.fork(e.pos, false, true);
                for (side, e) in [(true, a), (false, b)] {
                    self.within(n, side, |p| p.value(e));
                    **e = Self::call(n, side, (**e).clone());
                }
            }
        }
    }

    fn block(&mut self, b: &mut Block) {
        for mut s in std::mem::take(b) {
            match &mut s.kind {
                StmtKind::Let { value, .. } | StmtKind::Set(_, value) | StmtKind::Return(value) => self.value(value),
                StmtKind::Put(_, i, value) => { self.value(i); self.value(value) }
                StmtKind::Print(all) => all.iter_mut().for_each(|p| if let Piece::Value(e) = p { self.value(e) }),
                StmtKind::If(t, then, other) => {
                    self.value(t);
                    let n = self.fork(s.pos, false, !other.is_empty());
                    for (side, b) in [(true, then), (false, other)] {
                        self.within(n, side, |p| p.block(b));
                        b.insert(0, Self::statement(n, side));
                    }
                }
                StmtKind::While { test, body, .. } => {
                    let first = test.clone();
                    self.value(test);
                    let n = self.fork(s.pos, true, false);
                    // The loop runs when the condition is true for the first time. In front of the loop more is known than in it.
                    b.push(Self::statement(n, false));
                    b.push(Stmt { pos: s.pos, kind: StmtKind::If(first, vec![Self::statement(n, true)], Vec::new()) });
                    self.within(n, true, |p| p.block(body));
                }
            }
            b.push(s);
        }
    }
}

/// The conditions of a function that always come out the same.
fn branches(f: &Function, functions: &Functions, left: &mut Effort, out: &mut Vec<Problem>) {
    let mut g = f.clone();
    let mut p = Probes { forks: Vec::new(), inside: None };
    p.block(&mut g.body);
    if p.forks.is_empty() {
        return;
    }
    g.params.extend((0..2 * p.forks.len()).map(|n| (format!("{ON}{n}"), Ty::Bool, f.pos)));
    let probes: Vec<Function> = [Ty::Bool].into_iter().chain([8, 16, 32, 64].into_iter().flat_map(|b| [Ty::Num(true, b), Ty::Num(false, b)])).map(probe).collect();
    let mut all = functions.clone();
    all.extend(probes.iter().map(|p| (p.name.as_str(), p)));
    // Two probes for each fork: does nothing ever come there?
    let mut never = vec![false; 2 * p.forks.len()];
    questions(&g, &all, &mut |q| {
        if q.problem.pos.0 == 0 {
            never[q.problem.pos.1 as usize] = proven(&q, left);
        }
        !left.over()
    });
    for (n, fork) in p.forks.iter().enumerate() {
        // Inside something that never runs, or behind something that never ends, only the outermost is worth a remark.
        if fork.inside.is_some_and(|(m, side)| never[2 * m + side as usize]) || never[2 * n] && never[2 * n + 1] {
            continue;
        }
        let (text, hint) = match (never[2 * n + 1], never[2 * n]) {
            (true, _) if fork.loops => ("this loop never runs: its condition is always false here", "the condition may be the wrong way round, or something above already rules it out"),
            (true, _) => ("this branch never runs: its condition is always false here", "the condition may be wrong, or something above already rules it out"),
            (_, true) if fork.other && !fork.loops => ("this condition is always true here, so its `else` never runs", "the condition may be wrong, or the `else` is not needed"),
            _ => continue,
        };
        out.push(problem("AP0402", fork.pos, text, hint));
    }
}

/// A copy of fewer bytes than this is not worth a word.
const LITTLE: u64 = 256;

/// A function that could change an array in its place, but copies all of it in every call. That is right, but it can be very slow.
fn copies(f: &Function) -> Option<Problem> {
    let (i, at, used) = crate::x86::copied(f)?;
    let (a, Ty::Array(of, n)) = (&f.params[i].0, f.params[i].1) else { return None };
    let bytes = match of.ty() { Ty::Num(_, bits) => bits as u64 / 8, _ => 1 };
    let many = match n {
        Length::Fixed(n) if n * bytes < LITTLE => return None,
        Length::Fixed(n) => format!("all {n} elements of `{a}`, {} bytes", n * bytes),
        Length::Of(_) => format!("all elements of `{a}`, however many there are"),
    };
    let (text, hint) = if used {
        (format!("every call of `{}` copies {many}, because the old `{a}` is still needed here", f.name), format!("read what is needed of `{a}` before the `let mut` that copies it, or read it from the new array. Then `x = {}(x)` changes x in its place", f.name))
    } else {
        (format!("every call of `{}` copies {many}, because this array has the same name as the one that is returned", f.name), format!("give it another name. Then `x = {}(x)` changes x in its place", f.name))
    };
    Some(problem("AP0404", at, text, hint))
}

/// Everything worth a remark in the `wanted` functions of a proven program, in the order of the files.
pub fn remarks(program: &[Function], wanted: impl Fn(&Function) -> bool) -> Vec<Problem> {
    let functions: Functions = program.iter().map(|f| (f.name.as_str(), f)).collect();
    let mut left = Effort::new(ALL.0, ALL.1);
    let mut out = Vec::new();
    for f in program.iter().filter(|f| wanted(f)) {
        if let Some((r, ..)) = &f.result {
            let mut all = Vec::new();
            f.ensures.iter().for_each(|e| parts(e, &mut all));
            let before = out.len();
            for e in all {
                let ExprKind::Two(Op::Implies, when, _) = &e.kind else { continue };
                let g = if mentions(when, &[r]) { Function { ensures: vec![opposite(when)], short: false, ..f.clone() } } else { nothing(f, false, vec![opposite(when)]) };
                if keeps(&g, &functions, &mut left) {
                    out.push(problem("AP0401", e.pos, format!("this `ensures` says nothing, because `{when}` is never true"), "the condition may be wrong, or a `requires` already rules it out"));
                }
            }
            if f.ensures.is_empty() {
                out.push(problem("AP0403", f.pos, format!("`{}` promises nothing, so whoever calls it knows nothing about `{r}`", f.name), "say in an `ensures` what is true of the result"));
            // `ensures a * c <= b * c` is true whatever the result is, but a caller cannot always find that by itself.
            } else if out.len() == before && keeps_with(&nothing(f, true, f.ensures.clone()), &functions, &mut left, false) {
                out.push(problem("AP0403", f.pos, format!("the `ensures` of `{}` is true for every result, so it promises nothing", f.name), "say in it what is true of the right result only"));
            }
        }
        branches(f, &functions, &mut left, &mut out);
        out.extend(copies(f));
    }
    out.sort_by_key(|p| p.pos);
    out
}

/// For functions that can end without a `return`: inputs that get there. Only when nothing else is wrong, because then all types
/// are known.
pub fn who_gets_to_the_end(problems: &mut [Problem], program: &[Function]) {
    if problems.iter().any(|p| p.code != "AP0106") {
        return;
    }
    let functions: Functions = program.iter().map(|f| (f.name.as_str(), f)).collect();
    let mut left = Effort::new(ALL.0, ALL.1);
    for p in problems {
        let Some(f) = program.iter().find(|f| f.end == p.pos) else { continue };
        let Some((r, ty, _)) = &f.result else { continue };
        let mut g = Function { ensures: vec![expr(ExprKind::Bool(false), Ty::Bool)], short: false, ..f.clone() };
        let one = |ty| expr(if ty == Ty::Bool { ExprKind::Bool(false) } else { ExprKind::Num(Int::ZERO) }, ty);
        let value = if let Ty::Array(of, n) = *ty { expr(ExprKind::Fill(Box::new(one(of.ty())), n), *ty) } else { one(*ty) };
        g.body.push(Stmt { pos: Pos(0, 0), kind: StmtKind::Return(value) });
        questions(&g, &functions, &mut |q| {
            if q.problem.pos.0 == 0 && matches!(q.condition.goal, Formula::False) {
                if let (Settled::Wrong(_), Some(m)) = quick(&q, &mut left) {
                    p.values = crate::shown(&q.names, &m).into_iter().filter(|(n, _)| n != r).collect();
                    p.unsure = q.problem.unsure;
                }
            }
            !left.over()
        });
    }
}
