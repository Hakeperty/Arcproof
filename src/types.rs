//! Works out the type of every expression, and refuses what SPEC.md does not allow.

use crate::ast::*;
use crate::bigint::Int;
use crate::help;
use crate::parser::LOST;
use std::collections::{HashMap, HashSet};

type Checked<T> = Result<T, Problem>;

struct Shape {
    params: Vec<(String, Ty)>,
    result: Option<Ty>,
    short: bool,
}

struct Checker<'a> {
    shapes: &'a HashMap<String, Shape>,
    /// Names that can be seen here: type, and whether it can be changed.
    seen: Vec<(String, Ty, bool)>,
    /// Every name in this function so far, seen here or not. Only for messages.
    all: HashSet<String>,
    inputs: HashSet<String>,
    /// What each open number turned out to be.
    open: Vec<Option<Ty>>,
    /// The open numbers that became clear in the statement that is looked at.
    clear: Vec<usize>,
    /// Open numbers that are too large for an i64.
    large: Vec<usize>,
    problems: Vec<Problem>,
    /// Names about which an error was reported. What follows from that is not reported again.
    broken: HashSet<String>,
    /// Functions that are missing for a reason that is reported already.
    lost: &'a HashSet<String>,
    /// For calls of functions that are not there: what files.rs knows about them.
    hints: &'a HashMap<Pos, String>,
    in_main: bool,
    contract: bool,
    result: Option<Ty>,
    /// The name of the result.
    answer: Option<String>,
}

/// Something is wrong here, but it has been reported already.
fn known_problem() -> Problem {
    problem("", Pos(0, 0), "", "")
}

/// Is this a fixed number: written in the program, or a calculation with only such numbers?
pub fn fixed(e: &Expr) -> Option<Int> {
    match &e.kind {
        ExprKind::Num(n) => Some(n.clone()),
        ExprKind::Neg(a) => fixed(a).map(|n| -&n),
        ExprKind::As(a, _) => fixed(a),
        ExprKind::Const(_, v) => fixed(v),
        ExprKind::Len(a) => match (&a.kind, a.ty) {
            (ExprKind::Const(_, v), _) => match v.ty { Ty::Array(_, Length::Fixed(n)) => Some(Int::from(n as i128)), _ => None },
            (_, Ty::Array(_, Length::Fixed(n))) => Some(Int::from(n as i128)),
            _ => None,
        },
        ExprKind::Two(op, a, b) => {
            let (a, b) = (fixed(a)?, fixed(b)?);
            match op {
                Op::Add => Some(&a + &b),
                Op::Sub => Some(&a - &b),
                Op::Mul => Some(&a * &b),
                Op::Div if !b.is_zero() => Some(a.div_rem(&b).0),
                Op::Rem if !b.is_zero() => Some(a.div_rem(&b).1),
                _ => None,
            }
        }
        _ => None,
    }
}

impl Checker<'_> {
    fn known(&self, ty: Ty) -> Ty {
        match ty {
            Ty::Open(i) => self.open[i].map_or(ty, |t| self.known(t)),
            Ty::Array(of, n) => Ty::Array(self.known(of.ty()).flat().expect("an array holds no arrays"), n),
            _ => ty,
        }
    }

    /// Are these the same type? An open number becomes the other one.
    fn unite(&mut self, wanted: Ty, found: Ty) -> bool {
        let (w, f) = (self.known(wanted), self.known(found));
        let (i, ty) = match (w, f) {
            _ if w == f => return true,
            (Ty::Array(a, n), Ty::Array(b, m)) if n == m => return self.unite(a.ty(), b.ty()),
            (Ty::Open(i), Ty::Num(..) | Ty::Open(_)) => (i, f),
            (Ty::Num(..), Ty::Open(i)) => (i, w),
            _ => return false,
        };
        self.open[i] = Some(ty);
        self.clear.push(i);
        true
    }

    fn same(&mut self, e: &Expr, wanted: Ty, found: Ty) -> Checked<()> {
        if self.unite(wanted, found) {
            return Ok(());
        }
        let (w, f) = (self.known(wanted), self.known(found));
        let inner = match &e.kind { ExprKind::As(a, _) => Some(self.known(a.ty)), _ => None };
        Err(problem("AP0103", e.pos, format!("expected {w}, found {f}"), help::into(e, f, w, inner)))
    }

    /// Look at one statement or one part of a contract. When something is wrong with it, the rest is still looked at.
    fn part<T>(&mut self, look: impl FnOnce(&mut Self) -> Checked<T>) -> Option<T> {
        self.clear.clear();
        look(self).map_err(|p| {
            // Nothing is learned from a mistake.
            for i in std::mem::take(&mut self.clear) {
                self.open[i] = None;
            }
            self.problems.push(p);
        }).ok()
    }

    /// Nothing that can be seen here has this name.
    fn unknown(&mut self, name: &str, pos: Pos, call: bool) -> Problem {
        if !call && !self.broken.insert(name.into()) || name == LOST || !call && self.lost.contains(name) {
            return known_problem();
        }
        let seen = self.seen.iter().any(|s| s.0 == name);
        let near = |all: &mut dyn Iterator<Item = &str>| help::nearest(name, all).map(String::from);
        let names = || self.seen.iter().map(|s| s.0.as_str());
        let result = self.answer.as_deref();
        let hint = match help::small_word(name) {
            Some(small) => format!("write `{small}`"),
            None if call && seen => format!("`{name}` is a value and not a function. To multiply, write `*`"),
            None if call => match help::no_function(name) {
                "" => self.hints.get(&pos).cloned().unwrap_or_default(),
                h => h.into(),
            },
            None if self.hints.contains_key(&pos) => self.hints[&pos].clone(),
            None if self.shapes.contains_key(name) => format!("`{name}` is a function: `{}`", help::head(name, &self.shapes[name].params)),
            None if result == Some(name) && self.contract => "the result has no value yet here. Only `ensures` can talk about it".into(),
            None if result == Some(name) => format!("this is the name of the result, and it has no value in the body. Write `return ...;`, or make it first with `let mut {name} = ...;`"),
            None if self.contract && result.is_some_and(|r| self.seen.iter().any(|s| s.0 == r)) && ["result", "ret", "res", "return", "output", "answer"].contains(&name) => format!("the result is called `{}` here", result.unwrap_or("")),
            None if self.all.contains(name) => "it was made inside `{ }` that has ended. Make it in front of that".into(),
            None => match near(&mut names()) {
                Some(n) => format!("did you mean `{n}`?"),
                None => String::new(),
            },
        };
        problem("AP0101", pos, if call { format!("there is no function called `{name}`") } else { format!("nothing here is called `{name}`") }, hint)
    }

    fn number(&mut self, e: &mut Expr) -> Checked<Ty> {
        let ty = self.expr(e)?;
        if !self.known(ty).is_number() {
            return Err(problem("AP0103", e.pos, format!("expected a number, found {}", self.known(ty)), self.whole_array(e, ty)));
        }
        Ok(ty)
    }

    /// What to say when an array stands where one of its elements was probably meant.
    fn whole_array(&self, e: &Expr, ty: Ty) -> String {
        if matches!(self.known(ty), Ty::Array(..)) { format!("one element of it is `{e}[0]`, and the number of its elements is `{e}.len`") } else { String::new() }
    }

    fn any_number(&mut self) -> Ty {
        self.open.push(None);
        Ty::Open(self.open.len() - 1)
    }

    fn array(&mut self, e: &mut Expr) -> Checked<(Flat, Length)> {
        let ty = self.expr(e)?;
        match self.known(ty) {
            Ty::Array(of, n) => Ok((of, n)),
            ty => Err(problem("AP0103", e.pos, format!("`{e}` is no array, but {ty}"), "")),
        }
    }

    fn element(&mut self, e: &mut Expr) -> Checked<Ty> {
        let ty = self.expr(e)?;
        match self.known(ty) {
            Ty::Array(..) => Err(problem("AP0112", e.pos, "an array cannot hold arrays", "use one array, and find a place in it with `row * WIDTH + column`")),
            ty => Ok(ty),
        }
    }

    /// Inputs and result of a call. Where the function says "as long as this input", it is as long as what is given.
    fn given(&mut self, shape: &Shape, args: &mut [Expr], result: Ty, head: &str) -> Checked<Ty> {
        let mut lengths = Vec::new();
        let real = |ty: Ty, lengths: &[Option<Length>]| match ty {
            Ty::Array(of, Length::Of(i)) => Ty::Array(of, lengths[i].expect("a length is only that of an input before it")),
            ty => ty,
        };
        for (i, (a, (_, want))) in args.iter_mut().zip(&shape.params).enumerate() {
            let ty = self.expr(a)?;
            lengths.push(match self.known(ty) { Ty::Array(_, n) => Some(n), _ => None });
            // In a contract numbers have no size, also as inputs.
            if self.contract && want.is_number() && self.known(ty).is_number() {
                continue;
            }
            if let (Ty::Array(of, Length::Of(k)), None) = (want, lengths[i]) {
                if *k == i {
                    return Err(problem("AP0103", a.pos, format!("expected [{}], found {}", of.ty(), self.known(ty)), format!("The inputs are `{head}`")));
                }
            }
            self.same(a, real(*want, &lengths), ty).map_err(|p| Problem { hint: format!("{}{}The inputs are `{head}`", p.hint, if p.hint.is_empty() { "" } else { ". " }), ..p })?;
        }
        Ok(real(result, &lengths))
    }

    fn yes_no(&mut self, e: &mut Expr) -> Checked<()> {
        let ty = self.expr(e)?;
        self.same(e, Ty::Bool, ty)
    }

    /// In a contract numbers have no size, so any two numbers go together.
    fn pair(&mut self, op: Option<Op>, a: &Expr, x: Ty, b: &Expr, y: Ty) -> Checked<()> {
        let (x, y) = (self.known(x), self.known(y));
        if self.contract && x.is_number() && y.is_number() || self.unite(x, y) {
            return Ok(());
        }
        // An `as` that gives away the type of the other side.
        let inner = match &b.kind { ExprKind::As(n, _) if !matches!(n.kind, ExprKind::Num(_)) => Some(self.known(n.ty)), _ => None };
        let hint = if inner == Some(x) { help::into(b, y, x, inner) } else { help::together(op, a, x, b, y) };
        Err(problem("AP0103", b.pos, format!("expected {x}, found {y}"), hint))
    }

    fn expr(&mut self, e: &mut Expr) -> Checked<Ty> {
        let pos = e.pos;
        e.ty = match &mut e.kind {
            // Written with its type, as in `5u8`.
            ExprKind::Num(n) if matches!(e.ty, Ty::Num(..)) => {
                in_range(n, e.ty, pos)?;
                e.ty
            }
            ExprKind::Num(n) => {
                self.open.push(None);
                let i = self.open.len() - 1;
                if *n > Ty::Num(true, 64).range().1 {
                    self.large.push(i);
                }
                Ty::Open(i)
            }
            ExprKind::Bool(_) => Ty::Bool,
            ExprKind::Name(n) => match self.seen.iter().find(|s| s.0 == *n) {
                Some(s) => s.1,
                None => return Err(self.unknown(n, pos, false)),
            },
            ExprKind::Const(_, v) => match v.ty {
                Ty::Open(_) => {
                    let ty = self.any_number();
                    if let (Some(n), Ty::Open(i)) = (fixed(v), ty) {
                        if n > Ty::Num(true, 64).range().1 {
                            self.large.push(i);
                        }
                    }
                    ty
                }
                ty => ty,
            },
            ExprKind::At(a, i) => {
                let of = self.array(a)?.0;
                self.number(i)?;
                of.ty()
            }
            ExprKind::Len(a) => match self.array(a)?.1 {
                Length::Fixed(_) => self.any_number(),
                Length::Of(_) => Ty::Num(false, 64),
            },
            ExprKind::List(all) => {
                let first = self.element(&mut all[0])?;
                for e in &mut all[1..] {
                    let ty = self.element(e)?;
                    self.same(e, first, ty)?;
                }
                Ty::Array(self.known(first).flat().unwrap(), Length::Fixed(all.len() as u64))
            }
            ExprKind::Fill(v, n) => Ty::Array(self.element(v)?.flat().unwrap(), *n),
            ExprKind::Forall(names, test) => {
                if !self.contract {
                    return Err(problem("AP0205", pos, "`forall` is only for contracts", "write a loop"));
                }
                let outside = self.seen.len();
                let looked = (|| {
                    for (n, lo, hi) in &mut *names {
                        self.number(lo)?;
                        self.number(hi)?;
                        if self.seen.iter().any(|s| s.0 == *n) {
                            return Err(problem("AP0102", pos, format!("`{n}` is already used here"), "choose another name for the `forall`"));
                        }
                        let ty = self.any_number();
                        self.seen.push((n.clone(), ty, false));
                    }
                    self.yes_no(test)?;
                    crate::forall::check(names, test)
                })();
                // The rest of the function is still looked at when something is wrong here.
                self.seen.truncate(outside);
                looked?;
                Ty::Bool
            }
            ExprKind::Neg(a) => self.number(a)?,
            ExprKind::Not(a) => {
                self.yes_no(a)?;
                Ty::Bool
            }
            ExprKind::Two(op, a, b) => match op {
                Op::And | Op::Or | Op::Implies => {
                    if *op == Op::Implies && !self.contract {
                        return Err(problem("AP0205", pos, "`implies` is only for contracts, not for what a program works out", format!("write `{}`", Expr { kind: ExprKind::Two(Op::Or, Box::new(Expr { pos, kind: ExprKind::Not(a.clone()), ty: Ty::Bool }), b.clone()), pos, ty: Ty::Bool })));
                    }
                    self.yes_no(a)?;
                    self.yes_no(b)?;
                    Ty::Bool
                }
                Op::Eq | Op::Ne => {
                    let (x, y) = (self.expr(a)?, self.expr(b)?);
                    if [x, y].iter().any(|t| matches!(t, Ty::Array(..))) {
                        return Err(problem("AP0103", pos, "arrays cannot be compared as a whole", "in a contract, say it for each element: `forall i in 0..a.len: a[i] == b[i]`"));
                    }
                    self.pair(None, a, x, b, y)?;
                    Ty::Bool
                }
                Op::Lt | Op::Le | Op::Gt | Op::Ge => {
                    let (x, y) = (self.number(a)?, self.number(b)?);
                    self.pair(None, a, x, b, y)?;
                    Ty::Bool
                }
                Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Rem => {
                    let (x, y) = (self.number(a)?, self.number(b)?);
                    self.pair(Some(*op), a, x, b, y)?;
                    match (op, fixed(b)) {
                        // There is no place in a contract to prove that it is not zero.
                        (Op::Div | Op::Rem, None) if self.contract => {
                            return Err(problem("AP0202", pos, format!("`{b}` is not a fixed number, so a contract cannot divide by it"),
                                "say it with a multiplication, as in `r * b <= a`, and calculate it in a body between `{` and `}`"));
                        }
                        (Op::Div | Op::Rem, Some(n)) if n.is_zero() => return Err(problem("AP0203", pos, "this divides by zero", "")),
                        _ => {}
                    }
                    x
                }
            },
            ExprKind::Call(n, args) => {
                let shapes = self.shapes;
                let Some(shape) = shapes.get(n.as_str()) else {
                    if self.lost.contains(n) {
                        return Err(known_problem());
                    }
                    return Err(self.unknown(n, pos, true));
                };
                let Some(result) = shape.result else {
                    return Err(if n == "main" { problem("AP0109", pos, "`main` cannot be called", "") } else { known_problem() });
                };
                if self.contract && !shape.short {
                    return Err(problem("AP0205", pos, format!("a contract can only call one-line functions, and `{n}` is not one"),
                        format!("write out what you want to say, or write `{n}` as one line: `fn {n}(...) -> (...) = ...;`")));
                }
                let head = help::head(n, &shape.params);
                if args.len() != shape.params.len() {
                    let many = shape.params.len();
                    return Err(problem("AP0108", pos, format!("`{n}` takes {many} input{}, not {}", if many == 1 { "" } else { "s" }, args.len()), format!("its inputs are `{head}`")));
                }
                self.given(shape, args, result, &head)?
            }
            ExprKind::If(test, a, b) => {
                self.yes_no(test)?;
                let (x, y) = (self.expr(a)?, self.expr(b)?);
                self.pair(None, a, x, b, y)?;
                x
            }
            ExprKind::As(a, ty) => {
                if self.contract {
                    return Err(problem("AP0205", pos, "contracts do not need `as`", "numbers of different types can be compared and added directly in a contract"));
                }
                if !ty.is_number() {
                    return Err(problem("AP0103", pos, format!("a number cannot become a {ty}"), "compare it, as in `x != 0`"));
                }
                self.number(a)?;
                *ty
            }
        };
        Ok(e.ty)
    }

    /// A name can be used again once the block that it was made in has ended. So no two names that can be seen are the same,
    /// and everything after this can find a name by its text.
    fn declare(&mut self, name: &str, ty: Ty, mutable: bool, pos: Pos, value: Option<&Expr>) -> Checked<()> {
        if let Some((_, old, can)) = self.seen.iter().find(|s| s.0 == name) {
            let hint = match value {
                Some(v) if old.is_number() == ty.is_number() && matches!(*old, Ty::Array(..)) == matches!(ty, Ty::Array(..)) => {
                    let input = !can && self.inputs.contains(name);
                    let near = if self.all.contains(&format!("{name}2")) { "another name" } else { &format!("`let {name}2 = ...;`") };
                    match (input, can) {
                        (true, _) => format!("it is an input, and inputs cannot be changed. Write {near} here, and use that name below"),
                        (_, true) => format!("to change it, leave out the `let`: `{name} = {v};`"),
                        _ => format!("to change it, write `let mut {name}` the first time and `{name} = {v};` here"),
                    }
                }
                _ => "choose another name".into(),
            };
            return Err(problem("AP0102", pos, format!("`{name}` already exists"), hint));
        }
        self.all.insert(name.into());
        self.seen.push((name.into(), ty, mutable));
        Ok(())
    }

    /// Returns whether every path through the block ends in `return`.
    fn block(&mut self, block: &mut Block) -> bool {
        let outside = self.seen.len();
        let mut ended = false;
        for s in block {
            if ended {
                self.problems.push(problem("AP0107", s.pos, "this never runs: every path before it returns", "remove it"));
                break;
            }
            match &mut s.kind {
                StmtKind::Let { name, mutable, ty, value } => {
                    let found = self.part(|c| {
                        let found = c.expr(value)?;
                        if let Some(want) = ty {
                            c.same(value, *want, found)?;
                        }
                        Ok(found)
                    });
                    // Too large for an i64, so it is a u64, whatever is done with it later.
                    if let (None, Some(Ty::Open(i))) = (&ty, found.map(|t| self.known(t))) {
                        if self.large.iter().any(|l| self.root(*l) == Some(i)) {
                            self.open[i] = Some(Ty::Num(false, 64));
                        }
                    }
                    if name == LOST {
                        continue;
                    }
                    let made = self.part(|c| c.declare(name, found.or(*ty).unwrap_or(Ty::Bool), *mutable, s.pos, Some(value)));
                    if found.or(*ty).is_none() || made.is_none() {
                        self.broken.insert(name.clone());
                        self.seen.retain(|s| s.0 != *name);
                    }
                }
                StmtKind::Set(name, value) => {
                    self.part(|c| {
                        let Some((_, ty, mutable)) = c.seen.iter().find(|x| x.0 == *name).cloned() else {
                            let p = c.unknown(name, s.pos, false);
                            let hint = if p.hint.is_empty() { format!("make it with `let mut {name} = {value};`") } else { p.hint };
                            return Err(Problem { hint, ..p });
                        };
                        if !mutable {
                            let hint = if c.inputs.contains(name) { format!("inputs keep their value. Copy it to a new name first, with `let mut`") } else { format!("write `let mut {name}` where it is made") };
                            return Err(problem("AP0104", s.pos, format!("`{name}` cannot be changed"), hint));
                        }
                        let found = c.expr(value)?;
                        c.same(value, ty, found)
                    });
                }
                StmtKind::Put(name, at, value) => {
                    self.part(|c| {
                        let Some((_, ty, mutable)) = c.seen.iter().find(|x| x.0 == *name).cloned() else {
                            return Err(c.unknown(name, s.pos, false));
                        };
                        let Ty::Array(of, _) = c.known(ty) else {
                            return Err(problem("AP0103", s.pos, format!("`{name}` is no array, but {}", c.known(ty)), ""));
                        };
                        if !mutable {
                            let hint = if c.inputs.contains(name) { format!("an input keeps its value. Start with `let mut r = {name};`, change `r` and return it") } else { format!("write `let mut {name}` where it is made") };
                            return Err(problem("AP0104", s.pos, format!("`{name}` cannot be changed"), hint));
                        }
                        c.number(at)?;
                        let found = c.expr(value)?;
                        c.same(value, of.ty(), found)
                    });
                }
                StmtKind::If(test, then, other) => {
                    self.part(|c| c.yes_no(test));
                    ended = self.block(then) & self.block(other);
                }
                StmtKind::While { test, invariants, decreases, body, .. } => {
                    self.part(|c| c.yes_no(test));
                    self.contract = true;
                    for e in invariants {
                        self.part(|c| c.yes_no(e));
                    }
                    self.part(|c| c.number(decreases));
                    self.contract = false;
                    // The condition can be false at once, so a `return` in the loop does not end every path.
                    self.block(body);
                }
                StmtKind::Return(value) => {
                    self.part(|c| {
                        let Some(want) = c.result else { return Err(problem("AP0109", s.pos, "`main` returns nothing", "leave the `return` out")) };
                        let found = c.expr(value)?;
                        c.same(value, want, found)
                    });
                    ended = true;
                }
                StmtKind::Print(pieces) => {
                    if !self.in_main {
                        self.problems.push(problem("AP0110", s.pos, "only `main` can print", "return the value and print it in `main`"));
                        continue;
                    }
                    for p in pieces {
                        if let Piece::Value(e) = p {
                            self.part(|c| match c.expr(e)? {
                                Ty::Array(..) => Err(problem("AP0103", e.pos, "an array cannot be printed as a whole", "print its elements in a loop")),
                                _ => Ok(()),
                            });
                        }
                    }
                }
            }
        }
        self.seen.truncate(outside);
        ended
    }

    /// Fill in the types that were still open, and check that the numbers fit.
    fn close(&mut self, e: &mut Expr) {
        e.ty = match self.known(e.ty) {
            Ty::Open(_) => Ty::Num(true, 64),
            Ty::Array(Flat::Open(_), n) => Ty::Array(Flat::Num(true, 64), n),
            ty => ty,
        };
        match &mut e.kind {
            ExprKind::Num(_) | ExprKind::Const(..) | ExprKind::Len(_) => {
                if let (Some(n), Ty::Num(..)) = (fixed(e), e.ty) {
                    self.problems.extend(in_range(&n, e.ty, e.pos).err());
                }
            }
            ExprKind::Neg(a) | ExprKind::Not(a) | ExprKind::As(a, _) | ExprKind::Fill(a, _) => self.close(a),
            ExprKind::Two(_, a, b) | ExprKind::At(a, b) => {
                self.close(a);
                self.close(b);
            }
            ExprKind::If(t, a, b) => [t, a, b].into_iter().for_each(|e| self.close(e)),
            ExprKind::Call(_, args) | ExprKind::List(args) => args.iter_mut().for_each(|a| self.close(a)),
            // A `forall` is only in contracts, where numbers have no size.
            ExprKind::Bool(_) | ExprKind::Name(_) | ExprKind::Forall(..) => {}
        }
    }

    /// The first number of the open ones that this one stands for.
    fn root(&self, i: usize) -> Option<usize> {
        match self.known(Ty::Open(i)) { Ty::Open(i) => Some(i), _ => None }
    }

    fn close_block(&mut self, block: &mut Block) {
        for s in block {
            match &mut s.kind {
                StmtKind::Let { value, .. } | StmtKind::Set(_, value) | StmtKind::Return(value) => self.close(value),
                StmtKind::Put(_, at, value) => { self.close(at); self.close(value) }
                StmtKind::If(test, then, other) => {
                    self.close(test);
                    self.close_block(then);
                    self.close_block(other);
                }
                // Numbers in `invariant` and `decreases` have no size, as in every contract.
                StmtKind::While { test, body, .. } => {
                    self.close(test);
                    self.close_block(body);
                }
                StmtKind::Print(pieces) => {
                    for p in pieces {
                        if let Piece::Value(e) = p {
                            self.close(e);
                        }
                    }
                }
            }
        }
    }
}

fn in_range(n: &Int, ty: Ty, pos: Pos) -> Checked<()> {
    let (lo, hi) = ty.range();
    if lo <= *n && *n <= hi {
        return Ok(());
    }
    Err(problem("AP0105", pos, format!("{n} does not fit {ty}, which goes from {lo} to {hi}"), help::other_type(n, ty)))
}

fn function(f: &mut Function, shapes: &HashMap<String, Shape>, lost: &HashSet<String>, hints: &HashMap<Pos, String>) -> Vec<Problem> {
    let main = f.name == "main";
    if main && (f.result.is_some() || !f.ensures.is_empty()) {
        return vec![problem("AP0109", f.pos, "`main` returns nothing, so it has no `->` and no `ensures`", "write `fn main() { ... }`, and print the result")];
    }
    if main && f.params.is_empty() && !f.requires.is_empty() {
        return vec![problem("AP0109", f.pos, "this `main` takes nothing, so there is nothing to require", "remove the `requires`")];
    }
    if !main && f.result.is_none() {
        return vec![problem("AP0109", f.pos, format!("`{}` returns nothing, and only `main` can do that", f.name), "add a result, as in `-> (r: i32)`")];
    }
    if let Some(p) = f.params.iter().find(|p| main && matches!(p.1, Ty::Array(..))) {
        return vec![problem("AP0109", p.2, format!("`main` cannot take an array yet, as `{}` is", p.0), "its inputs are numbers and `bool`; make the array in the program")];
    }
    let mut c = Checker {
        shapes, seen: Vec::new(), all: HashSet::new(), inputs: f.params.iter().map(|p| p.0.clone()).collect(), open: Vec::new(), clear: Vec::new(), large: Vec::new(),
        problems: Vec::new(), broken: HashSet::new(), lost, hints, in_main: main, contract: !main, result: f.result.as_ref().map(|r| r.1), answer: f.result.as_ref().map(|r| r.0.clone()),
    };
    for (n, ty, pos) in &f.params {
        c.part(|c| c.declare(n, *ty, false, *pos, None));
    }
    // The program itself looks at what `main` requires, when it starts. So that is code, with numbers that have a size.
    for e in &mut f.requires {
        c.part(|c| c.yes_no(e));
    }
    if let Some((n, ty, pos)) = &f.result {
        c.part(|c| c.declare(n, *ty, false, *pos, None));
    }
    for (i, e) in f.ensures.iter_mut().enumerate() {
        // The value of a one-line function is its contract, and it is looked at again as its body.
        let own = f.short && i == 0;
        c.part(|c| c.yes_no(e).map_err(|p| match p.code {
            "AP0202" if own => Problem { hint: "a one-line function is its own contract. Write a body between `{` and `}`, and an `ensures` such as `r * b <= a`".into(), ..p },
            "AP0205" if own => Problem { text: "a one-line function is its own contract, so it can only call other one-line functions".into(), ..p },
            _ => p,
        }));
    }
    // The result has no value inside the body, so its name is free there: `let r = ...; return r;` is what people write.
    if let Some((n, ..)) = &f.result {
        c.seen.retain(|s| s.0 != *n || f.params.iter().any(|p| p.0 == *n));
        c.all.remove(n);
    }
    if f.short && !c.problems.is_empty() {
        return c.problems;
    }
    c.broken.clear();
    c.broken.insert(LOST.into());
    c.contract = false;
    let ended = c.block(&mut f.body);
    if c.problems.is_empty() {
        // A number without a type is an i64. When it is too large for that, it is a u64.
        for i in std::mem::take(&mut c.large) {
            if let Some(i) = c.root(i) {
                c.open[i] = Some(Ty::Num(false, 64));
            }
        }
        if main {
            f.requires.iter_mut().for_each(|e| c.close(e));
        }
        c.close_block(&mut f.body);
    }
    if !ended && !main {
        c.problems.push(problem("AP0106", f.end, format!("`{}` can reach its end without a `return`", f.name), "write a `return` in front of this `}`, for when no other one was reached"));
    }
    c.problems
}

fn calls_in(e: &Expr, out: &mut Vec<(String, Pos)>) {
    match &e.kind {
        ExprKind::Neg(a) | ExprKind::Not(a) | ExprKind::As(a, _) | ExprKind::Fill(a, _) => calls_in(a, out),
        ExprKind::Two(_, a, b) | ExprKind::At(a, b) => { calls_in(a, out); calls_in(b, out) }
        ExprKind::List(all) => all.iter().for_each(|e| calls_in(e, out)),
        ExprKind::Forall(names, e) => {
            names.iter().flat_map(|(_, lo, hi)| [lo, hi]).for_each(|e| calls_in(e, out));
            calls_in(e, out);
        }
        ExprKind::If(t, a, b) => [t, a, b].into_iter().for_each(|e| calls_in(e, out)),
        ExprKind::Call(n, args) => {
            out.push((n.clone(), e.pos));
            args.iter().for_each(|a| calls_in(a, out));
        }
        ExprKind::Num(_) | ExprKind::Bool(_) | ExprKind::Name(_) | ExprKind::Const(..) | ExprKind::Len(_) => {}
    }
}

fn calls(block: &Block, out: &mut Vec<(String, Pos)>) {
    for s in block {
        match &s.kind {
            StmtKind::Let { value, .. } | StmtKind::Set(_, value) | StmtKind::Return(value) => calls_in(value, out),
            StmtKind::Put(_, at, value) => { calls_in(at, out); calls_in(value, out) }
            StmtKind::If(test, then, other) => { calls_in(test, out); calls(then, out); calls(other, out) }
            StmtKind::While { test, body, .. } => { calls_in(test, out); calls(body, out) }
            StmtKind::Print(ps) => ps.iter().for_each(|p| if let Piece::Value(e) = p { calls_in(e, out) }),
        }
    }
}

/// Every contract in a function, also in its loops.
fn contracts(f: &Function) -> Vec<&Expr> {
    fn in_loops<'a>(b: &'a Block, out: &mut Vec<&'a Expr>) {
        for s in b {
            match &s.kind {
                StmtKind::If(_, a, b) => { in_loops(a, out); in_loops(b, out) }
                StmtKind::While { invariants, decreases, body, .. } => { out.extend(invariants); out.push(decreases); in_loops(body, out) }
                _ => {}
            }
        }
    }
    let mut out: Vec<&Expr> = f.requires.iter().chain(&f.ensures).collect();
    in_loops(&f.body, &mut out);
    out
}

/// Every call in a function, in its code and its contracts. A place comes once, also when it is in the tree twice, as the value
/// of a one-line function is.
pub fn mentioned(f: &Function) -> Vec<(String, Pos)> {
    let (mut out, mut been) = (Vec::new(), HashSet::new());
    contracts(f).into_iter().for_each(|e| calls_in(e, &mut out));
    calls(&f.body, &mut out);
    out.retain(|c| been.insert(c.1));
    out
}

/// Every name in a function that is no call, wherever it stands. Only for messages.
pub fn names(f: &Function) -> Vec<(String, Pos)> {
    fn of(e: &Expr, out: &mut Vec<(String, Pos)>) {
        match &e.kind {
            ExprKind::Name(n) => out.push((n.clone(), e.pos)),
            ExprKind::Neg(a) | ExprKind::Not(a) | ExprKind::As(a, _) | ExprKind::Fill(a, _) | ExprKind::Len(a) => of(a, out),
            ExprKind::Two(_, a, b) | ExprKind::At(a, b) => { of(a, out); of(b, out) }
            ExprKind::If(t, a, b) => [t, a, b].into_iter().for_each(|e| of(e, out)),
            ExprKind::Call(_, all) | ExprKind::List(all) => all.iter().for_each(|e| of(e, out)),
            ExprKind::Forall(names, e) => { names.iter().for_each(|(_, lo, hi)| { of(lo, out); of(hi, out) }); of(e, out) }
            ExprKind::Num(_) | ExprKind::Bool(_) | ExprKind::Const(..) => {}
        }
    }
    fn block(b: &Block, out: &mut Vec<(String, Pos)>) {
        for s in b {
            match &s.kind {
                StmtKind::Let { value, .. } | StmtKind::Set(_, value) | StmtKind::Return(value) => of(value, out),
                StmtKind::Put(_, at, value) => { of(at, out); of(value, out) }
                StmtKind::If(t, a, b) => { of(t, out); block(a, out); block(b, out) }
                StmtKind::While { test, body, .. } => { of(test, out); block(body, out) }
                StmtKind::Print(ps) => ps.iter().for_each(|p| if let Piece::Value(e) = p { of(e, out) }),
            }
        }
    }
    let mut out = Vec::new();
    contracts(f).into_iter().for_each(|e| of(e, &mut out));
    block(&f.body, &mut out);
    out
}

/// Every loop is proven to end, so a program that never calls itself always ends.
fn no_recursion(program: &[Function]) -> Checked<()> {
    let mut left: Vec<(&str, Vec<(String, Pos)>)> = program.iter().map(|f| {
        let mut c = Vec::new();
        calls(&f.body, &mut c);
        (f.name.as_str(), c)
    }).collect();
    // Take away functions that call nothing that is left, until none can go.
    while !left.is_empty() {
        let names: HashSet<String> = left.iter().map(|f| f.0.to_string()).collect();
        let before = left.len();
        left.retain(|f| f.1.iter().any(|c| names.contains(&c.0)));
        if left.len() == before {
            // Follow the calls until one leads back: that one is in the circle, and not only on the way to it.
            let (mut at, mut been) = (left[0].0.to_string(), Vec::new());
            loop {
                been.push(at.clone());
                let (name, pos) = left.iter().find(|f| f.0 == at).unwrap().1.iter().find(|c| names.contains(&c.0)).unwrap();
                if been.contains(name) {
                    return Err(problem("AP0204", *pos, format!("this call of `{name}` can come back to a function that is still running"), "this version has no recursion yet: use a `while` loop"));
                }
                at = name.clone();
            }
        }
    }
    Ok(())
}

/// How often one-line functions are looked up inside each other for one contract. Each of them is written out where it is used, so
/// a few lines could ask for more than any computer can hold.
const DEEP: usize = 1000;

fn not_too_deep(program: &[Function]) -> Checked<()> {
    let functions: HashMap<&str, &Function> = program.iter().map(|f| (f.name.as_str(), f)).collect();
    fn count<'a>(e: &'a Expr, functions: &HashMap<&'a str, &'a Function>, done: &mut HashMap<&'a str, usize>) -> usize {
        match &e.kind {
            ExprKind::Neg(a) | ExprKind::Not(a) | ExprKind::As(a, _) | ExprKind::Fill(a, _) => count(a, functions, done),
            ExprKind::List(all) => all.iter().fold(0, |n, e| n.saturating_add(count(e, functions, done))),
            ExprKind::Forall(names, e) => names.iter().flat_map(|(_, lo, hi)| [lo, hi]).fold(count(e, functions, done), |n, e| n.saturating_add(count(e, functions, done))),
            ExprKind::Two(_, a, b) | ExprKind::At(a, b) => count(a, functions, done).saturating_add(count(b, functions, done)),
            ExprKind::If(t, a, b) => [t, a, b].into_iter().fold(0, |n, e| n.saturating_add(count(e, functions, done))),
            ExprKind::Call(name, args) => {
                let inside = match done.get(name.as_str()) {
                    Some(n) => *n,
                    // There is no recursion, so this ends.
                    None => {
                        let n = functions.get(name.as_str()).and_then(|g| g.one_line()).map_or(0, |v| count(v, functions, done));
                        done.insert(name, n);
                        n
                    }
                };
                args.iter().fold(inside.saturating_add(1), |n, a| n.saturating_add(count(a, functions, done)))
            }
            ExprKind::Num(_) | ExprKind::Bool(_) | ExprKind::Name(_) | ExprKind::Const(..) | ExprKind::Len(_) => 0,
        }
    }
    let mut done = HashMap::new();
    for f in program {
        // What `main` requires is code, and its calls are not written out.
        let code = if f.name == "main" { f.requires.len() } else { 0 };
        if let Some(e) = contracts(f).into_iter().skip(code).find(|e| count(e, &functions, &mut done) > DEEP) {
            return Err(problem("AP0002", e.pos, format!("this contract calls one-line functions that call others, more than {DEEP} in all"), "write one of them with a body between `{` and `}`"));
        }
    }
    Ok(())
}

/// Everything that is wrong, in the order of the files. `lost` are functions that are missing for a reason that is reported already,
/// and `hints` is what to say at a call of one that is just not there.
pub fn all(program: &mut [Function], lost: &HashSet<String>, hints: &HashMap<Pos, String>) -> Vec<Problem> {
    let (mut shapes, mut problems) = (HashMap::new(), Vec::new());
    for f in program.iter() {
        let shape = Shape { params: f.params.iter().map(|p| (p.0.clone(), p.1)).collect(), result: f.result.as_ref().map(|r| r.1), short: f.short };
        if shapes.insert(f.name.clone(), shape).is_some() {
            problems.push(problem("AP0102", f.pos, format!("there are two functions called `{}`", f.name), "give one of them another name"));
        }
    }
    if problems.is_empty() {
        problems = program.iter_mut().flat_map(|f| function(f, &shapes, lost, hints)).collect();
    }
    // Who gets to the end of a function is looked for in the program, so then too nothing may call itself.
    if problems.iter().all(|p| p.code == "AP0106") {
        problems.extend(no_recursion(program).and_then(|_| not_too_deep(program)).err());
    }
    // What was reported already stays out, unless nothing else is left: a mistake must never look like none.
    if problems.iter().any(|p| !p.code.is_empty()) {
        problems.retain(|p| !p.code.is_empty());
    }
    problems.sort_by_key(|p| p.pos);
    problems
}

pub fn check(program: &mut [Function]) -> Checked<()> {
    match all(program, &HashSet::new(), &HashMap::new()).into_iter().next() {
        Some(p) => Err(p),
        None => Ok(()),
    }
}
