//! Works out the type of every expression, and refuses what SPEC.md does not allow.

use crate::ast::*;
use crate::bigint::Int;
use std::collections::{HashMap, HashSet};

type Checked<T> = Result<T, Problem>;

struct Shape {
    params: Vec<Ty>,
    result: Option<Ty>,
}

struct Checker<'a> {
    shapes: &'a HashMap<String, Shape>,
    /// Names that can be seen here: type, and whether it can be changed.
    seen: Vec<(String, Ty, bool)>,
    /// Every name in this function, seen here or not.
    all: HashSet<String>,
    /// What each open number turned out to be.
    open: Vec<Option<Ty>>,
    in_main: bool,
    contract: bool,
    result: Option<Ty>,
}

/// Is this a fixed number: written in the program, or a calculation with only such numbers?
pub fn fixed(e: &Expr) -> Option<Int> {
    match &e.kind {
        ExprKind::Num(n) => Some(n.clone()),
        ExprKind::Neg(a) => fixed(a).map(|n| -&n),
        ExprKind::As(a, _) => fixed(a),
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
            _ => ty,
        }
    }

    fn same(&mut self, pos: Pos, wanted: Ty, found: Ty) -> Checked<()> {
        let (w, f) = (self.known(wanted), self.known(found));
        match (w, f) {
            _ if w == f => {}
            (Ty::Open(i), Ty::Num(..) | Ty::Open(_)) => self.open[i] = Some(f),
            (Ty::Num(..), Ty::Open(i)) => self.open[i] = Some(w),
            _ => {
                let hint = if matches!((w, f), (Ty::Num(..), Ty::Num(..))) { format!("convert it with `as {w}`") } else { String::new() };
                return Err(problem("AP0103", pos, format!("expected {w}, found {f}"), hint));
            }
        }
        Ok(())
    }

    fn number(&mut self, e: &mut Expr) -> Checked<Ty> {
        let ty = self.expr(e)?;
        if self.known(ty) == Ty::Bool {
            return Err(problem("AP0103", e.pos, "expected a number, found bool", ""));
        }
        Ok(ty)
    }

    fn yes_no(&mut self, e: &mut Expr) -> Checked<()> {
        let ty = self.expr(e)?;
        self.same(e.pos, Ty::Bool, ty)
    }

    /// In a contract numbers have no size, so any two numbers go together.
    fn pair(&mut self, pos: Pos, a: Ty, b: Ty) -> Checked<()> {
        if self.contract && self.known(a) != Ty::Bool && self.known(b) != Ty::Bool { Ok(()) } else { self.same(pos, a, b) }
    }

    fn expr(&mut self, e: &mut Expr) -> Checked<Ty> {
        let pos = e.pos;
        e.ty = match &mut e.kind {
            ExprKind::Num(_) => {
                self.open.push(None);
                Ty::Open(self.open.len() - 1)
            }
            ExprKind::Bool(_) => Ty::Bool,
            ExprKind::Name(n) => match self.seen.iter().find(|s| s.0 == *n) {
                Some(s) => s.1,
                None => return Err(problem("AP0101", pos, format!("nothing here is called `{n}`"), "")),
            },
            ExprKind::Neg(a) => self.number(a)?,
            ExprKind::Not(a) => {
                self.yes_no(a)?;
                Ty::Bool
            }
            ExprKind::Two(op, a, b) => match op {
                Op::And | Op::Or | Op::Implies => {
                    if *op == Op::Implies && !self.contract {
                        return Err(problem("AP0205", pos, "`implies` is only for contracts, not for what a program works out", "write `not a or b`"));
                    }
                    self.yes_no(a)?;
                    self.yes_no(b)?;
                    Ty::Bool
                }
                Op::Eq | Op::Ne => {
                    let (x, y) = (self.expr(a)?, self.expr(b)?);
                    self.pair(b.pos, x, y)?;
                    Ty::Bool
                }
                Op::Lt | Op::Le | Op::Gt | Op::Ge => {
                    let (x, y) = (self.number(a)?, self.number(b)?);
                    self.pair(b.pos, x, y)?;
                    Ty::Bool
                }
                Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Rem => {
                    let (x, y) = (self.number(a)?, self.number(b)?);
                    self.pair(b.pos, x, y)?;
                    match (op, fixed(b)) {
                        // There is no place in a contract to prove that it is not zero.
                        (Op::Div | Op::Rem, None) if self.contract => {
                            return Err(problem("AP0202", pos, format!("`{b}` is not a fixed number, so a contract cannot divide by it"),
                                "say it with a multiplication, as in `r * b <= a`"));
                        }
                        (Op::Div | Op::Rem, Some(n)) if n.is_zero() => return Err(problem("AP0203", pos, "this divides by zero", "")),
                        _ => {}
                    }
                    x
                }
            },
            ExprKind::Call(n, args) => {
                if self.contract {
                    return Err(problem("AP0205", pos, "contracts cannot call functions", "write out what you want to say"));
                }
                let Some(shape) = self.shapes.get(n.as_str()) else {
                    return Err(problem("AP0101", pos, format!("there is no function called `{n}`"), ""));
                };
                let Some(result) = shape.result else { return Err(problem("AP0109", pos, "`main` cannot be called", "")) };
                if args.len() != shape.params.len() {
                    return Err(problem("AP0108", pos, format!("`{n}` takes {} inputs, not {}", shape.params.len(), args.len()), ""));
                }
                for (a, want) in args.iter_mut().zip(&shape.params) {
                    let ty = self.expr(a)?;
                    self.same(a.pos, *want, ty)?;
                }
                result
            }
            ExprKind::If(test, a, b) => {
                self.yes_no(test)?;
                let (x, y) = (self.expr(a)?, self.expr(b)?);
                self.pair(b.pos, x, y)?;
                x
            }
            ExprKind::As(a, ty) => {
                if self.contract {
                    return Err(problem("AP0205", pos, "contracts do not need `as`", "numbers of different types can be compared and added directly in a contract"));
                }
                if *ty == Ty::Bool {
                    return Err(problem("AP0103", pos, "a number cannot become a bool", "compare it, as in `x != 0`"));
                }
                self.number(a)?;
                *ty
            }
        };
        Ok(e.ty)
    }

    fn declare(&mut self, name: &str, ty: Ty, mutable: bool, pos: Pos) -> Checked<()> {
        if !self.all.insert(name.into()) {
            return Err(problem("AP0102", pos, format!("`{name}` is already used in this function"), "choose another name"));
        }
        self.seen.push((name.into(), ty, mutable));
        Ok(())
    }

    /// Returns whether every path through the block ends in `return`.
    fn block(&mut self, block: &mut Block) -> Checked<bool> {
        let outside = self.seen.len();
        let mut ended = false;
        for s in block {
            if ended {
                return Err(problem("AP0107", s.pos, "this never runs: every path before it returns", "remove it"));
            }
            match &mut s.kind {
                StmtKind::Let { name, mutable, ty, value } => {
                    let found = self.expr(value)?;
                    if let Some(want) = ty {
                        self.same(value.pos, *want, found)?;
                    }
                    self.declare(name, found, *mutable, s.pos)?;
                }
                StmtKind::Set(name, value) => {
                    let Some((_, ty, mutable)) = self.seen.iter().find(|x| x.0 == *name).cloned() else {
                        return Err(problem("AP0101", s.pos, format!("nothing here is called `{name}`"), "make it with `let mut`"));
                    };
                    if !mutable {
                        return Err(problem("AP0104", s.pos, format!("`{name}` cannot be changed"), "only names made with `let mut` can; copy an input to one first"));
                    }
                    let found = self.expr(value)?;
                    self.same(value.pos, ty, found)?;
                }
                StmtKind::If(test, then, other) => {
                    self.yes_no(test)?;
                    ended = self.block(then)? & self.block(other)?;
                }
                StmtKind::While { test, invariants, decreases, body, .. } => {
                    self.yes_no(test)?;
                    self.contract = true;
                    invariants.iter_mut().try_for_each(|e| self.yes_no(e))?;
                    self.number(decreases)?;
                    self.contract = false;
                    // The condition can be false at once, so a `return` in the loop does not end every path.
                    self.block(body)?;
                }
                StmtKind::Return(value) => {
                    let Some(want) = self.result else { return Err(problem("AP0109", s.pos, "`main` returns nothing", "")) };
                    let found = self.expr(value)?;
                    self.same(value.pos, want, found)?;
                    ended = true;
                }
                StmtKind::Print(pieces) => {
                    if !self.in_main {
                        return Err(problem("AP0110", s.pos, "only `main` can print", "return the value and print it in `main`"));
                    }
                    for p in pieces {
                        if let Piece::Value(e) = p {
                            self.expr(e)?;
                        }
                    }
                }
            }
        }
        self.seen.truncate(outside);
        Ok(ended)
    }

    /// Fill in the types that were still open, and check that the numbers fit.
    fn close(&self, e: &mut Expr) -> Checked<()> {
        e.ty = match self.known(e.ty) {
            Ty::Open(_) => Ty::Num(true, 64),
            ty => ty,
        };
        match &mut e.kind {
            ExprKind::Num(n) => {
                let (lo, hi) = e.ty.range();
                if *n < lo || *n > hi {
                    return Err(problem("AP0105", e.pos, format!("{n} does not fit {}, which goes from {lo} to {hi}", e.ty), "use a larger type"));
                }
            }
            ExprKind::Neg(a) | ExprKind::Not(a) | ExprKind::As(a, _) => self.close(a)?,
            ExprKind::Two(_, a, b) => {
                self.close(a)?;
                self.close(b)?;
            }
            ExprKind::If(t, a, b) => [t, a, b].into_iter().try_for_each(|e| self.close(e))?,
            ExprKind::Call(_, args) => args.iter_mut().try_for_each(|a| self.close(a))?,
            ExprKind::Bool(_) | ExprKind::Name(_) => {}
        }
        Ok(())
    }

    fn close_block(&self, block: &mut Block) -> Checked<()> {
        for s in block {
            match &mut s.kind {
                StmtKind::Let { value, .. } | StmtKind::Set(_, value) | StmtKind::Return(value) => self.close(value)?,
                StmtKind::If(test, then, other) => {
                    self.close(test)?;
                    self.close_block(then)?;
                    self.close_block(other)?;
                }
                // Numbers in `invariant` and `decreases` have no size, as in every contract.
                StmtKind::While { test, body, .. } => {
                    self.close(test)?;
                    self.close_block(body)?;
                }
                StmtKind::Print(pieces) => {
                    for p in pieces {
                        if let Piece::Value(e) = p {
                            self.close(e)?;
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

fn function(f: &mut Function, shapes: &HashMap<String, Shape>) -> Checked<()> {
    let main = f.name == "main";
    if main && (f.result.is_some() || !f.ensures.is_empty()) {
        return Err(problem("AP0109", f.pos, "`main` returns nothing, so it has no `->` and no `ensures`", "write `fn main() { ... }`, and print the result"));
    }
    if main && f.params.is_empty() && !f.requires.is_empty() {
        return Err(problem("AP0109", f.pos, "this `main` takes nothing, so there is nothing to require", "remove the `requires`"));
    }
    if !main && f.result.is_none() {
        return Err(problem("AP0109", f.pos, format!("`{}` returns nothing, and only `main` can do that", f.name), "add a result, as in `-> (r: i32)`"));
    }
    let mut c = Checker {
        shapes, seen: Vec::new(), all: HashSet::new(), open: Vec::new(), in_main: main, contract: !main, result: f.result.as_ref().map(|r| r.1),
    };
    for (n, ty, pos) in &f.params {
        c.declare(n, *ty, false, *pos)?;
    }
    // The program itself looks at what `main` requires, when it starts. So that is code, with numbers that have a size.
    f.requires.iter_mut().try_for_each(|e| c.yes_no(e))?;
    if let Some((n, ty, pos)) = &f.result {
        c.declare(n, *ty, false, *pos)?;
    }
    f.ensures.iter_mut().try_for_each(|e| c.yes_no(e))?;
    // The result has no value inside the body, so its name is free there: `let r = ...; return r;` is what people write.
    if let Some((n, ..)) = &f.result {
        c.seen.pop();
        c.all.remove(n);
    }
    c.contract = false;
    if !c.block(&mut f.body)? && !main {
        return Err(problem("AP0106", f.pos, format!("`{}` can reach its end without a `return`", f.name), ""));
    }
    if main {
        f.requires.iter_mut().try_for_each(|e| c.close(e))?;
    }
    c.close_block(&mut f.body)
}

pub fn calls(block: &Block, out: &mut Vec<(String, Pos)>) {
    fn expr(e: &Expr, out: &mut Vec<(String, Pos)>) {
        match &e.kind {
            ExprKind::Neg(a) | ExprKind::Not(a) | ExprKind::As(a, _) => expr(a, out),
            ExprKind::Two(_, a, b) => { expr(a, out); expr(b, out) }
            ExprKind::If(t, a, b) => [t, a, b].into_iter().for_each(|e| expr(e, out)),
            ExprKind::Call(n, args) => {
                out.push((n.clone(), e.pos));
                args.iter().for_each(|a| expr(a, out));
            }
            _ => {}
        }
    }
    for s in block {
        match &s.kind {
            StmtKind::Let { value, .. } | StmtKind::Set(_, value) | StmtKind::Return(value) => expr(value, out),
            StmtKind::If(test, then, other) => { expr(test, out); calls(then, out); calls(other, out) }
            StmtKind::While { test, body, .. } => { expr(test, out); calls(body, out) }
            StmtKind::Print(ps) => ps.iter().for_each(|p| if let Piece::Value(e) = p { expr(e, out) }),
        }
    }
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
                    return Err(problem("AP0204", *pos, format!("this call of `{name}` can come back to a function that is still running"), "this version has no recursion yet"));
                }
                at = name.clone();
            }
        }
    }
    Ok(())
}

pub fn check(program: &mut [Function]) -> Checked<()> {
    let mut shapes = HashMap::new();
    for f in program.iter() {
        let shape = Shape { params: f.params.iter().map(|p| p.1).collect(), result: f.result.as_ref().map(|r| r.1) };
        if shapes.insert(f.name.clone(), shape).is_some() {
            return Err(problem("AP0102", f.pos, format!("there are two functions called `{}`", f.name), ""));
        }
    }
    program.iter_mut().try_for_each(|f| function(f, &shapes))?;
    no_recursion(program)
}
