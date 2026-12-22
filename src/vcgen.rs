//! Turns a function into the conditions that have to hold. Trusted: a condition that is missing here is never proven.
//!
//! It walks through the body once and keeps, for the place where it is, what each name stands for and which facts are
//! known. SPEC.md, "What a proof means", lists what is asked.

mod arrays;

use crate::arrays::{Arrays, Id, Part};
use crate::ast::*;
use crate::bigint::Int;
use crate::help;
use crate::logic::{eq, iff, implies, le, not, Condition, Formula, Kind, Lin, Var};
use crate::products::Product;
use crate::types::fixed;
use std::collections::HashMap;

#[derive(Clone, Debug, PartialEq)]
pub enum Val {
    Num(Lin),
    Bool(Formula),
    /// Which array, and how long it is.
    Array(Id, Lin),
}

impl Val {
    fn num(self) -> Lin {
        match self {
            Val::Num(n) => n,
            _ => unreachable!("the type checker lets only numbers through here"),
        }
    }

    fn yes_no(self) -> Formula {
        match self {
            Val::Bool(b) => b,
            _ => unreachable!("the type checker lets only yes/no values through here"),
        }
    }
}

pub type Names = Vec<(String, Ty, Val)>;

pub struct Question {
    pub condition: Condition,
    /// The variables in it that stand for a product.
    pub products: Vec<Product>,
    /// What stands for an element of an array, and for a `forall`.
    pub arrays: Arrays,
    /// What to say when it does not hold. For `possible` questions: when it does.
    pub problem: Problem,
    /// The names that can be seen there, to show values for.
    pub names: Names,
    /// For what a whole pass of a loop does: `names` is from its start, and this is what it changed.
    pub after: Names,
    /// The calls before it, with their results.
    pub called: Vec<(String, Val)>,
    /// Asks for an example instead of a proof: is there an input that meets the `requires`?
    pub possible: bool,
}

#[derive(Clone, Default)]
struct State {
    names: Names,
    facts: Vec<Formula>,
    /// A loop has been here, so more values are possible than the program really has.
    unsure: bool,
    /// The results of the calls on the way here, of which only the contract is known.
    called: Vec<(String, Val)>,
}

struct Generator<'a> {
    functions: &'a HashMap<&'a str, &'a Function>,
    f: &'a Function,
    vars: Vec<Kind>,
    products: Vec<Product>,
    /// The variables that stand for a product, with the variables that are multiplied in it.
    parts: Vec<(Vec<Var>, Var)>,
    /// Each division so far: what is divided, by what, the quotient and the rest, and what is known about them.
    divisions: Vec<(Lin, Lin, Lin, Lin, Vec<Formula>)>,
    /// Each call so far: of what, with which inputs, and the result.
    calls: Vec<(String, Vec<Val>, Val)>,
    /// Each call in a contract so far: of what, with which inputs, the value, and what is known about it.
    written_out: Vec<(String, Vec<Val>, Val, Vec<Formula>)>,
    arrays: Arrays,
    /// How long each input is, for those that are arrays of any length.
    lengths: Vec<Lin>,
    /// The constants that are arrays, as far as they were used.
    tables: Vec<(String, Val)>,
    /// The test of a `forall` is being worked out.
    in_forall: bool,
    /// What depends on the names of that `forall`: the names, and the divisions of something that has them in it.
    depends: Vec<Var>,
    within: Vec<Part>,
    /// A contract is only worked out to ask whether every place in it is inside its array.
    asking: bool,
    /// While that is about a one-line function that the contract calls: the call, the names that can be seen there, and `unsure`.
    through: Option<(Pos, String, Names, bool)>,
    /// Takes each question as soon as it is there, because all of them together can need more memory than there is. False: stop.
    out: &'a mut dyn FnMut(Question) -> bool,
    stopped: bool,
}

fn at_least(a: &Lin, n: Int) -> Formula {
    le(&Lin::num(n), a)
}

fn at_most(a: &Lin, n: Int) -> Formula {
    le(a, &Lin::num(n))
}

/// The names that a block gives a new value. Its own names are in there too, which nobody outside can see.
fn changed<'a>(block: &'a Block, out: &mut Vec<&'a str>) {
    for s in block {
        match &s.kind {
            StmtKind::Set(name, _) | StmtKind::Put(name, ..) => out.push(name),
            StmtKind::If(_, then, other) => { changed(then, out); changed(other, out) }
            StmtKind::While { body, .. } => changed(body, out),
            StmtKind::Let { .. } | StmtKind::Return(_) | StmtKind::Print(_) => {}
        }
    }
}

/// `a and b` as two parts, so that an error can say which of them it is.
fn parts<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    match &e.kind {
        ExprKind::Two(Op::And, a, b) => { parts(a, out); parts(b, out) }
        _ => out.push(e),
    }
}

/// The furthest from zero that the sum can be.
fn size(vars: &[Kind], e: &Lin) -> Int {
    e.terms.iter().fold(e.k.abs(), |n, (v, c)| match &vars[*v] {
        Kind::Num(lo, hi) => &n + &(&c.abs() * &lo.abs().max(hi.abs())),
        Kind::Bool => unreachable!(),
    })
}

/// The lowest and highest value that the sum can have.
pub fn bounds(vars: &[Kind], e: &Lin) -> (Int, Int) {
    e.terms.iter().fold((e.k.clone(), e.k.clone()), |(lo, hi), (v, c)| match &vars[*v] {
        Kind::Num(a, b) => {
            let (a, b) = (c * a, c * b);
            (&lo + &a.clone().min(b.clone()), &hi + &a.max(b))
        }
        Kind::Bool => unreachable!(),
    })
}

/// x = n*q + r, with r closer to zero than n and never of the other sign than x. Exactly one q and r do that.
pub fn divide_fixed(vars: &mut Vec<Kind>, facts: &mut Vec<Formula>, x: &Lin, n: &Int) -> (Lin, Lin) {
    if x.terms.is_empty() {
        let (q, r) = x.k.div_rem(n);
        return (Lin::num(q), Lin::num(r));
    }
    let most = size(vars, x).div_rem(&n.abs()).0;
    let rest = &n.abs() - &Int::ONE;
    vars.push(Kind::Num(-&most, most));
    vars.push(Kind::Num(-&rest, rest));
    let (q, r) = (Lin::var(vars.len() - 2), Lin::var(vars.len() - 1));
    let zero = Int::ZERO;
    facts.push(eq(x, &q.times(n).add(&r)));
    facts.push(Formula::Or(vec![
        Formula::And(vec![at_least(x, zero.clone()), at_least(&r, zero.clone())]),
        Formula::And(vec![at_most(x, zero.clone()), at_most(&r, zero)]),
    ]));
    (q, r)
}

impl<'a> Generator<'a> {
    fn new(f: &'a Function, functions: &'a HashMap<&'a str, &'a Function>, out: &'a mut dyn FnMut(Question) -> bool) -> Self {
        Generator {
            functions, f, vars: Vec::new(), products: Vec::new(), parts: Vec::new(), divisions: Vec::new(), calls: Vec::new(), written_out: Vec::new(), arrays: Arrays::default(),
            lengths: Vec::new(), tables: Vec::new(), in_forall: false, depends: Vec::new(), within: Vec::new(), asking: false, through: None, out, stopped: false,
        }
    }
}

impl Generator<'_> {
    fn fresh(&mut self, ty: Ty) -> Val {
        if let Ty::Array(of, n) = ty {
            let lengths = std::mem::take(&mut self.lengths);
            let v = self.some_array(of, n, &lengths);
            self.lengths = lengths;
            return v;
        }
        self.vars.push(match ty {
            Ty::Bool => Kind::Bool,
            _ => { let (lo, hi) = ty.range(); Kind::Num(lo, hi) }
        });
        let v = self.vars.len() - 1;
        if ty == Ty::Bool { Val::Bool(Formula::Bool(v)) } else { Val::Num(Lin::var(v)) }
    }

    /// Ask for a proof of `goal`. From here on it is a known fact: when it fails, one error is enough.
    fn ask(&mut self, st: &mut State, goal: Formula, problem: Problem) {
        self.ask_after(st, goal, problem, None);
    }

    /// With `start`, the question is about a whole pass of a loop: these are the names it started with.
    fn ask_after(&mut self, st: &mut State, goal: Formula, mut problem: Problem, start: Option<&Names>) {
        if self.stopped {
            return;
        }
        problem.unsure = st.unsure;
        let condition = Condition { vars: self.vars.clone(), facts: st.facts.clone(), goal: goal.clone() };
        let (names, after) = match start {
            None => (st.names.clone(), Vec::new()),
            Some(start) => (start.clone(), st.names.iter().zip(start).filter(|(e, s)| e.2 != s.2).map(|(e, _)| e.clone()).collect()),
        };
        let arrays = self.known_arrays();
        self.stopped = !(self.out)(Question { condition, products: self.products.clone(), arrays, problem, names, after, called: st.called.clone(), possible: false });
        st.facts.push(goal);
    }

    fn ask_fits(&mut self, st: &mut State, e: &Expr, value: &Lin, ty: Ty, code: &'static str) {
        let (lo, hi) = ty.range();
        let goal = Formula::And(vec![at_least(value, lo), at_most(value, hi)]);
        let hint = match &e.kind { ExprKind::As(a, _) => help::may_change(a, ty), _ => help::does_not_fit(e) };
        self.ask(st, goal, problem(code, e.pos, format!("`{e}` may not fit {ty}"), hint));
    }

    /// A short name for a yes/no value, so that using it twice does not make the condition twice as long.
    fn short(&mut self, facts: &mut Vec<Formula>, f: Formula) -> Formula {
        // In a `forall` a name would have to depend on the names of the `forall`.
        if self.in_forall || matches!(f, Formula::True | Formula::False | Formula::Bool(_)) {
            return f;
        }
        let b = self.fresh(Ty::Bool).yes_no();
        facts.push(iff(b.clone(), f));
        b
    }

    /// The furthest from zero that the sum can be.
    fn size(&self, e: &Lin) -> Int {
        size(&self.vars, e)
    }

    fn divide_fixed(&mut self, facts: &mut Vec<Formula>, x: &Lin, n: &Int) -> (Lin, Lin) {
        divide_fixed(&mut self.vars, facts, x, n)
    }

    /// x * y. The same two values always get the same variable, so that a contract can name a product that the body calculates.
    fn multiply(&mut self, x: &Lin, y: &Lin) -> Lin {
        if x.terms.is_empty() {
            return y.times(&x.k);
        }
        if y.terms.is_empty() {
            return x.times(&y.k);
        }
        let (x, y) = if x <= y { (x, y) } else { (y, x) };
        if let Some(p) = self.products.iter().find(|p| p.x == *x && p.y == *y) {
            return p.value.clone();
        }
        // Written out as a sum of products of single variables, unless that gets too long.
        let value = if x.terms.len() * y.terms.len() <= 16 {
            let mut sum = Lin::num(&x.k * &y.k).plus(&y.k, &Lin { terms: x.terms.clone(), k: Int::ZERO }).plus(&x.k, &Lin { terms: y.terms.clone(), k: Int::ZERO });
            for (v, a) in &x.terms {
                for (w, b) in &y.terms {
                    sum = sum.plus(&(a * b), &Lin::var(self.pair(*v, *w)));
                }
            }
            sum
        } else {
            let most = &self.size(x) * &self.size(y);
            self.vars.push(Kind::Num(-&most, most));
            Lin::var(self.vars.len() - 1)
        };
        let new = Product { value: value.clone(), x: x.clone(), y: y.clone() };
        if !self.products.contains(&new) {
            self.products.push(new);
        }
        value
    }

    /// The variable for v * w. When one of them is a product already, all its parts count, so (a * b) * c is a * (b * c).
    fn pair(&mut self, v: Var, w: Var) -> Var {
        let of = |v: Var| self.parts.iter().find(|p| p.1 == v).map_or(vec![v], |p| p.0.clone());
        let mut all = of(v);
        all.extend(of(w));
        all.sort();
        let var = match self.parts.iter().find(|p| p.0 == all) {
            Some(p) => p.1,
            None => {
                let most = &self.size(&Lin::var(v)) * &self.size(&Lin::var(w));
                self.vars.push(Kind::Num(-&most, most));
                self.parts.push((all, self.vars.len() - 1));
                self.vars.len() - 1
            }
        };
        let (v, w) = (v.min(w), v.max(w));
        let new = Product { value: Lin::var(var), x: Lin::var(v), y: Lin::var(w) };
        if !self.products.contains(&new) {
            self.products.push(new);
        }
        var
    }

    /// The same as `divide_fixed`, for an n that is known to be other than 0.
    fn divide_by(&mut self, facts: &mut Vec<Formula>, x: &Lin, n: &Lin) -> (Lin, Lin) {
        if n.terms.is_empty() && !n.k.is_zero() {
            return self.divide_fixed(facts, x, &n.k);
        }
        let most = self.size(x);
        let rest = self.size(n);
        self.vars.push(Kind::Num(-&most, most));
        self.vars.push(Kind::Num(-&rest, rest));
        let (q, r) = (Lin::var(self.vars.len() - 2), Lin::var(self.vars.len() - 1));
        facts.push(eq(x, &self.multiply(&q, n).add(&r)));
        let (zero, one, below) = (Int::ZERO, Lin::num(Int::ONE), n.times(&Int::from(-1)));
        // r is on the same side of zero as x, not further from it than x, and closer to it than n.
        let closer = |r: &Lin| Formula::Or(vec![
            Formula::And(vec![at_least(n, Int::ONE), le(&r.add(&one), n)]),
            Formula::And(vec![at_most(n, Int::from(-1)), le(&r.add(&one), &below)]),
        ]);
        facts.push(Formula::Or(vec![
            Formula::And(vec![at_least(x, zero.clone()), at_least(&r, zero), le(&r, x), closer(&r)]),
            Formula::And(vec![at_most(x, Int::from(-1)), at_most(&r, Int::ZERO), le(x, &r), closer(&r.times(&Int::from(-1)))]),
        ]));
        (q, r)
    }

    /// x / n and x % n. The same division always gets the same quotient and rest. What is known about them is said again where it
    /// is needed, because it may have been learned on another path.
    fn divide(&mut self, facts: &mut Vec<Formula>, x: &Lin, n: &Lin) -> (Lin, Lin) {
        if self.in_forall && self.depends_on_name(x) {
            return self.divide_in_forall(facts, x, n);
        }
        let (q, r, known) = match self.divisions.iter().find(|d| d.0 == *x && d.1 == *n) {
            Some(d) => (d.2.clone(), d.3.clone(), d.4.clone()),
            None => {
                let mut known = Vec::new();
                let (q, r) = self.divide_by(&mut known, x, n);
                self.divisions.push((x.clone(), n.clone(), q.clone(), r.clone(), known.clone()));
                (q, r, known)
            }
        };
        for f in known {
            if !facts.contains(&f) {
                facts.push(f);
            }
        }
        (q, r)
    }

    /// With the lengths of the inputs of another function, whose contract is looked at.
    fn with_lengths<T>(&mut self, inputs: &[Val], look: impl FnOnce(&mut Self) -> T) -> T {
        let lengths = inputs.iter().map(|v| if let Val::Array(_, n) = v { n.clone() } else { Lin::num(Int::ZERO) }).collect();
        let own = std::mem::replace(&mut self.lengths, lengths);
        let out = look(self);
        self.lengths = own;
        out
    }

    /// The value of an expression in a contract: numbers have no size there, so nothing is asked.
    fn meaning(&mut self, e: &Expr, names: &Names, facts: &mut Vec<Formula>) -> Val {
        let mut st = State { names: names.clone(), facts: std::mem::take(facts), unsure: false, called: Vec::new() };
        let v = self.value(&mut st, e, true);
        *facts = st.facts;
        v
    }

    /// A call in a contract is only another way to write what the one-line function calculates, with these inputs in it. So
    /// nothing has to be proven or believed here: no limits of its types, and not its `requires`. It ends, because no function
    /// calls itself.
    fn write_out(&mut self, g: &Function, names: &Names, facts: &mut Vec<Formula>) -> Val {
        let inputs: Vec<Val> = names.iter().map(|x| x.2.clone()).collect();
        let value = g.one_line().expect("the type checker lets only one-line functions through here");
        if self.asking {
            // Whether its places are inside depends on what is known here. So nothing of this is kept for other places.
            return self.with_lengths(&inputs, |c| c.meaning(value, names, facts));
        }
        let (v, known) = match self.written_out.iter().find(|c| c.0 == g.name && c.1 == inputs) {
            Some(c) => (c.2.clone(), c.3.clone()),
            None => {
                // This only gives names to parts, such as the rest of a division, which exist for all inputs.
                let mut known = Vec::new();
                let v = match self.with_lengths(&inputs, |c| c.meaning(value, names, &mut known)) {
                    Val::Bool(f) => Val::Bool(self.short(&mut known, f)),
                    v => v,
                };
                self.written_out.push((g.name.clone(), inputs, v.clone(), known.clone()));
                (v, known)
            }
        };
        for f in known {
            if !facts.contains(&f) {
                facts.push(f);
            }
        }
        v
    }

    fn value(&mut self, st: &mut State, e: &Expr, contract: bool) -> Val {
        match &e.kind {
            ExprKind::Num(n) => Val::Num(Lin::num(n.clone())),
            ExprKind::Bool(b) => Val::Bool(if *b { Formula::True } else { Formula::False }),
            ExprKind::Name(n) => st.names.iter().find(|x| x.0 == *n).unwrap().2.clone(),
            ExprKind::Neg(a) => {
                let v = self.value(st, a, contract).num().times(&Int::from(-1));
                if !contract {
                    self.ask_fits(st, e, &v, e.ty, "AP0301");
                }
                Val::Num(v)
            }
            ExprKind::Not(a) => Val::Bool(not(self.value(st, a, contract).yes_no())),
            ExprKind::As(a, ty) => {
                let v = self.value(st, a, contract).num();
                self.ask_fits(st, e, &v, *ty, "AP0305");
                Val::Num(v)
            }
            ExprKind::Two(op @ (Op::And | Op::Or | Op::Implies), a, b) => {
                let a = self.value(st, a, contract).yes_no();
                // The right side runs only when the left side does not settle it, so what is learned there holds only then.
                let runs = if *op == Op::Or { not(a.clone()) } else { a.clone() };
                let before = st.facts.len();
                st.facts.push(runs.clone());
                let b = self.value(st, b, contract).yes_no();
                let learned = st.facts.split_off(before + 1);
                st.facts.pop();
                if contract && !self.asking {
                    // Only names for parts of the contract, which are always possible.
                    st.facts.extend(learned);
                } else if !learned.is_empty() {
                    st.facts.push(implies(runs, Formula::And(learned)));
                }
                Val::Bool(match op {
                    Op::And => Formula::And(vec![a, b]),
                    Op::Or => Formula::Or(vec![a, b]),
                    _ => implies(a, b),
                })
            }
            ExprKind::Two(op, a, b) => {
                let fixed_right = fixed(b);
                let (x, y) = (self.value(st, a, contract), self.value(st, b, contract));
                let (x, y) = match (x, y) {
                    (Val::Num(x), Val::Num(y)) => (x, y),
                    (x, y) => {
                        let (x, y) = (self.short(&mut st.facts, x.yes_no()), self.short(&mut st.facts, y.yes_no()));
                        let same = iff(x, y);
                        return Val::Bool(if *op == Op::Eq { same } else { not(same) });
                    }
                };
                match op {
                    Op::Eq => return Val::Bool(eq(&x, &y)),
                    Op::Ne => return Val::Bool(not(eq(&x, &y))),
                    Op::Lt => return Val::Bool(not(le(&y, &x))),
                    Op::Le => return Val::Bool(le(&x, &y)),
                    Op::Gt => return Val::Bool(not(le(&x, &y))),
                    Op::Ge => return Val::Bool(le(&y, &x)),
                    _ => {}
                }
                let v = match op {
                    Op::Add => x.add(&y),
                    Op::Sub => x.sub(&y),
                    Op::Mul => self.multiply(&x, &y),
                    _ => {
                        let (q, r) = match fixed_right {
                            Some(n) => self.divide(&mut st.facts, &x, &Lin::num(n)),
                            None => {
                                let zero = Lin::num(Int::ZERO);
                                self.ask(st, not(eq(&y, &zero)), problem("AP0306", e.pos, format!("`{b}` may be 0, and `{e}` divides by it"),
                                    "check it with an `if` first, or add it to `requires`"));
                                self.divide(&mut st.facts, &x, &y)
                            }
                        };
                        // The lowest number divided by -1 is the one quotient that can be too large. Its rest is refused
                        // too, because processors calculate both at once and fail.
                        if !contract && matches!(e.ty, Ty::Num(true, _)) && fixed(b).is_none_or(|n| n == Int::from(-1)) {
                            self.ask_fits(st, e, &q, e.ty, "AP0301");
                        }
                        if *op == Op::Div { q } else { r }
                    }
                };
                if !contract && matches!(op, Op::Add | Op::Sub | Op::Mul) {
                    self.ask_fits(st, e, &v, e.ty, "AP0301");
                }
                Val::Num(v)
            }
            ExprKind::If(test, a, b) => {
                let t = self.value(st, test, contract).yes_no();
                let t = self.short(&mut st.facts, t);
                // Each side runs only when it is chosen, so what is learned there holds only then.
                let mut sides = Vec::new();
                for (when, e) in [(t.clone(), a), (not(t), b)] {
                    let before = st.facts.len();
                    st.facts.push(when);
                    let v = self.value(st, e, contract);
                    sides.push((st.facts.split_off(before), v));
                }
                let new = match (&sides[0].1, &sides[1].1) {
                    // In a contract numbers have no size, so neither has this one, except that of its two sides.
                    (Val::Num(x), Val::Num(y)) => {
                        let most = self.size(x).max(self.size(y));
                        self.vars.push(Kind::Num(-&most, most));
                        Val::Num(Lin::var(self.vars.len() - 1))
                    }
                    (a @ Val::Array(..), b) => {
                        // The first fact of a side is that it was chosen.
                        let first = sides[0].0[0].clone();
                        self.one_of(&first, a, b)
                    }
                    _ => self.fresh(Ty::Bool),
                };
                let sides = sides.into_iter().map(|(mut facts, v)| {
                    facts.push(match (&new, v) {
                        (Val::Num(n), Val::Num(o)) => eq(n, &o),
                        (Val::Bool(n), Val::Bool(o)) => iff(n.clone(), o),
                        (Val::Array(..), Val::Array(..)) => Formula::True, // said by `one_of`
                        _ => unreachable!("the type checker lets only the same kind through here"),
                    });
                    Formula::And(facts)
                }).collect();
                st.facts.push(Formula::Or(sides));
                new
            }
            ExprKind::Call(n, args) => {
                let g = self.functions[n.as_str()];
                // In a `forall`, forall.rs lets only calls through that do not depend on its names. So they stand outside of it.
                let in_forall = std::mem::replace(&mut self.in_forall, false);
                let first = contract && self.asking && self.through.is_none();
                let mut names: Names = Vec::new();
                for ((p, ty, _), a) in g.params.iter().zip(args) {
                    let v = self.value(st, a, contract);
                    let v = self.stored(st, v);
                    names.push((p.clone(), *ty, v));
                }
                if contract {
                    if first {
                        self.through = Some((e.pos, n.clone(), st.names.clone(), st.unsure));
                    }
                    let v = self.write_out(g, &names, &mut st.facts);
                    if first {
                        self.through = None;
                    }
                    self.in_forall = in_forall;
                    return v;
                }
                let inputs: Vec<Val> = names.iter().map(|x| x.2.clone()).collect();
                for r in &g.requires {
                    let goal = self.with_lengths(&inputs, |c| c.meaning(r, &names, &mut st.facts)).yes_no();
                    self.ask(st, goal, problem("AP0302", e.pos, format!("`{e}` may break a rule of `{n}`: requires {r}"),
                        "check it with an `if` first, or add it to this function's own `requires`"));
                }
                let (r, ty, _) = g.result.as_ref().unwrap();
                // A function does nothing but calculate, so the same inputs give the same result. What its contract says is said
                // again, because it may have been learned on another path.
                let result = match self.calls.iter().find(|c| c.0 == *n && c.1 == inputs) {
                    Some(c) => c.2.clone(),
                    None => {
                        let new = self.with_lengths(&inputs, |c| c.fresh(*ty));
                        self.calls.push((n.clone(), inputs.clone(), new.clone()));
                        new
                    }
                };
                if !st.called.iter().any(|c| c.1 == result) {
                    st.called.push((n.clone(), result.clone()));
                }
                names.push((r.clone(), *ty, result.clone()));
                for x in &g.ensures {
                    let fact = self.with_lengths(&inputs, |c| c.meaning(x, &names, &mut st.facts)).yes_no();
                    st.facts.push(fact);
                }
                result
            }
            ExprKind::Const(n, v) => self.constant(st, n, v),
            ExprKind::At(a, i) => self.element(st, e, a, i, contract),
            ExprKind::Len(a) => match self.value(st, a, contract) {
                Val::Array(_, len) => Val::Num(len),
                _ => unreachable!("the type checker lets only arrays through here"),
            },
            ExprKind::List(_) | ExprKind::Fill(..) => self.written(st, e, contract),
            ExprKind::Forall(names, test) => self.forall(st, names, test),
        }
    }

    fn stored(&mut self, st: &mut State, v: Val) -> Val {
        match v {
            Val::Bool(f) => Val::Bool(self.short(&mut st.facts, f)),
            v => v,
        }
    }

    /// Returns what is known after the block, or None when every path through it returns.
    fn block(&mut self, block: &Block, mut st: State) -> Option<State> {
        let outside = st.names.len();
        for s in block {
            match &s.kind {
                StmtKind::Let { name, value, .. } => {
                    let v = self.value(&mut st, value, false);
                    let v = self.stored(&mut st, v);
                    st.names.push((name.clone(), value.ty, v));
                }
                StmtKind::Set(name, value) => {
                    let v = self.value(&mut st, value, false);
                    let v = self.stored(&mut st, v);
                    st.names.iter_mut().find(|x| x.0 == *name).unwrap().2 = v;
                }
                StmtKind::Put(name, at, value) => self.put(&mut st, s.pos, name, at, value),
                StmtKind::If(test, then, other) => {
                    let t = self.value(&mut st, test, false).yes_no();
                    let before = st.facts.len();
                    let (mut yes, mut no) = (st.clone(), st);
                    yes.facts.push(t.clone());
                    no.facts.push(not(t));
                    st = match (self.block(then, yes), self.block(other, no)) {
                        (Some(a), Some(b)) => self.join(before, a, b),
                        (a, b) => a.or(b)?,
                    };
                }
                StmtKind::While { test, invariants, decreases, body, .. } => st = self.repeat(st, test, invariants, decreases, body),
                StmtKind::Return(value) => {
                    let v = self.value(&mut st, value, false);
                    let v = self.stored(&mut st, v);
                    let (r, ty, _) = self.f.result.as_ref().unwrap();
                    // Contracts talk about the inputs and the result only.
                    let mut names: Names = st.names[..self.f.params.len()].to_vec();
                    names.push((r.clone(), *ty, v.clone()));
                    st.names.retain(|n| n.0 != *r);
                    st.names.push((r.clone(), *ty, v));
                    for x in &self.f.ensures {
                        let goal = self.meaning(x, &names, &mut st.facts).yes_no();
                        self.ask(&mut st, goal, problem("AP0303", s.pos, format!("this return may break: ensures {x}"), ""));
                    }
                    return None;
                }
                StmtKind::Print(pieces) => {
                    for p in pieces {
                        if let Piece::Value(e) = p {
                            self.value(&mut st, e, false);
                        }
                    }
                }
            }
        }
        st.names.truncate(outside);
        Some(st)
    }

    /// A loop. Its body is looked at once, for a pass that can be any of them: what the loop changes has values there of which
    /// only the invariants are known. What it does not change keeps its value, and so everything that is known about it.
    fn repeat(&mut self, mut st: State, test: &Expr, invariants: &[Expr], decreases: &Expr, body: &Block) -> State {
        let mut rules = Vec::new();
        invariants.iter().for_each(|e| parts(e, &mut rules));
        for e in &rules {
            self.ask_places(e, &st);
            let goal = self.meaning(e, &st.names, &mut st.facts).yes_no();
            self.ask(&mut st, goal, problem("AP0310", e.pos, format!("this invariant may be false when the loop starts: {e}"),
                "it has to be true before the first pass, and also when there is none"));
        }

        let mut names = Vec::new();
        changed(body, &mut names);
        for i in 0..st.names.len() {
            if names.contains(&st.names[i].0.as_str()) {
                // An array keeps its length, whatever happens to its elements.
                st.names[i].2 = self.fresh(st.names[i].1);
            }
        }
        st.unsure = true;
        for e in &rules {
            self.ask_places(e, &st);
            let fact = self.meaning(e, &st.names, &mut st.facts).yes_no();
            st.facts.push(fact);
        }
        // The condition is worked out before every pass and once more at the end, always with only the invariants known.
        let t = self.value(&mut st, test, false).yes_no();
        let mut after = st.clone();
        after.facts.push(not(t.clone()));

        st.facts.push(t);
        self.ask_places(decreases, &st);
        let first = self.meaning(decreases, &st.names, &mut st.facts).num();
        self.ask(&mut st, at_least(&first, Int::ZERO), problem("AP0308", decreases.pos, format!("`{decreases}` may be below 0 while the loop still runs"),
            "`decreases` has to be 0 or more whenever the condition is true"));
        let start = st.names.clone();
        // When every path through the body returns, there is no next pass to say anything about.
        if let Some(mut end) = self.block(body, st) {
            for e in &rules {
                let goal = self.meaning(e, &end.names, &mut end.facts).yes_no();
                self.ask_after(&mut end, goal, problem("AP0307", e.pos, format!("a pass of the loop may break this invariant: {e}"), ""), Some(&start));
            }
            // After the last pass it can read an element that is not there. That is a value like any other here, and always the
            // same one for the same arrays. When there is a next pass, its places were asked for above.
            let last = self.meaning(decreases, &end.names, &mut end.facts).num();
            self.ask_after(&mut end, not(le(&first, &last)), problem("AP0309", decreases.pos, format!("a pass of the loop may not make `{decreases}` smaller"),
                "it has to get smaller on every path through the loop, or the loop may never end"), Some(&start));
        }
        after
    }

    /// Two paths come together: a name that differs gets a new value, equal to the one of the path that was taken.
    fn join(&mut self, before: usize, mut a: State, mut b: State) -> State {
        let (mut from_a, mut from_b) = (a.facts.split_off(before), b.facts.split_off(before));
        let mut changed = false;
        for (x, y) in a.names.iter_mut().zip(&b.names) {
            if x.2 == y.2 {
                continue;
            }
            changed = true;
            if let (Val::Array(..), Val::Array(..)) = (&x.2, &y.2) {
                // Which path was taken gets a name of its own.
                let first = self.fresh(Ty::Bool).yes_no();
                from_a.push(first.clone());
                from_b.push(not(first.clone()));
                x.2 = self.one_of(&first, &x.2, &y.2);
                continue;
            }
            let new = self.fresh(x.1);
            for (facts, old) in [(&mut from_a, &x.2), (&mut from_b, &y.2)] {
                facts.push(match (&new, old) {
                    (Val::Num(n), Val::Num(o)) => eq(n, o),
                    (Val::Bool(n), Val::Bool(o)) => iff(n.clone(), o.clone()),
                    _ => unreachable!(),
                });
            }
            x.2 = new;
        }
        a.unsure |= b.unsure;
        b.called.retain(|n| !a.called.contains(n));
        a.called.append(&mut b.called);
        // With only the test itself on both sides, nothing was learned.
        if changed || from_a.len() > 1 || from_b.len() > 1 {
            a.facts.push(Formula::Or(vec![Formula::And(from_a), Formula::And(from_b)]));
        }
        a
    }
}

impl Question {
    /// The called functions whose result this question is about, directly or through what is known about other values.
    pub fn relies_on(&self) -> Vec<&str> {
        let mut seen = vec![false; self.condition.vars.len()];
        self.condition.goal.each_var(&mut |v| seen[v] = true);
        let facts: Vec<Vec<Var>> = self.condition.facts.iter().map(|f| { let mut all = Vec::new(); f.each_var(&mut |v| all.push(v)); all }).collect();
        // A plain comparison such as `a < b` does not make a about b. Only used for a message, so it need not be exact.
        loop {
            let mut more = false;
            for (f, vars) in self.condition.facts.iter().zip(&facts) {
                if !matches!(f, Formula::Le(_) | Formula::Not(_)) && vars.iter().any(|v| seen[*v]) {
                    vars.iter().for_each(|v| more |= !std::mem::replace(&mut seen[*v], true));
                }
            }
            if !more {
                break;
            }
        }
        let mut out: Vec<&str> = Vec::new();
        for (n, v) in &self.called {
            if let Val::Array(id, _) = v {
                if self.arrays.reads.iter().any(|r| r.array == *id && seen.get(r.var) == Some(&true)) && !out.contains(&n.as_str()) {
                    out.push(n);
                }
                continue;
            }
            let var = match v { Val::Num(e) => e.terms.keys().next().copied(), Val::Bool(Formula::Bool(v)) => Some(*v), _ => None };
            if var.is_some_and(|v| seen[v]) && !out.contains(&n.as_str()) {
                out.push(n);
            }
        }
        out
    }
}

pub fn questions(f: &Function, functions: &HashMap<&str, &Function>, out: &mut dyn FnMut(Question) -> bool) {
    let mut g = Generator::new(f, functions, out);
    let mut st = State::default();
    for (i, (n, ty, _)) in f.params.iter().enumerate() {
        let v = g.input(i, *ty);
        st.names.push((n.clone(), *ty, v));
    }
    for r in &f.requires {
        // What `main` requires is worked out when the program starts, so like any calculation it has to fit.
        let fact = if f.name == "main" {
            g.value(&mut st, r, false).yes_no()
        } else {
            g.ask_places(r, &st);
            g.meaning(r, &st.names, &mut st.facts).yes_no()
        };
        st.facts.push(fact);
    }
    if let Some(first) = f.requires.first().filter(|_| !g.stopped) {
        let condition = Condition { vars: g.vars.clone(), facts: st.facts.clone(), goal: Formula::False };
        let problem = problem("AP0304", first.pos, format!("no input can meet the `requires` of `{}`, so it could never {}", f.name, if f.name == "main" { "start" } else { "be called" }), "one of them is wrong, or two contradict each other");
        let arrays = g.known_arrays();
        g.stopped = !(g.out)(Question { condition, products: g.products.clone(), arrays, problem, names: st.names.clone(), after: Vec::new(), called: Vec::new(), possible: true });
    }
    if !g.stopped {
        g.ask_places_of_result(&st);
        g.block(&f.body, st);
    }
}

/// Do the inputs and the `ensures` leave only one answer? The first name in `names` after the inputs is one answer, the
/// second is another. None when the function returns nothing.
pub fn only_answer(f: &Function, functions: &HashMap<&str, &Function>) -> Option<Question> {
    let (r, ty, _) = f.result.as_ref()?;
    // A contract alone asks nothing.
    let mut none = |_| true;
    let mut g = Generator::new(f, functions, &mut none);
    let mut st = State::default();
    for (i, (n, ty, _)) in f.params.iter().enumerate() {
        let v = g.input(i, *ty);
        st.names.push((n.clone(), *ty, v));
    }
    let inputs = st.names.clone();
    let answers = [g.fresh(*ty), g.fresh(*ty)];
    for x in &f.requires {
        let fact = g.meaning(x, &inputs, &mut st.facts).yes_no();
        st.facts.push(fact);
    }
    for a in &answers {
        let mut names = inputs.clone();
        names.push((r.clone(), *ty, a.clone()));
        for x in &f.ensures {
            let fact = g.meaning(x, &names, &mut st.facts).yes_no();
            st.facts.push(fact);
        }
        st.names.push((r.clone(), *ty, a.clone()));
    }
    let [a, b] = answers;
    let goal = g.same_result(a, b);
    let arrays = g.known_arrays();
    let condition = Condition { vars: g.vars, facts: st.facts, goal };
    Some(Question { condition, products: g.products, arrays, problem: problem("", f.pos, "", ""), names: st.names, after: Vec::new(), called: Vec::new(), possible: false })
}
