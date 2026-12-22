//! The part of vcgen.rs that is about arrays and `forall`. Trusted. What is known about them is in ../arrays.rs.

use super::*;
use crate::arrays::{put_in, put_in_all, Array, Forall};
use std::sync::Arc;

impl Generator<'_> {
    /// An array that nothing is known about yet, as long as its type says. `lengths`: of the inputs that the type talks about.
    pub(super) fn some_array(&mut self, of: Flat, n: Length, lengths: &[Lin]) -> Val {
        let id = self.arrays.make(&self.vars, of, Array::Any);
        Val::Array(id, self.long(n, lengths))
    }

    pub(super) fn long(&self, n: Length, lengths: &[Lin]) -> Lin {
        match n {
            Length::Fixed(n) => Lin::num(Int::from(n as i128)),
            Length::Of(i) => lengths[i].clone(),
        }
    }

    /// An input. One without a fixed length has any length that an array can have.
    pub(super) fn input(&mut self, i: usize, ty: Ty) -> Val {
        let mut len = Lin::num(Int::ZERO);
        if ty_is_as_long_as(ty, i) {
            self.vars.push(Kind::Num(Int::ZERO, Int::from(LONGEST as i128)));
            len = Lin::var(self.vars.len() - 1);
        }
        self.lengths.push(len);
        self.fresh(ty)
    }

    fn ask_inside(&mut self, st: &mut State, pos: Pos, array: &dyn std::fmt::Display, len: &Lin, i: &Expr, at: &Lin) {
        let goal = Formula::And(vec![at_least(at, Int::ZERO), le(&at.add(&Lin::num(Int::ONE)), len)]);
        let long = if len.terms.is_empty() { format!("`{array}` has {} elements, so its places are 0 to {}", len.k, &len.k - &Int::ONE) } else { format!("its places are 0 to `{array}.len` - 1") };
        let (mut pos, mut text, hint) = (pos, format!("`{i}` may be outside `{array}`"), format!("{long}. Add a `requires`, an `invariant` or an `if` that keeps `{i}` inside"));
        let Some((call, name, names, unsure)) = self.through.clone() else { return self.ask(st, goal, problem("AP0311", pos, text, hint)) };
        // The place is in a function that a contract calls, but what is missing is missing in the contract.
        (pos, text) = (call, format!("in `{name}`, which this contract calls, {text}"));
        let own = std::mem::replace(&mut st.names, names);
        st.unsure = unsure;
        self.ask(st, goal, problem("AP0311", pos, text, format!("{long}. Say in front of this call, or in an earlier `requires` or `invariant`, that the place is inside")));
        st.names = own;
    }

    pub(super) fn element(&mut self, st: &mut State, e: &Expr, a: &Expr, i: &Expr, contract: bool) -> Val {
        let Val::Array(id, len) = self.value(st, a, contract) else { unreachable!("the type checker lets only arrays through here") };
        let at = self.value(st, i, contract).num();
        if !contract || self.asking {
            self.ask_inside(st, e.pos, a, &len, i, &at);
        }
        let v = self.arrays.read(&mut self.vars, id, &at);
        // Each value was proven to fit when it was put in this array, on the way to here. Only here that is known.
        if let (Flat::Num(..), Val::Num(n), false) = (self.arrays.all[id].0, &v, contract) {
            let (lo, hi) = self.arrays.all[id].0.ty().range();
            if self.arrays.ranges[id] != (lo.clone(), hi.clone()) {
                st.facts.extend([at_least(n, lo), at_most(n, hi)]);
            }
        }
        v
    }

    pub(super) fn put(&mut self, st: &mut State, pos: Pos, name: &str, i: &Expr, value: &Expr) {
        let at = self.value(st, i, false).num();
        let v = self.value(st, value, false);
        let v = self.stored(st, v);
        let place = st.names.iter().position(|x| x.0 == name).unwrap();
        let Val::Array(id, len) = st.names[place].2.clone() else { unreachable!("the type checker lets only arrays through here") };
        self.ask_inside(st, pos, &name, &len, i, &at);
        let of = self.arrays.all[id].0;
        st.names[place].2 = Val::Array(self.arrays.make(&self.vars, of, Array::Put(id, at, v)), len);
    }

    /// An array written out: `[1, 2, 3]` or `[0; 200]`.
    pub(super) fn written(&mut self, st: &mut State, e: &Expr, contract: bool) -> Val {
        let Ty::Array(of, n) = e.ty else { unreachable!("the type checker gives an array the type of one") };
        let array = match &e.kind {
            ExprKind::List(all) => Array::List(Arc::new(all.iter().map(|x| {
                let v = self.value(st, x, contract);
                self.stored(st, v)
            }).collect())),
            ExprKind::Fill(v, _) => {
                let v = self.value(st, v, contract);
                Array::Fill(self.stored(st, v))
            }
            _ => unreachable!(),
        };
        let len = self.long(n, &self.lengths);
        Val::Array(self.arrays.make(&self.vars, of, array), len)
    }

    /// A constant. An array is made once, so that every use of it is the same array.
    pub(super) fn constant(&mut self, st: &mut State, name: &str, value: &Expr) -> Val {
        if !matches!(value.ty, Ty::Array(..)) {
            return self.value(st, value, true);
        }
        if let Some(t) = self.tables.iter().find(|t| t.0 == name) {
            return t.1.clone();
        }
        let v = self.written(st, value, true);
        self.tables.push((name.into(), v.clone()));
        v
    }

    /// One of two arrays of the same length, by a yes/no value.
    pub(super) fn one_of(&mut self, first: &Formula, a: &Val, b: &Val) -> Val {
        let (Val::Array(x, n), Val::Array(y, m)) = (a, b) else { unreachable!("the type checker lets only arrays through here") };
        assert_eq!(n, m, "the type checker lets only arrays of the same length through here");
        let first = match first {
            Formula::Bool(first) => *first,
            Formula::True => return a.clone(),
            Formula::False => return b.clone(),
            _ => unreachable!("a test gets a name before it chooses an array"),
        };
        let of = self.arrays.all[*x].0;
        Val::Array(self.arrays.make(&self.vars, of, Array::Either(first, *x, *y)), n.clone())
    }

    /// Is one of these variables in it?
    fn has(f: &Formula, vars: &[Var]) -> bool {
        match f {
            Formula::Le(e) => e.terms.keys().any(|v| vars.contains(v)),
            Formula::Bool(v) => vars.contains(v),
            Formula::Not(f) => Self::has(f, vars),
            Formula::And(fs) | Formula::Or(fs) => fs.iter().any(|f| Self::has(f, vars)),
            Formula::True | Formula::False => false,
        }
    }

    /// `forall`: a yes/no variable. Its test is worked out once, for names that can have any value.
    pub(super) fn forall(&mut self, st: &mut State, names: &[(String, Expr, Expr)], test: &Expr) -> Val {
        // One `forall` can be worked out in the middle of another, through a call of a one-line function.
        let (outer_depends, outer_within) = (std::mem::take(&mut self.depends), std::mem::take(&mut self.within));
        assert!(!self.in_forall, "a `forall` in another one");
        let (outside, facts, before) = (st.names.len(), st.facts.len(), self.arrays.reads.len());
        let (mut vars, mut ranges) = (Vec::new(), Vec::new());
        for (n, lo, hi) in names {
            let (lo, hi) = (self.value(st, lo, true).num(), self.value(st, hi, true).num());
            let most = self.size(&lo).max(self.size(&hi));
            self.vars.push(Kind::Num(-&most, most));
            let v = self.vars.len() - 1;
            let at = Lin::var(v);
            st.names.push((n.clone(), Ty::Num(true, 64), Val::Num(at.clone())));
            if self.asking {
                st.facts.extend([le(&lo, &at), le(&at.add(&Lin::num(Int::ONE)), &hi)]);
            }
            vars.push(v);
            self.depends.push(v);
            // The range of a second name can have the first one in it.
            self.in_forall = true;
            ranges.push((lo, hi));
        }
        let meant = self.value(st, test, true).yes_no();
        self.in_forall = false;
        st.names.truncate(outside);
        // An element at a place that depends on a name is no element by itself: it belongs to the test.
        let (mut parts, mut depends) = (std::mem::replace(&mut self.within, outer_within), std::mem::replace(&mut self.depends, outer_depends));
        let new = self.arrays.reads.split_off(before);
        if self.asking {
            // Here the test was only worked out for one value of the names, to ask about the places in it. What the whole
            // `forall` says is worked out apart from that, and only then does it count as known for what comes after it.
            st.facts.truncate(facts);
            self.arrays.reads.extend(new.into_iter().filter(|r| !r.at.terms.keys().any(|v| depends.contains(v))));
            self.asking = false;
            let v = self.forall(st, names, test);
            self.asking = true;
            return v;
        }
        for r in new {
            if r.at.terms.keys().any(|v| depends.contains(v)) {
                depends.push(r.var);
                parts.push(Part::Read(r));
            } else {
                self.arrays.reads.push(r);
            }
        }
        // In the order in which they were made, so that each comes after what is in it.
        parts.sort_by_key(|p| match p { Part::Read(r) => r.var, Part::Division { rest, .. } => *rest });
        // forall.rs lets nothing through that would need more. This holds the two files to it.
        assert!(!st.facts[facts..].iter().any(|f| Self::has(f, &depends)), "a fact that depends on a name of a `forall`");
        assert!(!self.products.iter().any(|p| [&p.value, &p.x, &p.y].iter().any(|e| e.terms.keys().any(|v| depends.contains(v)))), "a product that depends on a name of a `forall`");

        // The same question about the same arrays gets the same variable.
        for f in &self.arrays.foralls {
            if f.names.len() != vars.len() || f.parts.len() != parts.len() {
                continue;
            }
            let mut with: Vec<(Var, Val)> = f.names.iter().zip(&vars).map(|(a, b)| (*a, Val::Num(Lin::var(*b)))).collect();
            let same = f.parts.iter().zip(&parts).all(|(a, b)| match (a, b) {
                (Part::Read(a), Part::Read(b)) => {
                    let same = a.array == b.array && put_in(&a.at, &with) == b.at;
                    with.push((a.var, self.arrays.value(b.array, b.var)));
                    same
                }
                (Part::Division { of: a, by: n, quotient: q, rest: r }, Part::Division { of: b, by: m, quotient, rest }) => {
                    let same = n == m && put_in(a, &with) == *b;
                    with.extend([(*q, Val::Num(Lin::var(*quotient))), (*r, Val::Num(Lin::var(*rest)))]);
                    same
                }
                _ => false,
            });
            if same && f.ranges.iter().zip(&ranges).all(|(a, b)| put_in(&a.0, &with) == b.0 && put_in(&a.1, &with) == b.1) && put_in_all(&f.test, &with) == meant {
                return Val::Bool(Formula::Bool(f.yes));
            }
        }
        self.vars.push(Kind::Bool);
        let yes = self.vars.len() - 1;
        self.arrays.foralls.push(Forall { yes, names: vars, ranges, test: meant, parts });
        Val::Bool(Formula::Bool(yes))
    }

    pub(super) fn depends_on_name(&self, x: &Lin) -> bool {
        // An element that was read since the `forall` began depends on a name when its place does.
        x.terms.keys().any(|v| self.depends.contains(v) || self.arrays.reads.iter().any(|r| r.var == *v && r.at.terms.keys().any(|w| self.depends.contains(w))))
    }

    /// The quotient and the rest get their meaning in each place where the test is used.
    pub(super) fn divide_in_forall(&mut self, facts: &mut Vec<Formula>, x: &Lin, n: &Lin) -> (Lin, Lin) {
        assert!(n.terms.is_empty() && !n.k.is_zero(), "forall.rs lets only fixed numbers through here");
        if self.asking {
            // The places in the test are asked for one value of the names, so here it has its meaning at once.
            let (q, r) = divide_fixed(&mut self.vars, facts, x, &n.k);
            self.depends.extend([&q, &r].iter().flat_map(|e| e.terms.keys().copied()));
            return (q, r);
        }
        let made = self.within.iter().find_map(|p| match p {
            Part::Division { of, by, quotient, rest } if of == x && *by == n.k => Some((*quotient, *rest)),
            _ => None,
        });
        let (quotient, rest) = made.unwrap_or_else(|| {
            let (q, r) = divide_fixed(&mut self.vars, &mut Vec::new(), x, &n.k);
            let [q, r] = [q, r].map(|e| *e.terms.first_key_value().expect("it is a variable").0);
            self.within.push(Part::Division { of: x.clone(), by: n.k.clone(), quotient: q, rest: r });
            self.depends.extend([q, r]);
            (q, r)
        });
        (Lin::var(quotient), Lin::var(rest))
    }

    /// The arrays, with the divisions that have a quotient already.
    pub(super) fn known_arrays(&self) -> Arrays {
        let mut out = self.arrays.clone();
        if out.foralls.iter().any(|f| f.parts.iter().any(|p| matches!(p, Part::Division { .. }))) {
            out.divisions = self.divisions.iter().filter(|d| d.1.terms.is_empty()).map(|d| (d.0.clone(), d.1.k.clone(), d.2.clone(), d.3.clone(), d.4.clone())).collect();
        }
        out
    }

    /// Does this contract read an array, by itself or in a one-line function that it calls?
    fn reads(&self, e: &Expr) -> bool {
        let (mut left, mut been) = (vec![e], Vec::new());
        while let Some(e) = left.pop() {
            if crate::forall::reads(e) {
                return true;
            }
            for name in crate::forall::calls(e) {
                if !been.contains(&name) {
                    been.push(name);
                    left.extend(self.functions[name].one_line());
                }
            }
        }
        false
    }

    /// Every place that a contract reads has to be inside its array. `st` is what is known where the contract stands.
    pub(super) fn ask_places(&mut self, e: &Expr, st: &State) {
        if self.reads(e) {
            self.asking = true;
            self.value(&mut st.clone(), e, true);
            self.asking = false;
        }
    }

    /// The same for all `ensures` of the function, with any result.
    pub(super) fn ask_places_of_result(&mut self, st: &State) {
        let Some((r, ty, _)) = &self.f.result else { return };
        if !self.f.ensures.iter().any(|e| self.reads(e)) {
            return;
        }
        let mut st = st.clone();
        let v = self.fresh(*ty);
        st.names.push((r.clone(), *ty, v));
        for e in &self.f.ensures {
            self.ask_places(e, &st);
            let fact = self.meaning(e, &st.names, &mut st.facts).yes_no();
            st.facts.push(fact);
        }
    }

    /// Are two results the same? For arrays that is a question about every element.
    pub(super) fn same_result(&mut self, a: Val, b: Val) -> Formula {
        match (a, b) {
            (Val::Num(a), Val::Num(b)) => eq(&a, &b),
            (Val::Array(a, n), Val::Array(b, _)) => {
                self.vars.push(Kind::Num(Int::ZERO, Int::from(LONGEST as i128)));
                let i = self.vars.len() - 1;
                let before = self.arrays.reads.len();
                let (x, y) = (self.arrays.read(&mut self.vars, a, &Lin::var(i)), self.arrays.read(&mut self.vars, b, &Lin::var(i)));
                let reads = self.arrays.reads.split_off(before);
                let test = match (x, y) { (Val::Num(x), Val::Num(y)) => eq(&x, &y), (x, y) => iff(x.yes_no(), y.yes_no()) };
                self.vars.push(Kind::Bool);
                let yes = self.vars.len() - 1;
                self.arrays.foralls.push(Forall { yes, names: vec![i], ranges: vec![(Lin::num(Int::ZERO), n)], test, parts: reads.into_iter().map(Part::Read).collect() });
                Formula::Bool(yes)
            }
            (a, b) => iff(a.yes_no(), b.yes_no()),
        }
    }
}

fn ty_is_as_long_as(ty: Ty, i: usize) -> bool {
    matches!(ty, Ty::Array(_, Length::Of(k)) if k == i)
}
