//! Chooses which facts about arrays and `forall` a condition gets. The facts themselves are made in arrays.rs, and any choice
//! is right, so this file can only make a proof fail, never make a wrong one.
//!
//! It proves the condition without them first. When that fails, there are values for all variables. From those it makes whole
//! arrays: an element that was read has its value, and one that was not has the value of the nearest one before it that was.
//! Then it looks what is wrong there: an element that is not what the program put in it, or a `forall` that is false at some
//! place. Exactly those facts are added, and it looks again. When nothing is wrong, the values are a real example.

use crate::arrays::{put_in, Array, Forall, Id, Known, Part, Read};
use crate::ast::Ty;
use crate::bigint::Int;
use crate::logic::{Condition, Formula, Lin, Var};
use crate::products::{self, Product, Settled};
use crate::prove::Effort;
use crate::vcgen::{Question, Val};
use std::collections::{BTreeMap, BTreeSet, HashSet};

/// How many times to look again.
const ROUNDS: usize = 60;
/// A `forall` over at most so many places is tried at all of them.
const FEW: i128 = 5000;
/// How many wrong places of one `forall` are looked at in one round.
const AT_ONCE: usize = 6;

/// Whole arrays, for the values of one example.
pub struct Picture {
    known: Known,
    model: Vec<Int>,
    /// For each array that nothing is known about by itself: its elements that were read.
    points: BTreeMap<Id, BTreeMap<Int, Int>>,
}

fn small(n: &Int) -> Option<i128> {
    n.to_string().parse().ok()
}

impl Picture {
    fn number(&self, e: &Lin) -> Int {
        e.eval(&self.model)
    }

    fn val(&self, v: &Val, model: &[Int]) -> Int {
        match v {
            Val::Num(e) => e.eval(model),
            Val::Bool(f) => Int::from(f.eval(model) as i128),
            Val::Array(..) => unreachable!("an array holds no arrays"),
        }
    }

    fn element(&self, mut array: Id, at: &Int) -> Int {
        loop {
            array = match &self.known.arrays().all[array].1 {
                Array::Any => {
                    let Some(points) = self.points.get(&array) else { return Int::ZERO };
                    return points.range(..=at.clone()).next_back().or(points.first_key_value()).map_or(Int::ZERO, |p| p.1.clone());
                }
                Array::Put(before, i, v) => if self.number(i) == *at { return self.val(v, &self.model) } else { *before },
                Array::Fill(v) => return self.val(v, &self.model),
                Array::List(all) => {
                    let i = small(at).filter(|i| 0 <= *i && *i < all.len() as i128).unwrap_or(0);
                    return self.val(&all[i as usize], &self.model);
                }
                Array::Either(first, a, b) => if self.model[*first].is_zero() { *b } else { *a },
            }
        }
    }

    /// The arrays that this one was made from, and itself.
    fn family(&self, array: Id) -> HashSet<Id> {
        let (mut out, mut open) = (HashSet::new(), vec![array]);
        while let Some(a) = open.pop() {
            if !out.insert(a) {
                continue;
            }
            match &self.known.arrays().all[a].1 {
                Array::Put(b, ..) => open.push(*b),
                Array::Either(_, b, c) => open.extend([*b, *c]),
                _ => {}
            }
        }
        out
    }

    /// The places where something other than its neighbours can stand in this array.
    fn corners(&self, array: Id) -> BTreeSet<Int> {
        let mut out = BTreeSet::new();
        for a in self.family(array) {
            match &self.known.arrays().all[a].1 {
                Array::Any => out.extend(self.points.get(&a).into_iter().flat_map(|p| p.keys().cloned())),
                Array::Put(_, i, _) => { let i = self.number(i); out.insert(&i + &Int::ONE); out.insert(i); }
                Array::List(all) => out.extend((0..=all.len()).map(|i| Int::from(i as i128))),
                Array::Fill(_) | Array::Either(..) => {}
            }
        }
        out
    }

    /// Are the names in their ranges, and is the test false?
    fn wrong(&self, f: &Forall, at: &[Int]) -> bool {
        let mut m = self.model.clone();
        for ((v, n), (lo, hi)) in f.names.iter().zip(at).zip(&f.ranges) {
            if *n < lo.eval(&m) || *n >= hi.eval(&m) {
                return false;
            }
            m[*v] = n.clone();
            self.fill(f, &mut m);
        }
        self.fill(f, &mut m);
        !f.test.eval(&m)
    }

    /// The values of everything that depends on the names, for these values of them.
    fn fill(&self, f: &Forall, m: &mut [Int]) {
        for p in &f.parts {
            match p {
                Part::Read(r) => m[r.var] = self.element(r.array, &r.at.eval(m)),
                Part::Division { of, by, quotient, rest } => (m[*quotient], m[*rest]) = of.eval(m).div_rem(by),
            }
        }
    }

    /// Where the test can change from true to false when only this name moves, with the others as in `at`. When the elements
    /// at two such places next to each other are the same, all between them are too.
    fn turns(&self, f: &Forall, name: usize, at: &[Int]) -> Vec<Int> {
        let x = f.names[name];
        let mut m = self.model.clone();
        f.names.iter().zip(at).for_each(|(v, n)| m[*v] = n.clone());
        self.fill(f, &mut m);
        let (lo, hi) = (f.ranges[name].0.eval(&m), &f.ranges[name].1.eval(&m) - &Int::ONE);
        if lo > hi {
            return Vec::new();
        }
        let mut out = BTreeSet::from([lo.clone(), hi.clone()]);
        for r in reads(f) {
            let Some(by) = r.at.terms.get(&x).cloned() else { continue };
            m[x] = Int::ZERO;
            let rest = r.at.eval(&m);
            for c in self.corners(r.array) {
                let n = &(&c - &rest) * &by;
                out.extend([&n - &Int::ONE, n.clone(), &n + &Int::ONE]);
            }
        }
        // Between those the elements stay the same, so each comparison is one of a sum in which only this name moves.
        let mut sums = Vec::new();
        atoms(&f.test, &mut sums);
        for i in name + 1..f.names.len() {
            sums.extend([f.ranges[i].0.clone(), f.ranges[i].1.clone()]);
        }
        let inside = |out: BTreeSet<Int>| out.into_iter().filter(|n| lo <= *n && *n <= hi).collect::<BTreeSet<_>>();
        out = inside(out);
        let mut more = BTreeSet::new();
        for n in &out {
            m[x] = n.clone();
            self.fill(f, &mut m);
            for e in &sums {
                if let Some(c) = e.terms.get(&x) {
                    let turn = &n.clone() - &e.eval(&m).div_floor(c);
                    more.extend([&turn - &Int::ONE, turn.clone(), &turn + &Int::ONE]);
                }
            }
        }
        out.extend(inside(more));
        out.into_iter().collect()
    }

    /// Places where the `forall` is false, and whether all were looked at.
    fn search(&self, f: &Forall, most: usize) -> (Vec<Vec<Int>>, bool) {
        let mut found = Vec::new();
        // With a division, or with every second place, the test can turn in many more places than `turns` finds.
        let simple = f.parts.iter().all(|p| matches!(p, Part::Read(r) if f.names.iter().all(|v| r.at.terms.get(v).is_none_or(|c| c.abs() == Int::ONE))));
        let (lo, hi) = (self.number(&f.ranges[0].0), self.number(&f.ranges[0].1));
        let every = |lo: &Int, hi: &Int| small(&(hi - lo)).filter(|n| *n <= FEW).map(|n| (0..n.max(0)).map(|i| lo + &Int::from(i)).collect::<Vec<_>>());
        if f.names.len() == 1 {
            let all = every(&lo, &hi);
            let complete = all.is_some() || simple;
            let all = all.unwrap_or_else(|| self.turns(f, 0, &[lo.clone()]));
            for n in all {
                if self.wrong(f, std::slice::from_ref(&n)) {
                    found.push(vec![n]);
                    if found.len() == most {
                        break;
                    }
                }
            }
            return (found, complete);
        }
        let mut budget = 40 * FEW;
        let first = every(&lo, &hi);
        let mut complete = first.is_some();
        let first = first.unwrap_or_else(|| {
            // Where the second name starts, ends or turns, the first can turn too.
            let ends: Vec<Int> = self.turns(f, 1, &[lo.clone(), lo.clone()]).into_iter().chain(self.turns(f, 1, &[&hi - &Int::ONE, &hi - &Int::ONE])).collect();
            let mut out: BTreeSet<Int> = ends.iter().take(200).flat_map(|n| self.turns(f, 0, &[lo.clone(), n.clone()])).collect();
            out.extend(self.turns(f, 0, &[lo.clone(), lo.clone()]));
            out.into_iter().collect()
        });
        // Not looked at everywhere, but where one comparison between the two names is all there is, a wrong place would be
        // next to one of these.
        let mut sums = Vec::new();
        atoms(&f.test, &mut sums);
        sums.extend([f.ranges[1].0.clone(), f.ranges[1].1.clone()]);
        complete |= simple && sums.iter().filter(|e| f.names.iter().all(|v| e.terms.contains_key(v))).count() <= 1;
        for a in first {
            let mut m = self.model.clone();
            m[f.names[0]] = a.clone();
            self.fill(f, &mut m);
            let second = every(&f.ranges[1].0.eval(&m), &f.ranges[1].1.eval(&m)).filter(|s| (s.len() as i128) < budget)
                .unwrap_or_else(|| { complete &= simple; self.turns(f, 1, &[a.clone(), a.clone()]) });
            budget -= second.len() as i128;
            for b in second {
                let at = vec![a.clone(), b];
                if self.wrong(f, &at) {
                    found.push(at);
                    if found.len() == most {
                        return (found, true);
                    }
                }
            }
            if budget <= 0 {
                complete = false;
                break;
            }
        }
        (found, complete)
    }

    /// Sums that may stand for the name of a `forall`: where the condition reads arrays of the same family, and the ends.
    fn terms(&self, f: &Forall, name: usize, used: &[bool]) -> Vec<Lin> {
        let x = f.names[name];
        let one = Lin::num(Int::ONE);
        let mut out: Vec<Lin> = Vec::new();
        let divided = |e: &Lin| f.parts.iter().any(|p| matches!(p, Part::Division { quotient, rest, .. } if e.terms.contains_key(quotient) || e.terms.contains_key(rest)));
        for r in reads(f) {
            let Some(by) = r.at.terms.get(&x) else { continue };
            let mut rest = r.at.clone();
            rest.terms.remove(&x);
            // From `i * by + rest` at a known place to i, where that is a sum.
            let solve = |at: &Lin| {
                let e = at.sub(&rest);
                let whole = e.terms.values().chain([&e.k]).all(|c| c.div_rem(by).1.is_zero());
                whole.then(|| Lin { terms: e.terms.iter().map(|(v, c)| (*v, c.div_rem(by).0)).collect(), k: e.k.div_rem(by).0 })
            };
            if divided(&rest) {
                continue;
            }
            let family = self.family(r.array);
            for q in self.known.arrays().reads.iter().filter(|q| used.get(q.var) == Some(&true)) {
                if family.contains(&q.array) || !self.family(q.array).is_disjoint(&family) {
                    out.extend(solve(&q.at));
                }
            }
            for a in &family {
                if let Array::Put(_, i, _) = &self.known.arrays().all[*a].1 {
                    out.extend(solve(i));
                }
            }
        }
        out.extend([f.ranges[name].0.clone(), f.ranges[name].1.sub(&one)].into_iter().filter(|e| !divided(e)));
        out
    }

    /// What to show for a name: a value, or the elements of an array that were read.
    pub fn show(&self, name: &str, v: &Val) -> Vec<(String, String)> {
        match v {
            Val::Num(e) => vec![(name.into(), self.number(e).to_string())],
            Val::Bool(b) => vec![(name.into(), b.eval(&self.model).to_string())],
            Val::Array(id, len) => {
                let n = self.number(len);
                let mut out = Vec::new();
                if !len.terms.is_empty() {
                    out.push((format!("{name}.len"), n.to_string()));
                }
                let places: Vec<Int> = self.corners(*id).into_iter().filter(|i| i.signum() >= 0 && *i < n).collect();
                let places = if places.is_empty() && n.signum() > 0 { vec![Int::ZERO] } else { places };
                let bool = self.known.arrays().all[*id].0.ty() == Ty::Bool;
                for i in places {
                    let v = self.element(*id, &i);
                    out.push((format!("{name}[{i}]"), if bool { (!v.is_zero()).to_string() } else { v.to_string() }));
                }
                out
            }
        }
    }
}

/// The elements in the test of a `forall`.
fn reads(f: &Forall) -> impl Iterator<Item = &Read> {
    f.parts.iter().filter_map(|p| if let Part::Read(r) = p { Some(r) } else { None })
}

fn atoms(f: &Formula, out: &mut Vec<Lin>) {
    match f {
        Formula::Le(e) => out.push(e.clone()),
        Formula::Not(f) => atoms(f, out),
        Formula::And(fs) | Formula::Or(fs) => fs.iter().for_each(|f| atoms(f, out)),
        _ => {}
    }
}

/// Which variables the condition is about. A product that it is about is also about what is multiplied in it.
fn used(c: &Condition, products: &[Product]) -> Vec<bool> {
    fn go(f: &Formula, out: &mut Vec<bool>) {
        match f {
            Formula::Le(e) => e.terms.keys().for_each(|v| out[*v] = true),
            Formula::Bool(v) => out[*v] = true,
            Formula::Not(f) => go(f, out),
            Formula::And(fs) | Formula::Or(fs) => fs.iter().for_each(|f| go(f, out)),
            _ => {}
        }
    }
    let mut out = vec![false; c.vars.len()];
    c.facts.iter().chain([&c.goal]).for_each(|f| go(f, &mut out));
    loop {
        let mut more = false;
        for p in products {
            if !p.value.terms.keys().any(|v| out[*v]) {
                continue;
            }
            for v in p.x.terms.keys().chain(p.y.terms.keys()) {
                more |= !std::mem::replace(&mut out[*v], true);
            }
        }
        if !more {
            return out;
        }
    }
}

struct Search {
    picture: Picture,
    /// The `forall`s that are false in some example, which got values that show it.
    shown: HashSet<Var>,
    round: usize,
}

enum Next { Added, Real, Unclear }

impl Search {
    /// Adds what is wrong with these values.
    fn look(&mut self, model: Vec<Int>, products: &[Product]) -> Next {
        let p = &mut self.picture;
        p.model = model;
        let old = p.model.len();
        let used = used(p.known.condition(), products);
        let mut added = false;
        p.points.clear();
        let count = p.known.arrays().reads.len();
        let mut derived: Vec<usize> = Vec::new();
        let mut at: BTreeMap<(Id, Int), usize> = BTreeMap::new();
        for i in 0..count {
            let r = p.known.arrays().reads[i].clone();
            if !used[r.var] {
                continue;
            }
            if !matches!(p.known.arrays().all[r.array].1, Array::Any) {
                derived.push(i);
                continue;
            }
            let (place, value) = (p.number(&r.at), p.model[r.var].clone());
            let first = *at.entry((r.array, place.clone())).or_insert(i);
            let of = p.points.entry(r.array).or_default();
            if of.get(&place).is_some_and(|v| *v != value) {
                added |= p.known.same_place(first, i);
            } else {
                of.insert(place, value);
            }
        }
        // An element that no fact is about can have any value in the model, so here it gets the one that belongs there. What
        // an element was made from was read before it.
        for i in 0..count {
            let r = p.known.arrays().reads[i].clone();
            if !used[r.var] {
                p.model[r.var] = p.element(r.array, &p.number(&r.at));
            }
        }
        // What was put in an array, down to the one that it was made from.
        while let Some(i) = derived.pop() {
            let r = p.known.arrays().reads[i].clone();
            let place = p.number(&r.at);
            if r.var < old && p.element(r.array, &place) == p.model[r.var] {
                continue;
            }
            let next = match &p.known.arrays().all[r.array].1 {
                Array::Any => {
                    // A new read. If its place was read before, say at once that it is the same.
                    if let Some(first) = at.get(&(r.array, place)) {
                        added |= p.known.same_place(*first, i);
                    }
                    continue;
                }
                Array::Put(b, i, _) => (p.number(i) != place).then_some(*b),
                Array::Either(first, a, b) => Some(if p.model[*first].is_zero() { *b } else { *a }),
                _ => None,
            };
            added |= p.known.made(i, small(&place).unwrap_or(0).max(0) as usize);
            if let Some(b) = next {
                // `made` has read the array before it. Find that read, past the changes at other places.
                let mut b = b;
                let all = &p.known.arrays().all;
                while let Array::Put(c, i, _) = &all[b].1 {
                    let apart = i.sub(&r.at);
                    if !apart.terms.is_empty() || apart.k.is_zero() { break }
                    b = *c;
                }
                if let Some(j) = p.known.arrays().reads.iter().position(|q| q.array == b && q.at == r.at) {
                    if j >= count { derived.push(j) }
                }
            }
        }

        let mut unclear = false;
        for i in 0..p.known.arrays().foralls.len() {
            let f = p.known.arrays().foralls[i].clone();
            if !used.get(f.yes).copied().unwrap_or(false) {
                continue;
            }
            if p.model[f.yes].is_zero() {
                if self.shown.insert(f.yes) {
                    p.known.witness(i);
                    added = true;
                }
                continue;
            }
            // First where the condition already talks about.
            let mut had = HashSet::new();
            let mut wrong: Vec<Vec<Lin>> = Vec::new();
            for a in p.terms(&f, 0, &used) {
                let x = p.number(&a);
                if f.names.len() == 1 {
                    if had.insert(vec![x.clone()]) && p.wrong(&f, &[x]) {
                        wrong.push(vec![a]);
                    }
                    continue;
                }
                for b in p.terms(&f, 1, &used) {
                    let b = put_in(&b, &[(f.names[0], Val::Num(a.clone()))]);
                    let y = p.number(&b);
                    if had.insert(vec![x.clone(), y.clone()]) && p.wrong(&f, &[x.clone(), y]) {
                        wrong.push(vec![a.clone(), b]);
                    }
                }
            }
            wrong.truncate(AT_ONCE);
            if wrong.is_empty() && !added {
                let most = AT_ONCE << self.round.min(6);
                let (found, complete) = p.search(&f, most);
                unclear |= !complete;
                wrong = found.into_iter().map(|at| at.into_iter().map(Lin::num).collect()).collect();
            }
            for at in wrong {
                added |= p.known.instance(i, &at);
            }
        }
        self.round += 1;
        // An example is only shown when it is one, whatever happened above.
        let p = &self.picture;
        let real = || p.known.condition().refuted_by(&p.model)
            && products.iter().filter(|q| q.value.terms.keys().any(|v| used[*v])).all(|q| p.number(&q.value) == &p.number(&q.x) * &p.number(&q.y));
        if added { Next::Added } else if unclear || !real() { Next::Unclear } else { Next::Real }
    }
}

/// As products::settle, for a condition with arrays. With a real example comes a picture of it. All rounds share the effort.
pub fn settle(q: &Question, effort: &mut Effort) -> (Settled, Option<Picture>) {
    let picture = Picture { known: Known::new(&q.condition, &q.arrays), model: Vec::new(), points: BTreeMap::new() };
    let mut s = Search { picture, shown: HashSet::new(), round: 0 };
    for _ in 0..ROUNDS {
        if effort.over() {
            return (Settled::GaveUp, None);
        }
        let m = match products::settle(s.picture.known.condition(), &q.products, effort) {
            Settled::Wrong(m) => m,
            other => return (other, None),
        };
        match s.look(m, &q.products) {
            Next::Added => {}
            Next::Real => return (Settled::Wrong(s.picture.model.clone()), Some(s.picture)),
            Next::Unclear => break,
        }
    }
    (Settled::Unsettled, None)
}

/// No example was found, and the condition has a `forall` in it: that is why.
pub fn about_forall(q: &Question) -> bool {
    !q.arrays.foralls.is_empty()
}
