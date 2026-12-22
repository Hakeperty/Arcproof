//! Multiplying two variables. The conditions know only sums, so a product is a variable of its own, and this file says what is
//! known about it.
//!
//! Trusted here: `corner`, `pair`, `real`, `each_value` and the differences made in `settle`. All the rest only picks numbers to use
//! `corner` with and products to use `pair` with, and any of them are right.

use crate::bigint::Int;
use crate::kernel;
use crate::logic::{eq, implies, le, Condition, Formula, Kind, Lin, Var};
use crate::prove::{prove, Answer, Effort};
use std::collections::BTreeSet;
use std::cell::Cell;

/// `value` is x * y. It is a sum of variables that each stand for a product of single variables, so that x * (y + z) and
/// x * y + x * z are the same sum.
#[derive(Clone, Debug, PartialEq)]
pub struct Product {
    pub value: Lin,
    pub x: Lin,
    pub y: Lin,
}

pub enum Settled {
    /// The checker has accepted a proof.
    Proven,
    /// The checker refused a proof: a mistake in ArcProof.
    Refused(String),
    Wrong(Vec<Int>),
    GaveUp,
    /// No proof and no real example, after trying as many numbers as allowed.
    Unsettled,
}

/// How many times to look again at the values where a proof failed.
const ROUNDS: usize = 24;

/// How many cases to go through when variables are fixed one value at a time.
const CASES: usize = 2000;

/// (x - c) * (y - d) is at least 0 when x and y are on the same side of c and d, and at most 0 when they are not.
/// Written out it is x*y - d*x - c*y + c*d, which is a sum when x*y is a variable. This is true for every c and d.
fn corner(p: &Product, c: &Int, d: &Int) -> [Formula; 4] {
    let e = p.value.plus(&-d, &p.x).plus(&-c, &p.y).add(&Lin::num(c * d));
    let (zero, c, d) = (Lin::num(Int::ZERO), Lin::num(c.clone()), Lin::num(d.clone()));
    let when = |a: Formula, b: Formula, then: Formula| implies(Formula::And(vec![a, b]), then);
    [
        when(le(&c, &p.x), le(&d, &p.y), le(&zero, &e)),
        when(le(&p.x, &c), le(&p.y, &d), le(&zero, &e)),
        when(le(&c, &p.x), le(&p.y, &d), le(&e, &zero)),
        when(le(&p.x, &c), le(&d, &p.y), le(&e, &zero)),
    ]
}

/// Two products side by side. Equal factors give equal products, for all numbers. And with factors from 0 up, larger factors
/// do not give a smaller product: 0 <= a <= c and 0 <= b <= d gives a*b <= c*b <= c*d.
fn pair(p: &Product, q: &Product) -> [Formula; 2] {
    let zero = Lin::num(Int::ZERO);
    [
        implies(Formula::And(vec![eq(&p.x, &q.x), eq(&p.y, &q.y)]), eq(&p.value, &q.value)),
        implies(Formula::And(vec![le(&zero, &p.x), le(&p.x, &q.x), le(&zero, &p.y), le(&p.y, &q.y)]), le(&p.value, &q.value)),
    ]
}

/// Is every product in these values really the product?
fn real(products: &[Product], model: &[Int]) -> bool {
    products.iter().all(|p| p.value.eval(model) == &p.x.eval(model) * &p.y.eval(model))
}

fn atoms<'a>(f: &'a Formula, out: &mut Vec<&'a Lin>) {
    match f {
        Formula::Le(e) => out.push(e),
        Formula::Not(f) => atoms(f, out),
        Formula::And(fs) | Formula::Or(fs) => fs.iter().for_each(|f| atoms(f, out)),
        _ => {}
    }
}

fn floor(a: &Int, b: &Int) -> Int {
    a.div_floor(b)
}

type Range = (Int, Int);

/// Lowest and highest value of a sum.
fn range(e: &Lin, of: &[Range]) -> Range {
    e.terms.iter().fold((e.k.clone(), e.k.clone()), |(lo, hi), (v, c)| {
        let (a, b) = (c * &of[*v].0, c * &of[*v].1);
        if a <= b { (&lo + &a, &hi + &b) } else { (&lo + &b, &hi + &a) }
    })
}

/// Lowest and highest value of each variable, as far as the facts say so directly.
fn ranges(c: &Condition) -> Vec<Range> {
    let mut of: Vec<Range> = c.vars.iter().map(|k| match k {
        Kind::Num(lo, hi) => (lo.clone(), hi.clone()),
        Kind::Bool => (Int::ZERO, Int::ONE),
    }).collect();
    let mut sums = Vec::new();
    fn sure<'a>(f: &'a Formula, out: &mut Vec<&'a Lin>) {
        match f {
            Formula::Le(e) => out.push(e),
            Formula::And(fs) => fs.iter().for_each(|f| sure(f, out)),
            _ => {}
        }
    }
    c.facts.iter().for_each(|f| sure(f, &mut sums));
    for _ in 0..4 {
        for e in &sums {
            // The rest of the sum is at least `low`, so by * v is at most -low.
            for (v, by) in &e.terms {
                let mut rest = (*e).clone();
                rest.terms.remove(v);
                let most = -&range(&rest, &of).0;
                if by.signum() > 0 {
                    let n = floor(&most, by);
                    if n < of[*v].1 { of[*v].1 = n }
                } else {
                    let n = -&floor(&most, &-by);
                    if n > of[*v].0 { of[*v].0 = n }
                }
            }
        }
    }
    of
}

/// Numbers worth trying for one side of a product: its limits, 0, and what the condition compares it with.
fn numbers(e: &Lin, of: &[Range], compared: &[&Lin]) -> Vec<Int> {
    let (lo, hi) = range(e, of);
    let mut out = BTreeSet::from([lo.clone(), hi.clone(), Int::ZERO]);
    if let (1, Some((v, a))) = (e.terms.len(), e.terms.first_key_value()) {
        for c in compared.iter().filter(|c| c.terms.len() == 1) {
            if let Some(b) = c.terms.get(v) {
                let n = floor(&-&c.k, b);
                for n in [n.clone(), &n + &Int::ONE] {
                    out.insert(&(a * &n) + &e.k);
                }
            }
        }
    }
    out.into_iter().filter(|n| lo <= *n && *n <= hi).take(8).collect()
}

fn add(c: &mut Condition, f: Formula) {
    if !c.facts.contains(&f) {
        c.facts.push(f);
    }
}

/// Go through the values of a few variables, chosen so that with those fixed no product of two variables is left. Every case is
/// then a proof or a real example. None when that would take too many cases and no example came up.
///
/// Trusted: that no value is left out. The limits it starts from are proven first.
fn each_value(condition: &Condition, products: &[Product], ask: &dyn Fn(&Condition) -> Settled) -> Option<Settled> {
    let of = ranges(condition);
    let single: Vec<(Var, &Product)> = products.iter().filter(|p| p.value.terms.len() == 1).map(|p| (*p.value.terms.first_key_value().unwrap().0, p)).collect();
    let mut held: Vec<Var> = Vec::new();
    fn fixed(e: &Lin, held: &[Var], single: &[(Var, &Product)]) -> bool {
        e.terms.keys().all(|v| held.contains(v) || single.iter().any(|(w, p)| w == v && fixed(&p.x, held, single) && fixed(&p.y, held, single)))
    }
    let size = |v: &Var| &of[*v].1 - &of[*v].0;
    while let Some((_, p)) = single.iter().find(|(_, p)| !fixed(&p.x, &held, &single) && !fixed(&p.y, &held, &single)) {
        let own = |e: &Lin| e.terms.keys().copied().filter(|v| !held.contains(v) && !single.iter().any(|s| s.0 == *v)).min_by_key(|v| size(v));
        held.push([own(&p.x), own(&p.y)].into_iter().flatten().min_by_key(|v| size(v))?);
    }
    let few = Int::from(CASES as i128);
    if held.is_empty() || held.iter().any(|v| size(v).signum() < 0) {
        return None;
    }
    let count = held.iter().fold(Int::ONE, |n, v| &n * &(&size(v) + &Int::ONE));
    let all = count <= few;
    if all {
        let inside = held.iter().flat_map(|v| [le(&Lin::num(of[*v].0.clone()), &Lin::var(*v)), le(&Lin::var(*v), &Lin::num(of[*v].1.clone()))]).collect();
        match ask(&Condition { vars: condition.vars.clone(), facts: condition.facts.clone(), goal: Formula::And(inside) }) {
            Settled::Proven => {}
            _ => return None,
        }
    }
    let mut at: Vec<Int> = held.iter().map(|v| of[*v].0.clone()).collect();
    for _ in 0..CASES {
        let mut c = condition.clone();
        let mut known: Vec<(Var, Int)> = held.iter().copied().zip(at.iter().cloned()).collect();
        c.facts.splice(0..0, known.iter().map(|(v, n)| eq(&Lin::var(*v), &Lin::num(n.clone()))));
        let value = |e: &Lin, known: &[(Var, Int)]| {
            e.terms.iter().try_fold(e.k.clone(), |n, (v, by)| known.iter().find(|k| k.0 == *v).map(|k| &n + &(by * &k.1)))
        };
        // A product inside another one comes first in the list or later, so go through it until nothing new is found.
        let mut done = vec![false; single.len()];
        loop {
            let mut more = false;
            for (i, (v, p)) in single.iter().enumerate().filter(|(i, _)| !done[*i]).collect::<Vec<_>>() {
                let (x, y) = (value(&p.x, &known), value(&p.y, &known));
                let (n, other) = match (&x, &y) {
                    (Some(x), _) => (x, &p.y),
                    (_, Some(y)) => (y, &p.x),
                    _ => continue,
                };
                c.facts.push(eq(&p.value, &other.times(n)));
                if let (Some(x), Some(y)) = (&x, &y) {
                    known.push((*v, x * y));
                }
                (done[i], more) = (true, true);
            }
            if !more {
                break;
            }
        }
        match ask(&c) {
            Settled::Proven => {}
            Settled::Wrong(m) => return if real(products, &m) { Some(Settled::Wrong(m)) } else { None },
            other => return Some(other),
        }
        // The next values, like the digits of a number.
        let mut i = 0;
        while i < at.len() {
            at[i] = &at[i] + &Int::ONE;
            if at[i] <= of[held[i]].1 {
                break;
            }
            at[i] = of[held[i]].0.clone();
            i += 1;
        }
        if i == at.len() {
            return if all { Some(Settled::Proven) } else { None };
        }
    }
    None
}

/// Prove a condition, or find real values that break it.
pub fn settle(condition: &Condition, products: &[Product], effort: &mut Effort) -> Settled {
    let left = Cell::new(*effort);
    let out = settle_within(condition, products, &left);
    *effort = left.get();
    out
}

fn settle_within(condition: &Condition, products: &[Product], left: &Cell<Effort>) -> Settled {
    let answer = |c: &Condition| {
        let mut e = left.get();
        let a = prove(c, &mut e);
        left.set(e);
        a
    };
    let ask = |c: &Condition| match answer(c) {
        Answer::Proven(proof) => kernel::check(c, &proof).map_or_else(|e| Settled::Refused(e.to_string()), |_| Settled::Proven),
        Answer::Wrong(m) if condition.refuted_by(&m) => Settled::Wrong(m),
        Answer::Wrong(_) => Settled::Refused("the values do not fit".into()),
        Answer::GaveUp => Settled::GaveUp,
    };
    // Only the products that matter here, with those inside others.
    let mut used = BTreeSet::new();
    let mut all = Vec::new();
    condition.facts.iter().chain([&condition.goal]).for_each(|f| atoms(f, &mut all));
    all.iter().for_each(|e| used.extend(e.terms.keys().copied()));
    let mut mine: Vec<Product> = Vec::new();
    loop {
        let before = mine.len();
        for p in products {
            if !mine.contains(p) && p.value.terms.keys().all(|v| used.contains(v)) {
                used.extend(p.x.terms.keys().chain(p.y.terms.keys()).copied());
                mine.push(p.clone());
            }
        }
        if mine.len() == before {
            break;
        }
    }
    // The others can have any value in the answer, so give them the right one before it is shown.
    let finish = |mut m: Vec<Int>| {
        for p in products {
            if let (1, Some((v, _))) = (p.value.terms.len(), p.value.terms.first_key_value()) {
                if !used.contains(v) {
                    m[*v] = &p.x.eval(&m) * &p.y.eval(&m);
                }
            }
        }
        Settled::Wrong(m)
    };
    // a * c and b * c: what is known about (a - b) * c says which of them is larger.
    let single = mine.len();
    for i in 0..single {
        for j in 0..i {
            if mine.len() >= single + 12 {
                break;
            }
            let (p, q) = (mine[i].clone(), mine[j].clone());
            let both = [(&p.x, &p.y, &q.x, &q.y), (&p.x, &p.y, &q.y, &q.x), (&p.y, &p.x, &q.x, &q.y), (&p.y, &p.x, &q.y, &q.x)];
            let same = both.into_iter().find(|(a, c, b, d)| c == d && a != b);
            if let Some((a, c, b, _)) = same {
                let new = Product { value: p.value.sub(&q.value), x: a.sub(b), y: c.clone() };
                if !new.x.terms.is_empty() && !mine.contains(&new) {
                    mine.push(new);
                }
            }
        }
    }

    // Sums can always be settled, given the time. Products cannot, so there it is not only the time.
    let late = |s: Settled| if matches!(s, Settled::GaveUp) && !mine.is_empty() { Settled::Unsettled } else { s };
    let mut c = condition.clone();
    if !mine.is_empty() {
        let of = ranges(condition);
        for p in &mine {
            let (xs, ys) = (numbers(&p.x, &of, &all), numbers(&p.y, &of, &all));
            let ((xlo, xhi), (ylo, yhi)) = (range(&p.x, &of), range(&p.y, &of));
            for a in &xs {
                for b in &ys {
                    // Skip the sides that hold nothing but the limit itself.
                    let empty = [*a == xhi || *b == yhi, *a == xlo || *b == ylo, *a == xhi || *b == ylo, *a == xlo || *b == yhi];
                    corner(p, a, b).into_iter().zip(empty).filter(|(_, e)| !e).for_each(|(f, _)| add(&mut c, f));
                }
            }
        }
    }
    for round in 0..ROUNDS {
        if round == 2 {
            if let Some(end) = each_value(condition, &mine, &ask) {
                return if let Settled::Wrong(m) = end { finish(m) } else { late(end) };
            }
        }
        let m = match ask(&c) {
            Settled::Wrong(m) => m,
            other => return late(other),
        };
        if real(&mine, &m) {
            return finish(m);
        }
        // The products do not fit. With one side held at its value they are sums, so a real example nearby is easy to find.
        for left in [true, false] {
            let mut near = c.clone();
            for p in &mine {
                let (held, free) = if left { (&p.x, &p.y) } else { (&p.y, &p.x) };
                let n = held.eval(&m);
                near.facts.push(eq(held, &Lin::num(n.clone())));
                near.facts.push(eq(&p.value, &free.times(&n)));
            }
            if let Settled::Wrong(m) = ask(&near) {
                if real(&mine, &m) {
                    return finish(m);
                }
            }
        }
        // Otherwise rule these values out, and look again.
        for p in &mine {
            let turned = Product { value: p.value.clone(), x: p.y.clone(), y: p.x.clone() };
            for (p, q) in mine.iter().filter(|q| *q != p).flat_map(|q| [(p, q), (&turned, q)]) {
                pair(p, q).into_iter().filter(|f| !f.eval(&m)).for_each(|f| add(&mut c, f));
            }
        }
        for p in mine.iter().filter(|p| p.value.eval(&m) != &p.x.eval(&m) * &p.y.eval(&m)) {
            corner(p, &p.x.eval(&m), &p.y.eval(&m)).into_iter().for_each(|f| add(&mut c, f));
        }
    }
    Settled::Unsettled
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pairs_are_true_for_every_number() {
        let p = Product { value: Lin::var(4), x: Lin::var(0), y: Lin::var(1) };
        let q = Product { value: Lin::var(5), x: Lin::var(2), y: Lin::var(3) };
        let all = -4i128..=4;
        for (a, b, c, d) in all.clone().flat_map(|a| all.clone().map(move |b| (a, b))).flat_map(|(a, b)| (-4..=4).flat_map(move |c| (-4..=4).map(move |d| (a, b, c, d)))) {
            let m = [a, b, c, d, a * b, c * d].map(Int::from);
            assert!(pair(&p, &q).iter().all(|f| f.eval(&m)), "{a} {b} {c} {d}");
            // And they do say something: with equal factors, no other result is left.
            if (a, b) == (c, d) {
                let m = [a, b, c, d, a * b, c * d + 1].map(Int::from);
                assert!(!pair(&p, &q)[0].eval(&m));
            }
        }
    }

    #[test]
    fn corners_are_true_for_every_number() {
        let p = Product { value: Lin::var(2), x: Lin::var(0), y: Lin::var(1) };
        for x in -5i128..=5 {
            for y in -5..=5 {
                let m = [Int::from(x), Int::from(y), Int::from(x * y)];
                for c in -6..=6 {
                    for d in -6..=6 {
                        assert!(corner(&p, &Int::from(c), &Int::from(d)).iter().all(|f| f.eval(&m)), "{x} {y} {c} {d}");
                    }
                }
                // And at the values themselves they allow nothing but the product.
                for wrong in [x * y - 1, x * y + 1] {
                    let m = [Int::from(x), Int::from(y), Int::from(wrong)];
                    assert!(!corner(&p, &Int::from(x), &Int::from(y)).iter().all(|f| f.eval(&m)));
                }
            }
        }
    }
}
