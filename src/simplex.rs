//! Finds fractions that satisfy a set of upper and lower limits on sums, or the limits that contradict each other.
//! This is the simplex method in the form used by solvers ("A fast linear-arithmetic solver for DPLL(T)", 2006).
//! Not trusted: see kernel.rs.

use crate::bigint::Int;
use crate::logic::Var;
use std::collections::{BTreeMap, HashMap};
use std::ops::{Add, Div, Mul, Sub};

/// A fraction in lowest terms, with the lower part above 0.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Rat {
    pub n: Int,
    pub d: Int,
}

impl Rat {
    fn new(n: Int, d: Int) -> Rat {
        if d == Int::ONE {
            return Rat { n, d };
        }
        let g = n.gcd(&d);
        let g = if d.signum() < 0 { -&g } else { g };
        Rat { n: n.div_rem(&g).0, d: d.div_rem(&g).0 }
    }

    pub fn whole(n: &Int) -> Rat {
        Rat { n: n.clone(), d: Int::ONE }
    }

    pub fn is_whole(&self) -> bool {
        self.d == Int::ONE
    }

    /// The work of a calculation with this number.
    fn work(&self) -> u64 {
        let digits = self.n.digits().max(self.d.digits()) as u64;
        if digits <= 2 { 10 } else { 10 * digits * digits }
    }

    fn below(&self, n: &Int) -> bool {
        self.n < &self.d * n
    }

    fn above(&self, n: &Int) -> bool {
        self.n > &self.d * n
    }
}

impl Add for &Rat {
    type Output = Rat;
    fn add(self, o: &Rat) -> Rat {
        if self.d == o.d {
            return Rat::new(&self.n + &o.n, self.d.clone());
        }
        // Without the common factor of the lower parts, to keep the numbers short.
        let g = self.d.gcd(&o.d);
        let (a, b) = (self.d.div_rem(&g).0, o.d.div_rem(&g).0);
        Rat::new(&(&self.n * &b) + &(&o.n * &a), &self.d * &b)
    }
}
impl Sub for &Rat {
    type Output = Rat;
    fn sub(self, o: &Rat) -> Rat {
        self + &Rat { n: -&o.n, d: o.d.clone() }
    }
}
impl Mul for &Rat {
    type Output = Rat;
    fn mul(self, o: &Rat) -> Rat {
        if self.is_whole() && o.is_whole() {
            return Rat { n: &self.n * &o.n, d: Int::ONE };
        }
        // Common factors go first, to keep the numbers short. What is left has none.
        let (g, h) = (self.n.gcd(&o.d), o.n.gcd(&self.d));
        if self.n.is_zero() || o.n.is_zero() {
            return Rat::whole(&Int::ZERO);
        }
        Rat { n: &self.n.div_rem(&g).0 * &o.n.div_rem(&h).0, d: &self.d.div_rem(&h).0 * &o.d.div_rem(&g).0 }
    }
}
impl Div for &Rat {
    type Output = Rat;
    fn div(self, o: &Rat) -> Rat {
        self * &if o.n.signum() < 0 { Rat { n: -&o.d, d: -&o.n } } else { Rat { n: o.d.clone(), d: o.n.clone() } }
    }
}

/// A limit, and the place of the fact that it comes from.
type Limit = Option<(Int, usize)>;

/// Something with a value: a variable, or a sum of them.
struct Column {
    form: BTreeMap<Var, Int>,
    /// The same with columns instead of variables.
    parts: Vec<(usize, Int)>,
    /// Sums without a limit take no part in the calculation, and their value here means nothing.
    awake: bool,
    value: Rat,
    low: Limit,
    high: Limit,
}

/// Facts, each with how often it is used, that add up to a contradiction.
pub type Sum = Vec<(usize, Int)>;

#[derive(Default)]
pub struct Simplex {
    columns: Vec<Column>,
    /// Columns written as a sum of other columns, which have no row themselves.
    rows: BTreeMap<usize, BTreeMap<usize, Rat>>,
    known: HashMap<Vec<(Var, Int)>, usize>,
    /// Limits that were replaced, to go back to.
    trail: Vec<(usize, bool, Limit)>,
    /// The work done so far. See prove::Effort.
    pub work: u64,
}

impl Simplex {
    pub fn mark(&self) -> usize {
        self.trail.len()
    }

    pub fn back_to(&mut self, mark: usize) {
        while self.trail.len() > mark {
            let (c, high, old) = self.trail.pop().unwrap();
            let col = &mut self.columns[c];
            if high { col.high = old } else { col.low = old }
            // A sum without limits only costs time. `require` makes its row again.
            if col.low.is_none() && col.high.is_none() && !col.parts.is_empty() && self.rows.remove(&c).is_some() {
                col.awake = false;
            }
        }
    }

    /// The place of a sum. It has no common factor.
    pub fn column(&mut self, form: &BTreeMap<Var, Int>) -> usize {
        let key: Vec<_> = form.iter().map(|(v, c)| (*v, c.clone())).collect();
        if let Some(c) = self.known.get(&key) {
            return *c;
        }
        let single = key.len() == 1 && key[0].1 == Int::ONE;
        let parts = if single { Vec::new() } else { key.iter().map(|(v, by)| (self.column(&BTreeMap::from([(*v, Int::ONE)])), by.clone())).collect() };
        let c = self.columns.len();
        self.columns.push(Column { form: form.clone(), parts, awake: single, value: Rat::whole(&Int::ZERO), low: None, high: None });
        self.known.insert(key, c);
        c
    }

    pub fn form(&self, c: usize) -> &BTreeMap<Var, Int> {
        &self.columns[c].form
    }

    /// The lowest and the highest that a sum is known to be.
    pub fn limits(&self, form: &BTreeMap<Var, Int>) -> (Option<Int>, Option<Int>) {
        let Some(c) = self.known.get(&form.iter().map(|(v, c)| (*v, c.clone())).collect::<Vec<_>>()) else { return (None, None) };
        let c = &self.columns[*c];
        (c.low.as_ref().map(|l| l.0.clone()), c.high.as_ref().map(|l| l.0.clone()))
    }

    /// The sum written with the columns that have no row, and its value now.
    fn row(&self, parts: &[(usize, Int)]) -> (BTreeMap<usize, Rat>, Rat) {
        let (mut row, mut value) = (BTreeMap::new(), Rat::whole(&Int::ZERO));
        for (c, by) in parts {
            let by = Rat::whole(by);
            value = &value + &(&by * &self.columns[*c].value);
            match self.rows.get(c) {
                Some(r) => r.iter().for_each(|(k, a)| bump(&mut row, *k, &(&by * a))),
                None => bump(&mut row, *c, &by),
            }
        }
        (row, value)
    }

    /// Require column `c` to be at most `limit`, or at least when not `high`, because of fact number `why`.
    pub fn require(&mut self, c: usize, high: bool, limit: Int, why: usize) -> Option<Sum> {
        let col = &self.columns[c];
        if col.form.is_empty() {
            let wrong = if high { limit.signum() < 0 } else { limit.signum() > 0 };
            return wrong.then(|| vec![(why, Int::ONE)]);
        }
        let (own, other) = if high { (&col.high, &col.low) } else { (&col.low, &col.high) };
        if own.as_ref().is_some_and(|(n, _)| if high { *n <= limit } else { *n >= limit }) {
            return None;
        }
        if let Some((n, because)) = other {
            if if high { limit < *n } else { limit > *n } {
                return Some(vec![(why, Int::ONE), (*because, Int::ONE)]);
            }
        }
        if !col.awake {
            let (row, value) = self.row(&col.parts);
            self.work += row.values().map(Rat::work).sum::<u64>();
            self.rows.insert(c, row);
            (self.columns[c].value, self.columns[c].awake) = (value, true);
        }
        let col = &mut self.columns[c];
        let old = if high { &mut col.high } else { &mut col.low }.replace((limit.clone(), why));
        self.trail.push((c, high, old));
        let outside = if high { col.value.above(&limit) } else { col.value.below(&limit) };
        if outside && !self.rows.contains_key(&c) {
            self.move_to(c, Rat::whole(&limit));
        }
        None
    }

    fn move_to(&mut self, c: usize, value: Rat) {
        let by = &value - &self.columns[c].value;
        self.work += self.rows.len() as u64 * 5;
        for (r, row) in &self.rows {
            if let Some(a) = row.get(&c) {
                self.columns[*r].value = &self.columns[*r].value + &(a * &by);
            }
        }
        self.columns[c].value = value;
    }

    /// Find values inside all limits. Some(sum) when there are none.
    pub fn solve(&mut self, late: &dyn Fn(u64) -> bool) -> Result<Option<Sum>, ()> {
        loop {
            self.work += self.rows.len() as u64 * 2;
            if late(self.work) {
                return Err(());
            }
            // Always the first one that is outside, and the first one that can help: this cannot go round in circles.
            let wrong = self.rows.keys().find_map(|r| {
                let c = &self.columns[*r];
                match (&c.low, &c.high) {
                    (Some((n, _)), _) if c.value.below(n) => Some((*r, true, n.clone())),
                    (_, Some((n, _))) if c.value.above(n) => Some((*r, false, n.clone())),
                    _ => None,
                }
            });
            let Some((r, up, limit)) = wrong else { return Ok(None) };
            let helps = self.rows[&r].iter().find(|(c, a)| {
                let c = &self.columns[**c];
                if (a.n.signum() > 0) == up {
                    c.high.as_ref().is_none_or(|(n, _)| c.value.below(n))
                } else {
                    c.low.as_ref().is_none_or(|(n, _)| c.value.above(n))
                }
            });
            match helps.map(|(c, _)| *c) {
                Some(c) => self.swap(r, c, Rat::whole(&limit)),
                None => return Ok(Some(self.contradiction(r, up))),
            }
        }
    }

    /// Row `r` cannot reach its limit, because everything in it is at its own limit.
    fn contradiction(&self, r: usize, up: bool) -> Sum {
        let own = if up { &self.columns[r].low } else { &self.columns[r].high };
        let mut parts = vec![(own.as_ref().unwrap().1, Rat::whole(&Int::ONE))];
        for (c, a) in &self.rows[&r] {
            let c = &self.columns[*c];
            let limit = if (a.n.signum() > 0) == up { &c.high } else { &c.low };
            parts.push((limit.as_ref().unwrap().1, Rat { n: a.n.abs(), d: a.d.clone() }));
        }
        let all = parts.iter().fold(Int::ONE, |l, (_, a)| &l * &a.d.div_rem(&l.gcd(&a.d)).0);
        parts.into_iter().map(|(i, a)| (i, &a.n * &all.div_rem(&a.d).0)).collect()
    }

    /// Give `r` this value by moving `c`, and write `c` as a sum instead of `r`.
    fn swap(&mut self, r: usize, c: usize, value: Rat) {
        let mut row = self.rows.remove(&r).unwrap();
        let a = row.remove(&c).unwrap();
        let by = &(&value - &self.columns[r].value) / &a;
        self.columns[r].value = value;
        self.columns[c].value = &self.columns[c].value + &by;
        // r = a*c + rest, so c = r/a - rest/a
        let one = Rat::whole(&Int::ONE);
        let mut new: BTreeMap<usize, Rat> = row.iter().map(|(k, b)| (*k, &(&Rat::whole(&Int::ZERO) - b) / &a)).collect();
        new.insert(r, &one / &a);
        let work: u64 = new.values().map(Rat::work).sum();
        for (o, other) in self.rows.iter_mut() {
            self.work += 2;
            if let Some(b) = other.remove(&c) {
                self.work += work;
                new.iter().for_each(|(k, x)| bump(other, *k, &(&b * x)));
                self.columns[*o].value = &self.columns[*o].value + &(&b * &by);
            }
        }
        self.rows.insert(c, new);
    }

    /// The highest that this sum can be inside all limits, or None when nothing holds it back. Call it after `solve`.
    pub fn highest(&mut self, form: &BTreeMap<Var, Int>) -> Option<Rat> {
        let parts: Vec<_> = form.iter().map(|(v, by)| (self.column(&BTreeMap::from([(*v, Int::ONE)])), by.clone())).collect();
        loop {
            let (sum, value) = self.row(&parts);
            self.work += sum.values().map(Rat::work).sum::<u64>() + self.rows.len() as u64 * 5;
            // The first one that can still raise the sum, and how far it can go before something reaches its limit.
            let room = |c: &Column, up: bool| match (up, &c.high, &c.low) {
                (true, Some((n, _)), _) => Some(&Rat::whole(n) - &c.value),
                (false, _, Some((n, _))) => Some(&c.value - &Rat::whole(n)),
                _ => None,
            };
            let Some((c, up)) = sum.iter().map(|(c, a)| (*c, a.n.signum() > 0)).find(|(c, up)| room(&self.columns[*c], *up).is_none_or(|r| r.n.signum() > 0)) else {
                return Some(value);
            };
            let mut best: Option<(Rat, usize, bool)> = room(&self.columns[c], up).map(|r| (r, c, up));
            for (r, row) in &self.rows {
                let Some(a) = row.get(&c) else { continue };
                let rises = (a.n.signum() > 0) == up;
                if let Some(free) = room(&self.columns[*r], rises) {
                    let far = &free / &Rat { n: a.n.abs(), d: a.d.clone() };
                    if best.as_ref().is_none_or(|(b, i, _)| match (&far - b).n.signum() { -1 => true, 0 => r < i, _ => false }) {
                        best = Some((far, *r, rises));
                    }
                }
            }
            let (_, r, rises) = best?;
            let col = &self.columns[r];
            let limit = Rat::whole(&if rises { &col.high } else { &col.low }.as_ref().unwrap().0);
            if r == c { self.move_to(c, limit) } else { self.swap(r, c, limit) }
        }
    }

    pub fn value(&self, v: Var) -> Rat {
        self.known.get(&vec![(v, Int::ONE)]).map_or(Rat::whole(&Int::ZERO), |c| self.columns[*c].value.clone())
    }

    /// Is column `c` at most `n`, as far as is known without looking further?
    pub fn quick(&self, c: usize, n: &Int) -> Option<bool> {
        let col = &self.columns[c];
        if col.high.as_ref().is_some_and(|h| h.0 <= *n) {
            return Some(true);
        }
        if col.low.as_ref().is_some_and(|l| l.0 > *n) {
            return Some(false);
        }
        // A single variable has no parts to look at.
        if col.parts.is_empty() && !col.form.is_empty() {
            return None;
        }
        // From the limits of the separate variables.
        let end = |high: bool| col.parts.iter().try_fold(Int::ZERO, |sum, (p, by)| {
            let p = &self.columns[*p];
            let limit = if (by.signum() > 0) == high { &p.high } else { &p.low };
            limit.as_ref().map(|l| &sum + &(&l.0 * by))
        });
        if end(true).is_some_and(|h| h <= *n) {
            return Some(true);
        }
        end(false).is_some_and(|l| l > *n).then_some(false)
    }

    /// The sums that sit exactly on a limit now: they pin down the values found. First those that have only one value, then
    /// those close to zero. The limits of a type come last: a cut that depends on one of those moves away from it by one, and
    /// that can go on for 2^64 steps. Also says how many have only one value.
    pub fn tight(&self) -> (Vec<(BTreeMap<Var, Int>, Int)>, usize) {
        let on = |c: &Column, l: &Limit| l.as_ref().is_some_and(|(n, _)| c.value == Rat::whole(n));
        let one = |c: &Column| on(c, &c.low) && on(c, &c.high);
        let mut all: Vec<&Column> = (0..self.columns.len()).filter(|c| self.columns[*c].awake && !self.rows.contains_key(c)).map(|c| &self.columns[c])
            .filter(|c| on(c, &c.low) || on(c, &c.high)).collect();
        all.sort_by_cached_key(|c| (!one(c), c.value.n.abs()));
        let fixed = all.iter().filter(|c| one(c)).count();
        (all.into_iter().map(|c| (c.form.clone(), c.value.n.clone())).collect(), fixed)
    }
}

fn bump(row: &mut BTreeMap<usize, Rat>, k: usize, by: &Rat) {
    let sum = row.get(&k).map_or(by.clone(), |a| a + by);
    if sum.n.is_zero() { row.remove(&k); } else { row.insert(k, sum); }
}
