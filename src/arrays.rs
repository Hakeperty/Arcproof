//! What is true of arrays and of `forall`, whatever the program does. Trusted.
//!
//! The conditions know only numbers and yes/no values. So each element that is read is a variable, and each `forall` is a
//! yes/no variable. This file says what those variables have to do with each other: `Known` starts with a condition and can
//! only add facts that hold by definition. Which of them are added is chosen in instances.rs, and any choice is right.
//!
//! An array is a function from every whole number to a value, so that `a[i]` always is something. That i is inside the array is
//! asked in vcgen.rs, for the program and for its contracts.

use crate::ast::Flat;
use crate::bigint::Int;
use crate::logic::{eq, iff, le, not, Condition, Formula, Kind, Lin, Var};
use crate::vcgen::{bounds, divide_fixed, Val};
use std::sync::Arc;

pub type Id = usize;

#[derive(Clone, Debug)]
pub enum Array {
    /// Nothing is known about it by itself: an input, what a call gave, or what a loop has made of it.
    Any,
    /// Another array with one element changed.
    Put(Id, Lin, Val),
    /// The same value everywhere.
    Fill(Val),
    /// These values. Anywhere else it is the first of them.
    List(Arc<Vec<Val>>),
    /// The first when this yes/no variable is true, or else the second.
    Either(Var, Id, Id),
}

/// `var` is the element of the array at this place.
#[derive(Clone, Debug)]
pub struct Read {
    pub array: Id,
    pub at: Lin,
    pub var: Var,
}

/// `yes` is true exactly when `test` is true for every value of the names in their ranges, the end not included. The range of
/// a later name can have earlier names in it. `parts` are what depends on a name in those and in `test`, and is no sum. Each
/// of them can have earlier ones in it.
#[derive(Clone, Debug)]
pub struct Forall {
    pub yes: Var,
    pub names: Vec<Var>,
    pub ranges: Vec<(Lin, Lin)>,
    pub test: Formula,
    pub parts: Vec<Part>,
}

#[derive(Clone, Debug)]
pub enum Part {
    Read(Read),
    /// `quotient` is `of` divided by this number, and `rest` is what is left.
    Division { of: Lin, by: Int, quotient: Var, rest: Var },
}

/// A division by a fixed number: what is divided, by what, the quotient and the rest, and what is true of them.
pub type Division = (Lin, Int, Lin, Lin, Vec<Formula>);

#[derive(Clone, Default, Debug)]
pub struct Arrays {
    pub all: Vec<(Flat, Array)>,
    /// For each array the lowest and highest value that an element can have, whatever the path. Of yes/no arrays it says nothing.
    pub ranges: Vec<(Int, Int)>,
    pub reads: Vec<Read>,
    pub foralls: Vec<Forall>,
    pub divisions: Vec<Division>,
}

fn same(a: &Val, b: &Val) -> Formula {
    match (a, b) {
        (Val::Num(a), Val::Num(b)) => eq(a, b),
        (Val::Bool(a), Val::Bool(b)) => iff(a.clone(), b.clone()),
        _ => unreachable!("the elements of an array have one type"),
    }
}

fn when(a: Formula, b: Formula) -> Formula {
    Formula::Or(vec![not(a), b])
}

/// The sum with other sums in the place of some variables, all at once.
pub fn put_in(e: &Lin, with: &[(Var, Val)]) -> Lin {
    e.terms.iter().fold(Lin::num(e.k.clone()), |sum, (v, c)| match with.iter().find(|w| w.0 == *v) {
        Some((_, Val::Num(n))) => sum.plus(c, n),
        _ => sum.plus(c, &Lin::var(*v)),
    })
}

pub fn put_in_all(f: &Formula, with: &[(Var, Val)]) -> Formula {
    let of = |f: &Formula| put_in_all(f, with);
    match f {
        Formula::Le(e) => Formula::Le(put_in(e, with)),
        Formula::Bool(v) => match with.iter().find(|w| w.0 == *v) {
            Some((_, Val::Bool(b))) => b.clone(),
            _ => f.clone(),
        },
        Formula::Not(f) => not(of(f)),
        Formula::And(fs) => Formula::And(fs.iter().map(of).collect()),
        Formula::Or(fs) => Formula::Or(fs.iter().map(of).collect()),
        Formula::True | Formula::False => f.clone(),
    }
}

impl Arrays {
    /// The range of the elements comes from their type and from the values themselves. A value can be outside the type: in a
    /// contract numbers have no size, and that a value in the program fits is only known on the path that calculates it. What is
    /// said here holds on every path, so taking the type for granted would make something false out of what is only large.
    pub fn make(&mut self, vars: &[Kind], of: Flat, a: Array) -> Id {
        let mut all: Vec<(Int, Int)> = if let Flat::Num(..) = of { vec![of.ty().range()] } else { Vec::new() };
        let mut also = |v: &Val| if let Val::Num(n) = v { all.push(bounds(vars, n)) };
        match &a {
            Array::Any => {}
            Array::Fill(v) => also(v),
            Array::List(values) => values.iter().for_each(also),
            Array::Put(before, _, v) => { also(v); all.push(self.ranges[*before].clone()) }
            Array::Either(_, a, b) => all.extend([a, b].map(|x| self.ranges[*x].clone())),
        }
        let (lo, hi) = all.into_iter().reduce(|x, y| (x.0.min(y.0), x.1.max(y.1))).unwrap_or((Int::ZERO, Int::ZERO));
        self.all.push((of, a));
        self.ranges.push((lo, hi));
        self.all.len() - 1
    }

    pub fn variable(&self, vars: &mut Vec<Kind>, array: Id) -> Var {
        vars.push(match self.all[array].0 {
            Flat::Bool => Kind::Bool,
            _ => { let (lo, hi) = self.ranges[array].clone(); Kind::Num(lo, hi) }
        });
        vars.len() - 1
    }

    pub fn value(&self, array: Id, var: Var) -> Val {
        if self.all[array].0 == Flat::Bool { Val::Bool(Formula::Bool(var)) } else { Val::Num(Lin::var(var)) }
    }

    /// The element at this place. The same place in the same array always gives the same variable. Goes past changes at
    /// places that certainly are others.
    pub fn read(&mut self, vars: &mut Vec<Kind>, array: Id, at: &Lin) -> Val {
        let mut array = array;
        loop {
            match &self.all[array].1 {
                Array::Put(before, i, v) => {
                    let apart = i.sub(at);
                    if !apart.terms.is_empty() {
                        break;
                    }
                    if apart.k.is_zero() {
                        return v.clone();
                    }
                    array = *before;
                }
                Array::Fill(v) => return v.clone(),
                Array::List(all) if at.terms.is_empty() => {
                    let i = at.k.to_string().parse::<usize>().ok().filter(|i| *i < all.len());
                    return all[i.unwrap_or(0)].clone();
                }
                _ => break,
            }
        }
        if let Some(r) = self.reads.iter().find(|r| r.array == array && r.at == *at) {
            return self.value(array, r.var);
        }
        let var = self.variable(vars, array);
        self.reads.push(Read { array, at: at.clone(), var });
        self.value(array, var)
    }
}

pub struct Known {
    c: Condition,
    arrays: Arrays,
}

impl Known {
    pub fn new(c: &Condition, arrays: &Arrays) -> Known {
        Known { c: c.clone(), arrays: arrays.clone() }
    }

    pub fn condition(&self) -> &Condition {
        &self.c
    }

    pub fn arrays(&self) -> &Arrays {
        &self.arrays
    }

    fn add(&mut self, f: Formula) -> bool {
        let new = !self.c.facts.contains(&f);
        if new {
            self.c.facts.push(f);
        }
        new
    }

    fn read(&mut self, array: Id, at: &Lin) -> Val {
        self.arrays.read(&mut self.c.vars, array, at)
    }

    /// The same division always gets the same quotient and rest.
    fn divide(&mut self, x: &Lin, by: &Int) -> (Lin, Lin) {
        let (q, r, facts) = match self.arrays.divisions.iter().find(|d| d.0 == *x && d.1 == *by) {
            Some(d) => (d.2.clone(), d.3.clone(), d.4.clone()),
            None => {
                let mut facts = Vec::new();
                let (q, r) = divide_fixed(&mut self.c.vars, &mut facts, x, by);
                self.arrays.divisions.push((x.clone(), by.clone(), q.clone(), r.clone(), facts.clone()));
                (q, r, facts)
            }
        };
        facts.into_iter().for_each(|f| { self.add(f); });
        (q, r)
    }

    /// Two reads of one array: at the same place they give the same.
    pub fn same_place(&mut self, a: usize, b: usize) -> bool {
        let (a, b) = (self.arrays.reads[a].clone(), self.arrays.reads[b].clone());
        a.array == b.array && self.add(when(eq(&a.at, &b.at), same(&self.arrays.value(a.array, a.var), &self.arrays.value(b.array, b.var))))
    }

    /// What this read gives, from how its array was made. For a list: at this one of its places.
    pub fn made(&mut self, read: usize, place: usize) -> bool {
        let r = self.arrays.reads[read].clone();
        let value = self.arrays.value(r.array, r.var);
        match self.arrays.all[r.array].1.clone() {
            Array::Any => false,
            Array::Put(before, i, v) => {
                let here = eq(&r.at, &i);
                let other = self.read(before, &r.at);
                self.add(when(here.clone(), same(&value, &v))) | self.add(Formula::Or(vec![here, same(&value, &other)]))
            }
            Array::Fill(v) => self.add(same(&value, &v)),
            Array::List(all) => match all.get(place) {
                Some(v) => self.add(when(eq(&r.at, &Lin::num(Int::from(place as i128))), same(&value, v))),
                None => false,
            },
            Array::Either(first, a, b) => {
                let (x, y) = (self.read(a, &r.at), self.read(b, &r.at));
                self.add(when(Formula::Bool(first), same(&value, &x))) | self.add(Formula::Or(vec![Formula::Bool(first), same(&value, &y)]))
            }
        }
    }

    /// The names are in their ranges, and the test, both for these values of the names.
    fn at(&mut self, f: &Forall, places: &[Lin]) -> (Formula, Formula) {
        assert_eq!(places.len(), f.names.len(), "every name gets a value");
        let mut with: Vec<(Var, Val)> = f.names.iter().copied().zip(places.iter().map(|p| Val::Num(p.clone()))).collect();
        for part in &f.parts {
            match part {
                Part::Read(r) => {
                    let v = self.read(r.array, &put_in(&r.at, &with));
                    with.push((r.var, v));
                }
                Part::Division { of, by, quotient, rest } => {
                    let (q, r) = self.divide(&put_in(of, &with), by);
                    with.extend([(*quotient, Val::Num(q)), (*rest, Val::Num(r))]);
                }
            }
        }
        let inside = f.ranges.iter().zip(places).flat_map(|((lo, hi), p)| {
            [le(&put_in(lo, &with), p), le(&p.add(&Lin::num(Int::ONE)), &put_in(hi, &with))]
        }).collect();
        (Formula::And(inside), put_in_all(&f.test, &with))
    }

    /// When a `forall` is true, its test is true for these values, if they are in the ranges.
    pub fn instance(&mut self, forall: usize, places: &[Lin]) -> bool {
        let f = self.arrays.foralls[forall].clone();
        let (inside, test) = self.at(&f, places);
        self.add(Formula::Or(vec![not(Formula::Bool(f.yes)), not(inside), test]))
    }

    /// When a `forall` is false, there are values in the ranges for which its test is false. Here they get names.
    pub fn witness(&mut self, forall: usize) {
        let f = self.arrays.foralls[forall].clone();
        let places: Vec<Lin> = f.names.iter().map(|v| {
            self.c.vars.push(self.c.vars[*v].clone());
            Lin::var(self.c.vars.len() - 1)
        }).collect();
        let (inside, test) = self.at(&f, &places);
        self.add(Formula::Or(vec![Formula::Bool(f.yes), Formula::And(vec![inside, not(test)])]));
    }
}
