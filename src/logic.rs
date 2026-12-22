//! The questions that the condition generator asks, the prover answers and the checker checks.

use crate::bigint::Int;
use std::collections::BTreeMap;

pub type Var = usize;

/// A sum of variables times fixed numbers, plus a fixed number. No variable has the factor 0.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Lin {
    pub terms: BTreeMap<Var, Int>,
    pub k: Int,
}

impl Lin {
    pub fn num(k: Int) -> Lin {
        Lin { terms: BTreeMap::new(), k }
    }

    pub fn var(v: Var) -> Lin {
        Lin { terms: BTreeMap::from([(v, Int::ONE)]), k: Int::ZERO }
    }

    /// self + by * other
    pub fn plus(&self, by: &Int, other: &Lin) -> Lin {
        let mut out = self.clone();
        out.k = &out.k + &(by * &other.k);
        for (v, c) in &other.terms {
            let sum = &(by * c) + out.terms.get(v).unwrap_or(&Int::ZERO);
            if sum.is_zero() { out.terms.remove(v); } else { out.terms.insert(*v, sum); }
        }
        out
    }

    pub fn add(&self, o: &Lin) -> Lin {
        self.plus(&Int::ONE, o)
    }

    pub fn sub(&self, o: &Lin) -> Lin {
        self.plus(&Int::from(-1), o)
    }

    pub fn times(&self, by: &Int) -> Lin {
        Lin::num(Int::ZERO).plus(by, self)
    }

    pub fn eval(&self, model: &[Int]) -> Int {
        self.terms.iter().fold(self.k.clone(), |n, (v, c)| &n + &(c * &model[*v]))
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Formula {
    True,
    False,
    /// The sum is at most 0.
    Le(Lin),
    /// A yes/no variable.
    Bool(Var),
    Not(Box<Formula>),
    And(Vec<Formula>),
    Or(Vec<Formula>),
}
use Formula::*;

pub fn not(f: Formula) -> Formula {
    Not(Box::new(f))
}

pub fn le(a: &Lin, b: &Lin) -> Formula {
    Le(a.sub(b))
}

pub fn eq(a: &Lin, b: &Lin) -> Formula {
    And(vec![le(a, b), le(b, a)])
}

pub fn implies(a: Formula, b: Formula) -> Formula {
    Or(vec![not(a), b])
}

pub fn iff(a: Formula, b: Formula) -> Formula {
    And(vec![implies(a.clone(), b.clone()), implies(b, a)])
}

impl Formula {
    pub fn each_var(&self, out: &mut dyn FnMut(Var)) {
        match self {
            True | False => {}
            Le(e) => e.terms.keys().for_each(|v| out(*v)),
            Bool(v) => out(*v),
            Not(f) => f.each_var(out),
            And(fs) | Or(fs) => fs.iter().for_each(|f| f.each_var(out)),
        }
    }

    /// Yes/no variables are 1 or 0 in the model.
    pub fn eval(&self, model: &[Int]) -> bool {
        match self {
            True => true,
            False => false,
            Le(e) => e.eval(model).signum() <= 0,
            Bool(v) => !model[*v].is_zero(),
            Not(f) => !f.eval(model),
            And(fs) => fs.iter().all(|f| f.eval(model)),
            Or(fs) => fs.iter().any(|f| f.eval(model)),
        }
    }
}

#[derive(Clone, Debug)]
pub enum Kind {
    /// A whole number, with its lowest and highest value.
    Num(Int, Int),
    Bool,
}

/// Is `goal` true whenever the variables are in their ranges and all of `facts` are true?
#[derive(Clone, Debug)]
pub struct Condition {
    pub vars: Vec<Kind>,
    pub facts: Vec<Formula>,
    pub goal: Formula,
}

impl Condition {
    /// Do these values show that the goal does not follow?
    pub fn refuted_by(&self, model: &[Int]) -> bool {
        self.vars.len() == model.len()
            && self.vars.iter().zip(model).all(|(k, n)| match k {
                Kind::Num(lo, hi) => lo <= n && n <= hi,
                Kind::Bool => true,
            })
            && self.facts.iter().all(|f| f.eval(model))
            && !self.goal.eval(model)
    }
}
