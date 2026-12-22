//! The checker. Trusted, so it is short and does not use the prover.
//!
//! It starts with a list of facts: each variable's range, the facts of the condition, and the opposite of its goal. A proof
//! shows that they cannot all be true. An "and" goes on the list as its parts, one after the other, so the list only
//! holds comparisons, yes/no variables, `False`, and "or"s.

use crate::bigint::Int;
use crate::logic::{Condition, Formula, Kind, Lin, Var};

/// Numbers in a proof are places on the list of facts.
#[derive(Clone, Debug, PartialEq)]
pub enum Proof {
    /// This fact is `False`.
    Absurd(usize),
    /// These two facts are a yes/no variable and its opposite.
    Clash(usize, usize),
    /// These comparisons, each times a number that is not negative, add up to "a number above 0 is at most 0".
    Sum(Vec<(usize, Int)>),
    /// This fact is an "or". Each of its parts, added to the list, has a proof.
    Split(usize, Vec<Proof>),
    /// Either this is true, or its opposite is. With each of them added to the list, there is a proof.
    Case(Formula, Box<(Proof, Proof)>),
}

enum Fact<'a> {
    False,
    Le(Lin),
    Bool(Var, bool),
    /// The parts, each with whether it is taken as it is or as its opposite.
    Or(&'a [Formula], bool),
}

/// Whole numbers let "2x + 4y <= 7" be read as "x + 2y <= 3".
fn tighten(e: Lin) -> Lin {
    let g = e.terms.values().fold(Int::ZERO, |g, c| g.gcd(c));
    if g <= Int::ONE {
        return e;
    }
    Lin { terms: e.terms.iter().map(|(v, c)| (*v, c.div_floor(&g))).collect(), k: e.k.div_ceil(&g) }
}

/// The sum is at least 1, written as "at most 0".
fn opposite(e: &Lin) -> Lin {
    Lin::num(Int::ONE).sub(e)
}

fn add<'a>(facts: &mut Vec<Fact<'a>>, f: &'a Formula, yes: bool) {
    match (f, yes) {
        (Formula::True, true) | (Formula::False, false) => {}
        (Formula::True, false) | (Formula::False, true) => facts.push(Fact::False),
        (Formula::Le(e), true) => facts.push(Fact::Le(tighten(e.clone()))),
        (Formula::Le(e), false) => facts.push(Fact::Le(tighten(opposite(e)))),
        (Formula::Bool(v), _) => facts.push(Fact::Bool(*v, yes)),
        (Formula::Not(g), _) => add(facts, g, !yes),
        (Formula::And(fs), true) | (Formula::Or(fs), false) => fs.iter().for_each(|g| add(facts, g, yes)),
        (Formula::And(fs), false) | (Formula::Or(fs), true) => facts.push(Fact::Or(fs, yes)),
    }
}

fn refute<'a>(facts: &mut Vec<Fact<'a>>, proof: &'a Proof) -> Result<(), String> {
    let get = |i: usize| facts.get(i).ok_or(format!("there is no fact {i}"));
    match proof {
        Proof::Absurd(i) => match get(*i)? {
            Fact::False => Ok(()),
            _ => Err(format!("fact {i} is not False")),
        },
        Proof::Clash(i, j) => match (get(*i)?, get(*j)?) {
            (Fact::Bool(a, x), Fact::Bool(b, y)) if a == b && x != y => Ok(()),
            _ => Err(format!("facts {i} and {j} are not opposites")),
        },
        Proof::Sum(parts) => {
            let mut sum = Lin::num(Int::ZERO);
            for (i, by) in parts {
                let Fact::Le(e) = get(*i)? else { return Err(format!("fact {i} is not a comparison")) };
                if by.signum() < 0 {
                    return Err(format!("fact {i} is used a negative number of times"));
                }
                sum = sum.plus(by, e);
            }
            if sum.terms.is_empty() && sum.k.signum() > 0 { Ok(()) } else { Err("the sum is not a contradiction".into()) }
        }
        Proof::Split(i, proofs) => {
            let Fact::Or(parts, yes) = get(*i)? else { return Err(format!("fact {i} is not an or")) };
            let (parts, yes) = (*parts, *yes);
            if parts.len() != proofs.len() {
                return Err(format!("fact {i} has {} parts and {} proofs", parts.len(), proofs.len()));
            }
            let before = facts.len();
            for (part, p) in parts.iter().zip(proofs) {
                add(facts, part, yes);
                refute(facts, p)?;
                facts.truncate(before);
            }
            Ok(())
        }
        Proof::Case(f, both) => {
            let before = facts.len();
            for (yes, p) in [(true, &both.0), (false, &both.1)] {
                add(facts, f, yes);
                refute(facts, p)?;
                facts.truncate(before);
            }
            Ok(())
        }
    }
}

/// Does the proof show that the condition holds?
pub fn check(c: &Condition, proof: &Proof) -> Result<(), String> {
    let mut facts = Vec::new();
    for (v, kind) in c.vars.iter().enumerate() {
        if let Kind::Num(lo, hi) = kind {
            // From a variable without any value everything would follow. That is never what was meant.
            if lo > hi {
                return Err(format!("variable {v} has no possible value"));
            }
            facts.push(Fact::Le(Lin::num(lo.clone()).sub(&Lin::var(v))));
            facts.push(Fact::Le(Lin::var(v).sub(&Lin::num(hi.clone()))));
        }
    }
    c.facts.iter().for_each(|f| add(&mut facts, f, true));
    add(&mut facts, &c.goal, false);
    refute(&mut facts, proof)
}
