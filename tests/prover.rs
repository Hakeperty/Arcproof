//! The prover against trying every value, and the checker against damaged proofs.

use arcproof::bigint::Int;
use arcproof::kernel::{check, Proof};
use arcproof::logic::{Condition, Formula, Kind, Lin};
use arcproof::prove::{prove, Answer, Effort};
use std::time::Duration;

/// Small and always the same: a failure can be repeated from its number.
struct Dice(u64);
impl Dice {
    fn roll(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) % n
    }
    fn between(&mut self, a: i128, b: i128) -> i128 {
        a + self.roll((b - a + 1) as u64) as i128
    }
}

fn formula(d: &mut Dice, nums: usize, bools: usize, depth: u32) -> Formula {
    match d.roll(if depth == 0 { 5 } else { 9 }) {
        0 if bools > 0 => Formula::Bool(nums + d.roll(bools as u64) as usize),
        5 => Formula::Not(Box::new(formula(d, nums, bools, depth - 1))),
        6 | 7 => Formula::And((0..d.roll(4)).map(|_| formula(d, nums, bools, depth - 1)).collect()),
        8 => Formula::Or((0..d.roll(4)).map(|_| formula(d, nums, bools, depth - 1)).collect()),
        _ => {
            let mut e = Lin::num(Int::from(d.between(-9, 9)));
            for v in 0..nums {
                if d.roll(2) == 0 {
                    e = e.plus(&Int::from(d.between(-5, 5)), &Lin::var(v));
                }
            }
            if d.roll(3) == 0 {
                let back = Lin::num(Int::ZERO).sub(&e);
                Formula::And(vec![Formula::Le(e), Formula::Le(back)])
            } else {
                Formula::Le(e)
            }
        }
    }
}

fn condition(d: &mut Dice) -> Condition {
    let (nums, bools) = (1 + d.roll(3) as usize, d.roll(3) as usize);
    let mut vars: Vec<Kind> = (0..nums).map(|_| {
        let lo = d.between(-6, 3);
        Kind::Num(Int::from(lo), Int::from(lo + d.between(0, 7)))
    }).collect();
    vars.extend((0..bools).map(|_| Kind::Bool));
    let facts = (0..d.roll(4)).map(|_| formula(d, nums, bools, 2)).collect();
    Condition { vars, facts, goal: formula(d, nums, bools, 3) }
}

/// Is there a value for each variable that shows the condition to be wrong?
fn try_all(c: &Condition, model: &mut Vec<Int>) -> bool {
    let (lo, hi) = match c.vars.get(model.len()) {
        None => return c.refuted_by(model),
        Some(Kind::Bool) => (Int::ZERO, Int::ONE),
        Some(Kind::Num(lo, hi)) => (lo.clone(), hi.clone()),
    };
    let mut n = lo;
    while n <= hi {
        model.push(n.clone());
        if try_all(c, model) {
            return true;
        }
        model.pop();
        n = &n + &Int::ONE;
    }
    false
}

fn places(p: &mut Proof, out: &mut Vec<*mut usize>) {
    match p {
        Proof::Absurd(i) => out.push(i),
        Proof::Clash(i, j) => out.extend([i as *mut _, j as *mut _]),
        Proof::Sum(s) => s.iter_mut().for_each(|p| out.push(&mut p.0)),
        Proof::Split(i, ps) => { out.push(i); ps.iter_mut().for_each(|p| places(p, out)) }
        Proof::Case(_, b) => { places(&mut b.0, out); places(&mut b.1, out) }
    }
}

#[test]
fn every_answer_is_right() {
    let (mut proven, mut wrong, mut damaged) = (0, 0, 0);
    for seed in 1..=60_000u64 {
        let mut d = Dice(seed.wrapping_mul(0x9E3779B97F4A7C15));
        let c = condition(&mut d);
        let really_wrong = try_all(&c, &mut Vec::new());
        match prove(&c, &mut Effort::new(1_500_000_000, Duration::from_secs(20))) {
            Answer::Proven(p) => {
                assert!(!really_wrong, "seed {seed}: proved something wrong: {c:?}");
                check(&c, &p).unwrap_or_else(|e| panic!("seed {seed}: the checker refused: {e}\n{c:?}\n{p:?}"));
                proven += 1;
            }
            Answer::Wrong(m) => {
                assert!(c.refuted_by(&m), "seed {seed}: these values do not show it: {m:?}\n{c:?}");
                wrong += 1;
                // Any proof of something wrong has to be refused: take one that belongs to another question.
                let other = condition(&mut d);
                if let Answer::Proven(p) = prove(&other, &mut Effort::new(1_500_000_000, Duration::from_secs(20))) {
                    assert!(check(&c, &p).is_err(), "seed {seed}: accepted a proof of something wrong");
                    damaged += 1;
                }
            }
            Answer::GaveUp => panic!("seed {seed}: gave up on {c:?}"),
        }
    }
    println!("{proven} proven, {wrong} wrong, {damaged} proofs of other questions refused");
    assert!(proven > 5000 && wrong > 5000 && damaged > 5000);
}

fn swap_sides(p: &Proof, d: &mut Dice) -> Proof {
    let mut p = p.clone();
    let mut all = Vec::new();
    places(&mut p, &mut all);
    if !all.is_empty() {
        let i = d.roll(all.len() as u64) as usize;
        // The pointers are to different numbers inside `p`, which lives until the end of this function.
        unsafe { *all[i] = d.roll(12) as usize };
    }
    p
}

/// A damaged proof of a wrong condition must not get through, whatever was changed. Take a proof of a true condition, make
/// the condition wrong by taking away one fact, and damage the proof at random.
#[test]
fn damaged_proofs_never_prove_something_wrong() {
    let mut tried = 0;
    for seed in 1..=20_000u64 {
        let mut d = Dice(seed.wrapping_mul(0xD1342543DE82EF95));
        let mut c = condition(&mut d);
        if c.facts.is_empty() {
            continue;
        }
        let Answer::Proven(p) = prove(&c, &mut Effort::new(1_500_000_000, Duration::from_secs(20))) else { continue };
        c.facts.remove(d.roll(c.facts.len() as u64) as usize);
        if !try_all(&c, &mut Vec::new()) {
            continue;
        }
        assert!(check(&c, &p).is_err());
        for _ in 0..20 {
            assert!(check(&c, &swap_sides(&p, &mut d)).is_err(), "seed {seed}");
            tried += 1;
        }
    }
    println!("{tried} damaged proofs refused");
    assert!(tried > 5000);
}

/// Questions that go wrong when fractions are treated as whole numbers, over the full range of 64 bits.
#[test]
fn whole_numbers_over_the_full_range() {
    let range = || Kind::Num(Int::from(i64::MIN as i128), Int::from(i64::MAX as i128));
    let bit = || Kind::Num(Int::ZERO, Int::ONE);
    let sum = |parts: &[(usize, i128)], k: i128| parts.iter().fold(Lin::num(Int::from(k)), |e, (v, c)| e.plus(&Int::from(*c), &Lin::var(*v)));
    let equal = |e: Lin| Formula::And(vec![Formula::Le(e.clone()), Formula::Le(Lin::num(Int::ZERO).sub(&e))]);
    let cases = [
        // 2a + r = 2b + s, with r and s 0 or 1: then r = s.
        Condition { vars: vec![range(), range(), bit(), bit()], facts: vec![equal(sum(&[(0, 2), (2, 1), (1, -2), (3, -1)], 0))], goal: equal(sum(&[(2, 1), (3, -1)], 0)) },
        // 6a + 10b + 15c = 1 has whole answers.
        Condition { vars: vec![range(), range(), range()], facts: vec![equal(sum(&[(0, 6), (1, 10), (2, 15)], -1))], goal: Formula::False },
        // x = 3a + 1 and x = 6b + 5: impossible.
        Condition { vars: vec![range(), range(), range()], facts: vec![equal(sum(&[(0, 1), (1, -3)], -1)), equal(sum(&[(0, 1), (2, -6)], -5))], goal: Formula::False },
        // 3x + 5y strictly between 7k and 7k + 1.
        Condition { vars: vec![range(), range(), range()], facts: vec![Formula::Le(sum(&[(0, 3), (1, 5), (2, -7)], -1)), Formula::Le(sum(&[(0, -3), (1, -5), (2, 7)], 1))], goal: Formula::False },
        // 4x - 4y between 1 and 3, in two steps through z = x - y.
        Condition { vars: vec![range(), range(), range()], facts: vec![equal(sum(&[(2, 1), (0, -4), (1, 4)], 0)), Formula::Le(sum(&[(2, -1)], 1)), Formula::Le(sum(&[(2, 1)], -3))], goal: Formula::False },
    ];
    for (i, (c, holds)) in cases.iter().zip([true, false, true, false, true]).enumerate() {
        match prove(c, &mut Effort::new(1_500_000_000, Duration::from_secs(5))) {
            Answer::Proven(p) => { assert!(holds, "case {i}"); check(c, &p).unwrap(); }
            Answer::Wrong(m) => { assert!(!holds && c.refuted_by(&m), "case {i}: {m:?}"); }
            Answer::GaveUp => panic!("case {i}: gave up"),
        }
    }
}
