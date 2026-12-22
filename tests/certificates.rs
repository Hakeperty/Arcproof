//! Damaged certificates and exact numbers. An accepted certificate has to belong to a true condition, which is found
//! out by trying every value with arithmetic of this file's own. ARCPROOF_CERTIFICATES sets how many conditions.

use arcproof::bigint::Int;
use arcproof::kernel::{check, Proof};
use arcproof::logic::{Condition, Formula, Kind, Lin};
use arcproof::prove::{prove, Answer, Effort};
use std::collections::BTreeMap;
use std::time::Duration;

struct Dice(u64);
impl Dice {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.0;
        z = (z ^ z >> 30).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ z >> 27).wrapping_mul(0x94D049BB133111EB);
        z ^ z >> 31
    }
    fn roll(&mut self, n: usize) -> usize { (self.next() % n as u64) as usize }
    fn between(&mut self, a: i64, b: i64) -> i64 { a + self.roll((b - a + 1) as usize) as i64 }
}

/// A formula with small numbers. Its large twin says the same with every comparison multiplied.
#[derive(Clone, Debug)]
enum G { Yes, No, Le(Vec<i64>, i64), Bool(usize), Not(Box<G>), And(Vec<G>), Or(Vec<G>) }

fn truth(g: &G, m: &[i64]) -> bool {
    match g {
        G::Yes => true,
        G::No => false,
        G::Le(c, k) => c.iter().zip(m).map(|(c, x)| c * x).sum::<i64>() + k <= 0,
        G::Bool(v) => m[*v] == 1,
        G::Not(g) => !truth(g, m),
        G::And(gs) => gs.iter().all(|g| truth(g, m)),
        G::Or(gs) => gs.iter().any(|g| truth(g, m)),
    }
}

/// e <= 0 is the same as s*e - t <= 0 for whole e and 0 <= t < s. With s near 2^127 this leaves i128.
fn large(g: &G, d: &mut Dice, big: bool) -> Formula {
    match g {
        G::Yes => Formula::True,
        G::No => Formula::False,
        G::Le(c, k) => {
            let (s, t) = if big && d.roll(2) == 0 {
                let two = |n: u32| (0..n).fold(Int::ONE, |a, _| &a + &a);
                let bits = [1, 31, 32, 63, 64, 95, 96, 120, 124, 126, 127, 128, 160][d.roll(13)];
                let s = &two(bits) + &Int::from(d.between(-1, 1) as i128);
                let t = if d.roll(2) == 0 { &s - &Int::ONE } else { Int::from(d.roll(2) as i128 * (bits > 1) as i128) };
                if s.signum() > 0 && t < s { (s, t) } else { (Int::ONE, Int::ZERO) }
            } else {
                let s = 1 + d.roll(4) as i128;
                (Int::from(s), Int::from(d.roll(s as usize) as i128))
            };
            let terms: BTreeMap<usize, Int> = c.iter().enumerate().filter(|(_, c)| **c != 0).map(|(v, c)| (v, &Int::from(*c as i128) * &s)).collect();
            Formula::Le(Lin { terms, k: &(&Int::from(*k as i128) * &s) - &t })
        }
        G::Bool(v) => Formula::Bool(*v),
        G::Not(g) => Formula::Not(Box::new(large(g, d, big))),
        G::And(gs) => Formula::And(gs.iter().map(|g| large(g, d, big)).collect()),
        G::Or(gs) => Formula::Or(gs.iter().map(|g| large(g, d, big)).collect()),
    }
}

fn formula(d: &mut Dice, nums: usize, bools: usize, depth: u32) -> G {
    match d.roll(if depth == 0 { 6 } else { 11 }) {
        0 | 2 if bools > 0 => G::Bool(nums + d.roll(bools)),
        3 | 4 if bools > 2 => G::Bool(nums + d.roll(bools)),
        1 if d.roll(8) == 0 => if d.roll(2) == 0 { G::Yes } else { G::No },
        6 | 7 => G::Not(Box::new(formula(d, nums, bools, depth - 1))),
        8 => { let n = d.roll(4); G::And((0..n).map(|_| formula(d, nums, bools, depth - 1)).collect()) }
        9 | 10 => { let n = d.roll(4); G::Or((0..n).map(|_| formula(d, nums, bools, depth - 1)).collect()) }
        _ => {
            let g = d.between(1, 3);
            G::Le((0..nums).map(|_| if d.roll(3) == 0 { 0 } else { g * d.between(-4, 4) }).collect(), d.between(-9, 9))
        }
    }
}

struct Case { ranges: Vec<(i64, i64)>, bools: usize, facts: Vec<G>, goal: G }

fn true_everywhere(c: &Case) -> bool {
    let mut all: Vec<Vec<i64>> = vec![vec![]];
    for (lo, hi) in c.ranges.iter().copied().chain((0..c.bools).map(|_| (0, 1))) {
        all = all.into_iter().flat_map(|m| (lo..=hi).map(move |n| { let mut m = m.clone(); m.push(n); m })).collect();
    }
    all.iter().all(|m| !c.facts.iter().all(|f| truth(f, m)) || truth(&c.goal, m))
}

fn condition(c: &Case, d: &mut Dice, big: bool) -> Condition {
    let mut vars: Vec<Kind> = c.ranges.iter().map(|(a, b)| Kind::Num(Int::from(*a as i128), Int::from(*b as i128))).collect();
    vars.extend((0..c.bools).map(|_| Kind::Bool));
    Condition { vars, facts: c.facts.iter().map(|f| large(f, d, big)).collect(), goal: large(&c.goal, d, big) }
}

fn parts<'a>(p: &'a mut Proof, out: &mut Vec<*mut Proof>) {
    out.push(p);
    match p {
        Proof::Split(_, ps) => ps.iter_mut().for_each(|p| parts(p, out)),
        Proof::Case(_, b) => { parts(&mut b.0, out); parts(&mut b.1, out) }
        _ => {}
    }
}

/// The part of a proof at a place, by walking there again: no unsafe code needed.
fn part_at<'a>(p: &'a mut Proof, at: &mut usize) -> Option<&'a mut Proof> {
    if *at == 0 { return Some(p); }
    *at -= 1;
    match p {
        Proof::Split(_, ps) => ps.iter_mut().find_map(|p| part_at(p, at)),
        Proof::Case(_, b) => { let (x, y) = &mut **b; part_at(x, at).or_else(|| part_at(y, at)) }
        _ => None,
    }
}

fn damage(p: &Proof, d: &mut Dice, nums: usize, bools: usize) -> Proof {
    let mut p = p.clone();
    let mut all = Vec::new();
    parts(&mut p, &mut all);
    let (mut a, mut b) = (d.roll(all.len()), d.roll(all.len()));
    let other = part_at(&mut p, &mut b).unwrap().clone();
    let small = formula(d, nums, bools, 1);
    let new = large(&small, d, false);
    let it = part_at(&mut p, &mut a).unwrap();
    let near = |i: usize, d: &mut Dice| (i as i64 + d.between(-3, 3)).max(0) as usize;
    match d.roll(10) {
        0 => { *it = other; return p }
        1 => { let inner = it.clone(); *it = Proof::Case(new, Box::new(if d.roll(2) == 0 { (inner, other) } else { (other, inner) })); return p }
        2 => { let i = d.roll(12); *it = Proof::Split(i, vec![]); return p }
        3 => { let i = d.roll(12); *it = if d.roll(2) == 0 { Proof::Absurd(i) } else { Proof::Clash(i, d.roll(12)) }; return p }
        _ => {}
    }
    match it {
        Proof::Absurd(i) => *i = near(*i, d),
        Proof::Clash(i, j) => if d.roll(2) == 0 { *i = near(*i, d) } else { *j = *i },
        Proof::Sum(s) => {
            if s.is_empty() { return p; }
            let (i, j) = (d.roll(s.len()), d.roll(s.len()));
            match d.roll(6) {
                0 => { let x = s[i].1.clone(); s[i].1 = std::mem::replace(&mut s[j].1, x) }
                1 => { s.remove(i); }
                2 => { let x = s[i].clone(); s.push(x) }
                3 => s[i].1 = -&s[i].1,
                4 => s[i].0 = near(s[i].0, d),
                _ => s[i].1 = &s[i].1 + &Int::from(d.between(-1, 1) as i128),
            }
        }
        Proof::Split(i, ps) => match d.roll(4) {
            0 => { ps.pop(); }
            1 => { if let Some(x) = ps.first().cloned() { ps.push(x) } }
            2 => ps.reverse(),
            _ => *i = near(*i, d),
        },
        Proof::Case(f, b) => match d.roll(4) {
            0 => std::mem::swap(&mut b.0, &mut b.1),
            1 => *f = Formula::Not(Box::new(f.clone())),
            2 => *f = new,
            _ => if let Formula::Le(e) = f {
                let v = d.roll(nums);
                *e = e.plus(&Int::from(d.between(-1, 1) as i128), &Lin::var(v));
                e.k = &e.k + &Int::from(d.between(-1, 1) as i128);
            },
        },
    }
    p
}

#[test]
fn an_accepted_certificate_belongs_to_something_true() {
    let count = std::env::var("ARCPROOF_CERTIFICATES").map_or(20_000u64, |n| n.parse().unwrap());
    let threads = std::env::var("ARCPROOF_THREADS").map_or(4u64, |n| n.parse().unwrap());
    let sums = std::thread::scope(|s| {
        let all: Vec<_> = (0..threads).map(|t| s.spawn(move || {
            let mut n = [0usize; 6];
            let mut pool: Vec<Proof> = Vec::new();
            for seed in (1..=count).filter(|s| s % threads == t) {
                let mut d = Dice(seed.wrapping_mul(0xA24BAED4963EE407));
                let (nums, bools) = if d.roll(3) == 0 { (1, 3 + d.roll(2)) } else { (1 + d.roll(3), d.roll(3)) };
                let ranges = (0..nums).map(|_| { let a = d.between(-6, 3); (a, a + d.between(0, 7)) }).collect();
                let facts = (0..d.roll(4)).map(|_| formula(&mut d, nums, bools, 2)).collect();
                let case = Case { ranges, bools, facts, goal: formula(&mut d, nums, bools, 3) };
                let c = condition(&case, &mut d, seed % 2 == 0);
                let is = true_everywhere(&case);
                n[if is { 0 } else { 1 }] += 1;
                match prove(&c, &mut Effort::new(1_500_000_000, Duration::from_secs(10))) {
                    Answer::Proven(p) => {
                        assert!(is, "seed {seed}: proved something wrong\n{c:?}\n{p:?}");
                        check(&c, &p).unwrap_or_else(|e| panic!("seed {seed}: a right proof is refused: {e}\n{c:?}\n{p:?}"));
                        // The same proof, damaged, for a condition that is a little different.
                        for _ in 0..20 {
                            let mut near = Case { ranges: case.ranges.clone(), bools, facts: case.facts.clone(), goal: case.goal.clone() };
                            match d.roll(4) {
                                0 => { near.facts.pop(); }
                                1 => { let v = d.roll(nums); near.ranges[v].0 -= 1; }
                                2 => near.goal = G::Not(Box::new(near.goal)),
                                _ => near.goal = formula(&mut d, nums, bools, 1),
                            }
                            let (near_is, near_c) = (true_everywhere(&near), condition(&near, &mut d, false));
                            let mut q = p.clone();
                            for _ in 0..d.roll(4) { q = damage(&q, &mut d, nums, bools); }
                            n[2] += 1;
                            if check(&near_c, &q).is_ok() {
                                assert!(near_is, "seed {seed}: FALSE CERTIFICATE ACCEPTED\n{near_c:?}\n{q:?}");
                                n[3] += 1;
                            }
                        }
                        if pool.len() < 500 { pool.push(p) } else { let i = d.roll(500); pool[i] = p }
                    }
                    Answer::Wrong(m) => assert!(!is && c.refuted_by(&m), "seed {seed}: wrong values {m:?}\n{c:?}"),
                    Answer::GaveUp => n[4] += 1,
                }
                if !is {
                    // Every proof of one step that names two facts.
                    for (i, j) in (0..12).flat_map(|i| (0..12).map(move |j| (i, j))) {
                        assert!(check(&c, &Proof::Clash(i, j)).is_err(), "seed {seed}: FALSE CERTIFICATE ACCEPTED: Clash({i}, {j})\n{c:?}");
                        assert!(i > 0 || check(&c, &Proof::Absurd(j)).is_err(), "seed {seed}: FALSE CERTIFICATE ACCEPTED: Absurd({j})\n{c:?}");
                        n[5] += 1;
                    }
                }
                if !is && !pool.is_empty() {
                    for _ in 0..40 {
                        let i = d.roll(pool.len());
                        let q = damage(&pool[i], &mut d, nums, bools);
                        n[5] += 1;
                        assert!(check(&c, &q).is_err(), "seed {seed}: FALSE CERTIFICATE ACCEPTED\n{c:?}\n{q:?}");
                    }
                }
            }
            n
        })).collect();
        all.into_iter().map(|t| t.join().unwrap()).fold([0; 6], |a, b| std::array::from_fn(|i| a[i] + b[i]))
    });
    println!("{} true, {} false; {} damaged, {} of them accepted and true; {} given up; {} tried on false conditions", sums[0], sums[1], sums[2], sums[3], sums[4], sums[5]);
    assert!(sums[3] > 100);
}

const PRIMES: [u64; 3] = [(1 << 61) - 1, 4_294_967_291, 1_000_000_007];

/// A number made of digits in base 2^32, and what is left of it after dividing by each prime.
fn number(d: &mut Dice) -> (Int, [u64; 3]) {
    let (len, neg) = (d.roll(9), d.roll(2) == 0);
    let base = &Int::from(1 << 32) + &Int::ZERO;
    let (mut n, mut rest) = (Int::ZERO, [0u64; 3]);
    for _ in 0..len {
        let x = match d.roll(5) { 0 => 0, 1 => u32::MAX, 2 => 1 << 31, 3 => d.roll(3) as u32, _ => d.next() as u32 };
        n = &(&n * &base) + &Int::from(x as i128);
        for (r, p) in rest.iter_mut().zip(PRIMES) { *r = (((*r as u128) << 32 | x as u128) % p as u128) as u64; }
    }
    if neg { (-&n, std::array::from_fn(|i| (PRIMES[i] - rest[i]) % PRIMES[i])) } else { (n, rest) }
}

fn rests(n: &Int) -> [u64; 3] {
    let s = n.to_string();
    let (neg, digits) = s.strip_prefix('-').map_or((false, s.as_str()), |d| (true, d));
    std::array::from_fn(|i| {
        let p = PRIMES[i] as u128;
        let r = digits.bytes().fold(0u128, |r, b| (r * 10 + (b - b'0') as u128) % p);
        (if neg { (p - r) % p } else { r }) as u64
    })
}

#[test]
fn long_numbers_are_exact() {
    let mut d = Dice(7);
    for _ in 0..100_000 {
        let ((a, x), (b, y)) = (number(&mut d), number(&mut d));
        let with = |f: fn(u128, u128, u128) -> u128| std::array::from_fn(|i| f(x[i] as u128, y[i] as u128, PRIMES[i] as u128) as u64);
        assert_eq!(rests(&a), x);
        assert_eq!(rests(&(&a + &b)), with(|x, y, p| (x + y) % p), "{a} + {b}");
        assert_eq!(rests(&(&a - &b)), with(|x, y, p| (x + p - y) % p), "{a} - {b}");
        assert_eq!(rests(&(&a * &b)), with(|x, y, p| x * y % p), "{a} * {b}");
        // One stored form for each number, and an order that is the order of the texts.
        assert_eq!(&(&a - &b) + &b, a);
        let (s, t) = (a.abs().to_string(), b.abs().to_string());
        let size = s.len().cmp(&t.len()).then(s.cmp(&t));
        let order = match (a.signum() < 0, b.signum() < 0) { (false, false) => size, (true, true) => size.reverse(), (true, false) => std::cmp::Ordering::Less, _ => std::cmp::Ordering::Greater };
        assert_eq!(a.cmp(&b), order, "{a} {b}");
        if !b.is_zero() {
            let (q, r) = a.div_rem(&b);
            assert_eq!(&(&q * &b) + &r, a);
            assert!(r.abs() < b.abs() && (r.is_zero() || r.signum() == a.signum()));
            let (f, c) = (a.div_floor(&b), a.div_ceil(&b));
            let below = &a - &(&f * &b);
            assert!(below.is_zero() || below.signum() == b.signum() && below.abs() < b.abs());
            assert_eq!(&c - &f, if r.is_zero() { Int::ZERO } else { Int::ONE });
        }
    }
}
