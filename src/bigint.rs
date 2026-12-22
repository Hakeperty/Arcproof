//! Whole numbers of any size. Trusted: the checker adds and multiplies with these.
//!
//! A number that fits an i128 is always `Small`, so equal numbers are always stored the same way.

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Mul, Neg, Sub};

#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Int {
    Small(i128),
    Big(Long),
}

/// Negative or not, and the size in base 2^32, lowest digit first, without zeros at the end. Only this file can make one: with a
/// zero at the end, 1 would count as a large number, and the checker could be fooled with it.
///
/// ```compile_fail
/// let one = arcproof::bigint::Long(false, vec![1, 0]);
/// ```
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Long(bool, Vec<u32>);
use Int::{Big, Small};

fn digits(mut n: u128) -> Vec<u32> {
    let mut v = Vec::new();
    while n > 0 {
        v.push(n as u32);
        n >>= 32;
    }
    v
}

fn trim(mut v: Vec<u32>) -> Vec<u32> {
    while v.last() == Some(&0) {
        v.pop();
    }
    v
}

fn cmp_size(a: &[u32], b: &[u32]) -> Ordering {
    a.len().cmp(&b.len()).then_with(|| a.iter().rev().cmp(b.iter().rev()))
}

fn add_size(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::new();
    let mut carry = 0u64;
    for i in 0..a.len().max(b.len()) {
        let s = *a.get(i).unwrap_or(&0) as u64 + *b.get(i).unwrap_or(&0) as u64 + carry;
        out.push(s as u32);
        carry = s >> 32;
    }
    out.push(carry as u32);
    trim(out)
}

/// a - b, where a is not smaller than b.
fn sub_size(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::new();
    let mut borrow = 0i64;
    for (i, d) in a.iter().enumerate() {
        let s = *d as i64 - *b.get(i).unwrap_or(&0) as i64 - borrow;
        borrow = (s < 0) as i64;
        out.push((s + (borrow << 32)) as u32);
    }
    trim(out)
}

fn mul_size(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = vec![0u32; a.len() + b.len()];
    for (i, x) in a.iter().enumerate() {
        let mut carry = 0u64;
        for (j, y) in b.iter().enumerate() {
            let s = *x as u64 * *y as u64 + out[i + j] as u64 + carry;
            out[i + j] = s as u32;
            carry = s >> 32;
        }
        out[i + b.len()] = carry as u32;
    }
    trim(out)
}

/// One bit at a time. shortcut: slow for very long numbers, upgrade when a profile shows it.
fn divide_size(a: &[u32], b: &[u32]) -> (Vec<u32>, Vec<u32>) {
    let mut q = vec![0u32; a.len()];
    // As long as the rest has fewer digits than b, b does not go into it, so start with that many.
    let low = a.len().saturating_sub(b.len() - 1);
    let mut r: Vec<u32> = a[low..].to_vec();
    for bit in (0..low * 32).rev() {
        let mut carry = a[bit / 32] >> (bit % 32) & 1;
        for d in r.iter_mut() {
            let next = *d >> 31;
            *d = *d << 1 | carry;
            carry = next;
        }
        if carry > 0 {
            r.push(carry);
        }
        if cmp_size(&r, b) != Ordering::Less {
            r = sub_size(&r, b);
            q[bit / 32] |= 1 << (bit % 32);
        }
    }
    (trim(q), r)
}

impl Int {
    pub const ZERO: Int = Small(0);
    pub const ONE: Int = Small(1);

    fn parts(&self) -> (bool, Vec<u32>) {
        match self {
            Small(n) => (*n < 0, digits(n.unsigned_abs())),
            Big(Long(neg, d)) => (*neg, d.clone()),
        }
    }

    fn from_parts(neg: bool, d: Vec<u32>) -> Int {
        if d.len() <= 4 {
            let size = d.iter().rev().fold(0u128, |n, x| n << 32 | *x as u128);
            if !neg && size <= i128::MAX as u128 {
                return Small(size as i128);
            }
            if neg && size <= 1 << 127 {
                return Small((size as i128).wrapping_neg());
            }
        }
        Big(Long(neg, d))
    }

    /// How many digits in base 2^32 the size has.
    pub fn digits(&self) -> usize {
        match self {
            Small(n) => (n.unsigned_abs().checked_ilog2().map_or(0, |b| b / 32 + 1)) as usize,
            Big(Long(_, d)) => d.len(),
        }
    }

    pub fn signum(&self) -> i32 {
        match self {
            Small(n) => n.signum() as i32,
            Big(Long(neg, _)) => if *neg { -1 } else { 1 },
        }
    }

    pub fn is_zero(&self) -> bool {
        *self == Int::ZERO
    }

    pub fn abs(&self) -> Int {
        if self.signum() < 0 { -self } else { self.clone() }
    }

    /// Quotient rounded towards zero, and the rest. `d` is not zero.
    pub fn div_rem(&self, d: &Int) -> (Int, Int) {
        if let (Small(a), Small(b)) = (self, d) {
            if let (Some(q), Some(r)) = (a.checked_div(*b), a.checked_rem(*b)) {
                return (Small(q), Small(r));
            }
        }
        let ((an, a), (bn, b)) = (self.parts(), d.parts());
        assert!(!b.is_empty(), "division by zero");
        let (q, r) = divide_size(&a, &b);
        (Int::from_parts(an != bn, q), Int::from_parts(an, r))
    }

    /// Quotient rounded down.
    pub fn div_floor(&self, d: &Int) -> Int {
        let (q, r) = self.div_rem(d);
        if !r.is_zero() && r.signum() != d.signum() { &q - &Int::ONE } else { q }
    }

    /// Quotient rounded up.
    pub fn div_ceil(&self, d: &Int) -> Int {
        -&(-self).div_floor(d)
    }

    pub fn gcd(&self, other: &Int) -> Int {
        if let (Small(a), Small(b)) = (self, other) {
            if let (Ok(mut a), Ok(mut b)) = (u64::try_from(a.unsigned_abs()), u64::try_from(b.unsigned_abs())) {
                while b != 0 {
                    (a, b) = (b, a % b);
                }
                return Small(a as i128);
            }
        }
        let (mut a, mut b) = (self.abs(), other.abs());
        while !b.is_zero() {
            let r = a.div_rem(&b).1;
            a = b;
            b = r;
        }
        a
    }

    /// A number written in decimal digits.
    pub fn parse(s: &str) -> Int {
        s.bytes().fold(Int::ZERO, |n, b| &(&n * &Int::from(10)) + &Int::from((b - b'0') as i128))
    }
}

impl From<i128> for Int {
    fn from(n: i128) -> Int {
        Small(n)
    }
}

impl Neg for &Int {
    type Output = Int;
    fn neg(self) -> Int {
        if let Small(n) = self {
            if let Some(n) = n.checked_neg() {
                return Small(n);
            }
        }
        let (neg, d) = self.parts();
        Int::from_parts(!neg, d)
    }
}

impl Add for &Int {
    type Output = Int;
    fn add(self, o: &Int) -> Int {
        if let (Small(a), Small(b)) = (self, o) {
            if let Some(n) = a.checked_add(*b) {
                return Small(n);
            }
        }
        let ((an, a), (bn, b)) = (self.parts(), o.parts());
        if an == bn {
            return Int::from_parts(an, add_size(&a, &b));
        }
        match cmp_size(&a, &b) {
            Ordering::Less => Int::from_parts(bn, sub_size(&b, &a)),
            _ => Int::from_parts(an, sub_size(&a, &b)),
        }
    }
}

impl Sub for &Int {
    type Output = Int;
    fn sub(self, o: &Int) -> Int {
        self + &-o
    }
}

impl Mul for &Int {
    type Output = Int;
    fn mul(self, o: &Int) -> Int {
        if let (Small(a), Small(b)) = (self, o) {
            if let Some(n) = a.checked_mul(*b) {
                return Small(n);
            }
        }
        let ((an, a), (bn, b)) = (self.parts(), o.parts());
        Int::from_parts(an != bn, mul_size(&a, &b))
    }
}

impl Ord for Int {
    fn cmp(&self, o: &Int) -> Ordering {
        if let (Small(a), Small(b)) = (self, o) {
            return a.cmp(b);
        }
        let ((an, a), (bn, b)) = (self.parts(), o.parts());
        match (an, bn) {
            (false, true) => Ordering::Greater,
            (true, false) => Ordering::Less,
            (false, false) => cmp_size(&a, &b),
            (true, true) => cmp_size(&b, &a),
        }
    }
}

impl PartialOrd for Int {
    fn partial_cmp(&self, o: &Int) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

impl fmt::Display for Int {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        if let Small(n) = self {
            return write!(f, "{n}");
        }
        let ten = Int::from(10);
        let (mut n, mut s) = (self.abs(), Vec::new());
        while !n.is_zero() {
            let (q, r) = n.div_rem(&ten);
            s.push(r.to_string());
            n = q;
        }
        if self.signum() < 0 {
            s.push("-".into());
        }
        s.reverse();
        f.write_str(&s.concat())
    }
}

impl fmt::Debug for Int {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{self}")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The long way and the short way must agree on every number near a digit's edge.
    #[test]
    fn long_and_short_arithmetic_agree() {
        let mut nums: Vec<i128> = vec![0, 1, 2, 3, 7, 10];
        for bit in [31, 32, 33, 60, 62] {
            nums.extend([(1 << bit) - 1, 1 << bit, (1 << bit) + 1]);
        }
        nums.extend(nums.clone().iter().map(|n| -n));
        let long = |n: i128| (n < 0, digits(n.unsigned_abs()));
        for &a in &nums {
            for &b in &nums {
                assert_eq!(Int::from_parts((a < 0) != (b < 0), mul_size(&long(a).1, &long(b).1)), Small(a * b));
                assert_eq!(cmp_size(&long(a).1, &long(b).1), a.abs().cmp(&b.abs()));
                assert_eq!(Int::from_parts(false, add_size(&long(a).1, &long(b).1)), Small(a.abs() + b.abs()));
                if a.abs() >= b.abs() {
                    assert_eq!(Int::from_parts(false, sub_size(&long(a).1, &long(b).1)), Small(a.abs() - b.abs()));
                }
                // Too large for the short way, with the same answer times 2^70.
                let far = |n: i128| &Small(n) * &Small(1 << 70);
                assert_eq!(far(a).gcd(&far(b)), &Small(a).gcd(&Small(b)) * &Small(1 << 70));
                if b != 0 {
                    let (q, r) = divide_size(&long(a).1, &long(b).1);
                    assert_eq!(Int::from_parts((a < 0) != (b < 0), q), Small(a / b));
                    assert_eq!(Int::from_parts(a < 0, r), Small(a % b));
                    assert_eq!(Small(a).div_floor(&Small(b)), Small(a.div_euclid(b) - (b < 0 && a.rem_euclid(b) != 0) as i128));
                }
            }
        }
    }

    #[test]
    fn numbers_beyond_i128_are_exact() {
        let edge = [Small(i128::MAX), Small(i128::MIN), Small(i128::MAX - 1), Small(1 << 100), Small(-3), Int::parse(&"9".repeat(60))];
        for a in &edge {
            for b in &edge {
                assert_eq!(&(&(a + b) - b), a);
                assert_eq!(a - b, -&(b - a));
                assert_eq!((a - b).signum() as i8, a.cmp(b) as i8);
                let (q, r) = a.div_rem(b);
                assert_eq!(&(&(&q * b) + &r), a);
                assert!(r.abs() < b.abs());
                assert_eq!((&(a * b)).div_rem(b), (a.clone(), Int::ZERO));
            }
        }
        assert_eq!((&Small(i128::MAX) + &Int::ONE).to_string(), "170141183460469231731687303715884105728");
        assert_eq!(-&(&Small(i128::MAX) + &Int::ONE), Small(i128::MIN));
        assert_eq!(Int::parse("340282366920938463463374607431768211456").to_string(), "340282366920938463463374607431768211456");
    }
}
