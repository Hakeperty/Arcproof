//! Random programs over small types, run on every input by an interpreter that shares nothing with the compiler: the
//! programs start as a tree here, are written as text for the compiler, and the tree itself is what runs.
//!
//! Without calls the answer has to be right both ways. With calls "proven" has to be right; a refusal may come from a
//! contract that says too little. ARCPROOF_PROGRAMS sets how many programs, ARCPROOF_THREADS how many at once.

use std::collections::BTreeMap;
use std::fmt::Write;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum T { B, N(bool, u32) }
const I8: T = T::N(true, 8);
const U8: T = T::N(false, 8);
const I64: T = T::N(true, 64);

impl T {
    fn text(self) -> String {
        match self { T::B => "bool".into(), T::N(s, b) => format!("{}{b}", if s { "i" } else { "u" }) }
    }
    fn range(self) -> (i128, i128) {
        match self { T::B => (0, 1), T::N(true, b) => (-(1 << (b - 1)), (1 << (b - 1)) - 1), T::N(false, b) => (0, (1 << b) - 1) }
    }
}

#[derive(Clone, Debug, PartialEq)]
enum E {
    Num(i128),
    Bool(bool),
    Var(usize),
    Neg(Box<E>),
    Not(Box<E>),
    Two(&'static str, Box<E>, Box<E>),
    As(Box<E>, T, T), // value, its own type, new type
    Call(usize, Vec<E>),
}

#[derive(Clone, Debug)]
enum S {
    Let(usize, T, bool, E), // with the type written or not
    Set(usize, T, E),
    If(E, Vec<S>, Vec<S>),
    Return(E),
    Print(Vec<(E, T)>),
}

/// Names are numbers: parameters first, then the result, then locals. `short` is written as `= value;`, and contracts can call it.
#[derive(Clone, Debug)]
struct F { short: bool, name: String, params: Vec<T>, result: Option<T>, requires: Vec<E>, ensures: Vec<E>, body: Vec<S>, names: usize }

struct Dice(u64);
impl Dice {
    fn roll(&mut self, n: usize) -> usize {
        // splitmix64
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.0;
        z = (z ^ z >> 30).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ z >> 27).wrapping_mul(0x94D049BB133111EB);
        ((z ^ z >> 31) % n as u64) as usize
    }
    fn pick<X: Clone>(&mut self, all: &[X]) -> X { all[self.roll(all.len())].clone() }
}

// ---- text ----

fn level(e: &E) -> u32 {
    match e {
        E::Num(n) => if *n < 0 { 8 } else { 9 },
        E::Bool(_) | E::Var(_) | E::Call(..) => 9,
        E::Neg(_) => 8,
        E::As(..) => 7,
        E::Not(_) => 3,
        E::Two(op, ..) => match *op { "implies" => 0, "or" => 1, "and" => 2, "*" | "/" | "%" => 6, "+" | "-" => 5, _ => 4 },
    }
}

fn text(e: &E, least: u32, fs: &[F], d: &mut Dice, out: &mut String) {
    let own = level(e);
    if own < least || d.roll(12) == 0 {
        out.push('(');
        text(e, 0, fs, d, out);
        out.push(')');
        return;
    }
    if let Some((all, last)) = chained(e).filter(|_| d.roll(4) > 0) {
        for (a, op) in all { text(a, 5, fs, d, out); write!(out, " {op} ").unwrap(); }
        return text(last, 5, fs, d, out);
    }
    match e {
        E::Num(n) => write!(out, "{n}").unwrap(),
        E::Bool(b) => write!(out, "{b}").unwrap(),
        E::Var(v) => write!(out, "v{v}").unwrap(),
        E::Neg(a) => { out.push('-'); text(a, 8, fs, d, out) }
        E::Not(a) => { out.push_str("not "); text(a, 3, fs, d, out) }
        E::As(a, _, t) => { text(a, 7, fs, d, out); write!(out, " as {}", t.text()).unwrap() }
        E::Two(op, a, b) => {
            let (l, r) = match own { 0 => (1, 0), 4 => (5, 5), n => (n, n + 1) };
            text(a, l, fs, d, out);
            write!(out, " {op} ").unwrap();
            text(b, r, fs, d, out);
        }
        E::Call(f, args) => {
            write!(out, "{}(", fs[*f].name).unwrap();
            for (i, a) in args.iter().enumerate() {
                if i > 0 { out.push_str(", "); }
                text(a, 0, fs, d, out);
            }
            out.push(')');
        }
    }
}

/// `a < b and b <= c` can be written as `a < b <= c`.
fn chained(e: &E) -> Option<(Vec<(&E, &'static str)>, &E)> {
    let up = |op| match op { "<" | "<=" => Some(true), ">" | ">=" => Some(false), _ => None };
    match e {
        E::Two(op, a, b) => match (*op, b.as_ref()) {
            ("and", E::Two(op, b, c)) => {
                let (mut all, last) = chained(a)?;
                if last != b.as_ref() || up(op)? != up(all[0].1)? { return None; }
                all.push((last, op));
                Some((all, c))
            }
            (op, b) if up(op).is_some() => Some((vec![(a, op)], b)),
            _ => None,
        },
        _ => None,
    }
}

fn block_text(b: &[S], fs: &[F], d: &mut Dice, out: &mut String) {
    for s in b {
        match s {
            S::Let(v, t, typed, e) => {
                write!(out, "let mut v{v}").unwrap();
                if let (E::Num(n), true) = (e, *typed && d.roll(2) == 0) {
                    writeln!(out, " = {n}{};", t.text()).unwrap();
                    continue;
                }
                if *typed { write!(out, ": {}", t.text()).unwrap(); }
                out.push_str(" = ");
                text(e, 0, fs, d, out);
                out.push_str(";\n");
            }
            S::Set(v, _, E::Two(op @ ("+" | "-" | "*"), a, b)) if **a == E::Var(*v) && d.roll(4) > 0 => {
                write!(out, "v{v} {op}= ").unwrap();
                text(b, 0, fs, d, out);
                out.push_str(";\n");
            }
            S::Set(v, _, e) => { write!(out, "v{v} = ").unwrap(); text(e, 0, fs, d, out); out.push_str(";\n") }
            S::Return(e) => { out.push_str("return "); text(e, 0, fs, d, out); out.push_str(";\n") }
            S::Print(es) => {
                out.push_str("print(\"x\"");
                for (e, _) in es { out.push_str(", "); text(e, 0, fs, d, out); }
                out.push_str(");\n");
            }
            S::If(c, a, b) => {
                out.push_str("if ");
                text(c, 0, fs, d, out);
                out.push_str(" {\n");
                block_text(a, fs, d, out);
                out.push('}');
                if let [S::If(..)] = b.as_slice() {
                    out.push_str(" else ");
                    block_text(b, fs, d, out);
                } else {
                    if !b.is_empty() || d.roll(2) == 0 { out.push_str(" else {\n"); block_text(b, fs, d, out); out.push('}'); }
                    out.push('\n');
                }
            }
        }
    }
}

fn f_text(f: &F, fs: &[F], d: &mut Dice) -> String {
    let ps: Vec<String> = f.params.iter().enumerate().map(|(i, t)| format!("v{i}: {}", t.text())).collect();
    let mut out = format!("fn {}({})", f.name, ps.join(", "));
    if let Some(r) = f.result { write!(out, " -> (v{}: {})", f.params.len(), r.text()).unwrap(); }
    for (word, all) in [("requires", &f.requires), ("ensures", &f.ensures)] {
        for e in all { write!(out, "\n  {word} ").unwrap(); text(e, 0, fs, d, &mut out); }
    }
    if let (true, [S::Return(e)]) = (f.short, &f.body[..]) {
        out.push_str("\n  = ");
        text(e, 0, fs, d, &mut out);
        return out + ";\n";
    }
    out.push_str("\n{\n");
    block_text(&f.body, fs, d, &mut out);
    out.push_str("}\n");
    out
}

// ---- running ----

type Bad = &'static str;

fn fit(n: i128, t: T, contract: bool, code: Bad) -> Result<i128, Bad> {
    let (lo, hi) = t.range();
    if contract || lo <= n && n <= hi { Ok(n) } else { Err(code) }
}

/// Does something here say which type its numbers have? A calculation with only written numbers is an i64.
fn anchored(e: &E) -> bool {
    match e {
        E::Var(_) | E::Call(..) | E::As(..) => true,
        E::Neg(a) => anchored(a),
        E::Two(_, a, b) => anchored(a) || anchored(b),
        _ => false,
    }
}

/// `t` is the type of `e`. In a contract it means nothing.
fn eval(e: &E, t: T, names: &[i128], types: &[T], fs: &[F], contract: bool) -> Result<i128, Bad> {
    let go = |e: &E, t: T| eval(e, t, names, types, fs, contract);
    Ok(match e {
        E::Num(n) => *n,
        E::Bool(b) => *b as i128,
        E::Var(v) => names[*v],
        E::Neg(a) => fit(-go(a, t)?, t, contract, "AP0301")?,
        E::Not(a) => 1 - go(a, T::B)?,
        E::As(a, from, to) => fit(go(a, *from)?, *to, contract, "AP0305")?,
        E::Two("and", a, b) => if go(a, T::B)? == 0 { 0 } else { go(b, T::B)? },
        E::Two("or", a, b) => if go(a, T::B)? == 1 { 1 } else { go(b, T::B)? },
        E::Two("implies", a, b) => if go(a, T::B)? == 0 { 1 } else { go(b, T::B)? },
        E::Two(op @ ("+" | "-" | "*" | "/" | "%"), a, b) => {
            let (x, y) = (go(a, t)?, go(b, t)?);
            let n = match *op {
                "+" => x + y,
                "-" => x - y,
                "*" => x * y,
                // On sizes, so that the rounding is written out here and not borrowed from Rust.
                "/" => { let q = (x.unsigned_abs() / y.unsigned_abs()) as i128; if (x < 0) != (y < 0) { -q } else { q } }
                _ => {
                    if y == -1 { fit(-x, t, contract, "AP0301")?; }
                    let r = (x.unsigned_abs() % y.unsigned_abs()) as i128;
                    if x < 0 { -r } else { r }
                }
            };
            fit(n, t, contract, "AP0301")?
        }
        E::Two(op, a, b) => {
            let t = kind(a, types, fs).or(kind(b, types, fs)).unwrap_or(I64);
            let (x, y) = (go(a, t)?, go(b, t)?);
            (match *op { "==" => x == y, "!=" => x != y, "<" => x < y, "<=" => x <= y, ">" => x > y, ">=" => x >= y, _ => unreachable!() }) as i128
        }
        E::Call(f, args) => {
            let g = &fs[*f];
            let mut given = Vec::new();
            for (a, t) in args.iter().zip(&g.params) { given.push(go(a, *t)?); }
            if let (true, [S::Return(value)]) = (contract, &g.body[..]) {
                // In a contract it only stands for its value, without limits and without its `requires`.
                assert!(g.short);
                return eval(value, g.result.unwrap(), &given, &g.params, fs, true);
            }
            run(g, &given, fs)?.unwrap()
        }
    })
}

/// The type of an expression, or None when only written numbers are in it.
fn kind(e: &E, types: &[T], fs: &[F]) -> Option<T> {
    match e {
        E::Num(_) => None,
        E::Var(v) => Some(types[*v]),
        E::As(_, _, t) => Some(*t),
        E::Call(f, _) => fs[*f].result,
        E::Neg(a) => kind(a, types, fs),
        E::Two("+" | "-" | "*" | "/" | "%", a, b) => kind(a, types, fs).or(kind(b, types, fs)),
        _ => Some(T::B),
    }
}

fn holds(all: &[E], names: &[i128], types: &[T], fs: &[F]) -> bool {
    all.iter().all(|e| eval(e, T::B, names, types, fs, true) == Ok(1))
}

/// Stops with an error when the program does something wrong. The contract of the function itself is checked as well.
fn run(f: &F, args: &[i128], fs: &[F]) -> Result<Option<i128>, Bad> {
    let mut types = f.params.clone();
    if !holds(&f.requires, args, &types, fs) { return Err("AP0302"); }
    let r = body(f, args, fs)?;
    let Some(r) = r else { return Ok(None) };
    types.push(f.result.unwrap());
    let mut names = args.to_vec();
    names.push(r);
    if holds(&f.ensures, &names, &types, fs) { Ok(Some(r)) } else { Err("AP0303") }
}

/// Only what the body does, without the contract of the function itself.
fn body(f: &F, args: &[i128], fs: &[F]) -> Result<Option<i128>, Bad> {
    let mut names = args.to_vec();
    names.resize(f.names, i128::MIN / 4);
    let mut types = f.params.clone();
    types.extend(f.result);
    types.resize(f.names, T::B);
    let r = steps(&f.body, &mut names, &mut types, f, fs)?;
    if r.is_none() && f.result.is_some() { return Err("no return") }
    Ok(r)
}

fn steps(b: &[S], names: &mut [i128], types: &mut [T], f: &F, fs: &[F]) -> Result<Option<i128>, Bad> {
    for s in b {
        match s {
            S::Let(v, t, _, e) => { names[*v] = eval(e, *t, names, types, fs, false)?; types[*v] = *t }
            S::Set(v, t, e) => names[*v] = eval(e, *t, names, types, fs, false)?,
            S::Return(e) => return eval(e, f.result.unwrap(), names, types, fs, false).map(Some),
            S::Print(es) => for (e, t) in es { eval(e, *t, names, types, fs, false)?; },
            S::If(c, x, y) => {
                let c = eval(c, T::B, names, types, fs, false)?;
                if let Some(r) = steps(if c == 1 { x } else { y }, names, types, f, fs)? { return Ok(Some(r)); }
            }
        }
    }
    Ok(None)
}

fn inputs(params: &[T]) -> Vec<Vec<i128>> {
    params.iter().fold(vec![vec![]], |all, t| {
        let (lo, hi) = t.range();
        all.iter().flat_map(|v| (lo..=hi).map(move |n| { let mut v = v.clone(); v.push(n); v })).collect()
    })
}

// ---- making programs ----

struct Maker { d: Dice, seen: Vec<(usize, T, bool)>, names: usize, inputs: usize, fs: Vec<F>, calls: bool, only_short: bool }

impl Maker {
    fn var(&mut self, t: T) -> Option<E> {
        let all: Vec<usize> = self.seen.iter().filter(|s| s.1 == t).map(|s| s.0).collect();
        if all.is_empty() { None } else { Some(E::Var(self.d.pick(&all))) }
    }

    fn written(&mut self, t: T) -> i128 {
        let (lo, hi) = t.range();
        let n = self.d.roll(10) as i128;
        match self.d.roll(10) { 0 => hi - n, 1 => lo + n, 2 => hi / 2 + 1, 3 | 4 if lo < 0 => -n, 5 => n * 11, _ => n }
    }

    /// A calculation with only written numbers, not zero when asked, small enough to fit an i8 at each step.
    fn fixed(&mut self, t: T, contract: bool, zero: bool) -> (E, i128) {
        loop {
            let signed = t.range().0 < 0 || contract;
            let one = |d: &mut Dice| if signed { d.pick(&[1i128, 2, 3, 5, 7, 10, 16, 100, -1, -1, -2, -3, -7, -128, 0]) } else { d.pick(&[1i128, 2, 3, 7, 10, 16, 100, 255, 0]) };
            let a = one(&mut self.d);
            let (e, n) = match self.d.roll(8) {
                0 => {
                    let b = one(&mut self.d);
                    let (op, n) = match self.d.roll(5) {
                        0 => ("+", a + b), 1 => ("-", a - b), 2 => ("*", a * b),
                        3 if b != 0 => ("/", a / b), 4 if b != 0 => ("%", a % b), _ => continue,
                    };
                    (E::Two(op, Box::new(E::Num(a)), Box::new(E::Num(b))), n)
                }
                1 if !contract => (E::As(Box::new(E::Num(a)), I64, t), a),
                _ => (E::Num(a), a),
            };
            let (lo, hi) = t.range();
            if (zero || n != 0) && (contract || lo <= n && n <= hi) { return (e, n); }
        }
    }

    fn number(&mut self, t: T, depth: u32, contract: bool) -> E {
        let two = |op, a, b| E::Two(op, Box::new(a), Box::new(b));
        if depth == 0 || self.d.roll(5) == 0 {
            if self.d.roll(4) > 0 { if let Some(v) = self.var(t) { return v; } }
            return E::Num(if contract && self.d.roll(4) == 0 { self.d.roll(2000) as i128 - 1000 } else { self.written(t) });
        }
        match self.d.roll(12) {
            0..=2 => two("+", self.number(t, depth - 1, contract), self.number(t, depth - 1, contract)),
            3 | 4 => two("-", self.number(t, depth - 1, contract), self.number(t, depth - 1, contract)),
            5 => {
                let (n, x) = (self.fixed(t, contract, true).0, self.number(t, depth - 1, contract));
                if self.d.roll(2) == 0 { two("*", n, x) } else { two("*", x, n) }
            }
            6 | 7 => {
                let op = self.d.pick(&["/", "%"]);
                two(op, self.number(t, depth - 1, contract), self.fixed(t, contract, false).0)
            }
            8 => match self.number(t, depth - 1, contract) { E::Num(n) => E::Num(n), e => E::Neg(Box::new(e)) },
            9 if contract => match self.call_in_contract(t) { Some(e) => e, None => self.number(t, depth - 1, true) },
            10 if contract => {
                // Numbers of different types go together in a contract.
                let other = self.d.pick(&[I8, U8]);
                let op = self.d.pick(&["+", "-"]);
                two(op, self.number(t, depth - 1, true), self.number(other, depth - 1, true))
            }
            9 => {
                let from = self.d.pick(&[I8, U8, T::N(true, 16), T::N(true, 32)]);
                let e = self.number(from, depth - 1, false);
                let from = if anchored(&e) { from } else { I64 };
                E::As(Box::new(e), from, t)
            }
            _ if !contract => self.call(t).unwrap_or_else(|| self.number(t, depth - 1, false)),
            _ => self.number(t, depth - 1, contract),
        }
    }

    /// Exactly what it means is known, so unlike a call in the body it is no excuse for an answer that is not right.
    fn call_in_contract(&mut self, t: T) -> Option<E> {
        let all: Vec<usize> = (0..self.fs.len()).filter(|f| self.fs[*f].short && (self.fs[*f].result == Some(t) || t != T::B && self.fs[*f].result != Some(T::B))).collect();
        if all.is_empty() { return None; }
        let f = self.d.pick(&all);
        let ps = self.fs[f].params.clone();
        Some(E::Call(f, ps.iter().map(|p| if *p == T::B { self.yes_no(0, true) } else { let depth = self.d.roll(2) as u32; self.number(*p, depth, true) }).collect()))
    }

    fn call(&mut self, t: T) -> Option<E> {
        let all: Vec<usize> = (0..self.fs.len()).filter(|f| self.fs[*f].result == Some(t) && (self.fs[*f].short || !self.only_short)).collect();
        if all.is_empty() { return None; }
        let f = self.d.pick(&all);
        self.calls = true;
        let ps = self.fs[f].params.clone();
        Some(E::Call(f, ps.iter().map(|p| { let depth = self.d.roll(2) as u32; self.value(*p, depth) }).collect()))
    }

    fn yes_no(&mut self, depth: u32, contract: bool) -> E {
        let two = |op, a, b| E::Two(op, Box::new(a), Box::new(b));
        if depth == 0 || self.d.roll(6) == 0 {
            if self.d.roll(3) == 0 { if let Some(v) = self.var(T::B) { return v; } }
            if self.d.roll(15) == 0 { return E::Bool(self.d.roll(2) == 0); }
        } else {
            match self.d.roll(9) {
                0 | 1 => { let op = self.d.pick(&["and", "or"]); return two(op, self.yes_no(depth - 1, contract), self.yes_no(depth - 1, contract)) }
                2 | 3 => { let op = if contract { "implies" } else { "and" }; return two(op, self.yes_no(depth - 1, contract), self.yes_no(depth - 1, contract)) }
                4 => return E::Not(Box::new(self.yes_no(depth - 1, contract))),
                5 => { let op = self.d.pick(&["==", "!="]); return two(op, self.yes_no(depth - 1, contract), self.yes_no(depth - 1, contract)) }
                6 if !contract => if let Some(e) = self.call(T::B) { return e },
                6 => if let Some(e) = self.call_in_contract(T::B) { return e },
                7 => {
                    let t = self.d.pick(&[I8, U8, T::N(true, 16)]);
                    let ops = self.d.pick(&[["<", "<="], [">", ">="]]);
                    let mut left = self.number(t, 1, contract);
                    let mut all: Option<E> = None;
                    for _ in 0..2 + self.d.roll(2) {
                        let (op, right) = (self.d.pick(&ops), self.number(t, 1, contract));
                        let one = two(op, left, right.clone());
                        all = Some(match all { Some(e) => two("and", e, one), None => one });
                        left = right;
                    }
                    return all.unwrap();
                }
                _ => {}
            }
        }
        let t = self.d.pick(&[I8, U8, I8, U8, T::N(true, 16)]);
        let op = self.d.pick(&["<", "<=", ">", ">=", "==", "!="]);
        let deep = depth.min(2);
        two(op, self.number(t, deep, contract), self.number(t, self.d.0 as u32 % 2, contract))
    }

    fn value(&mut self, t: T, depth: u32) -> E { if t == T::B { self.yes_no(depth, false) } else { self.number(t, depth, false) } }

    fn statements(&mut self, count: usize, depth: u32, result: Option<T>) -> Vec<S> {
        let outside = self.seen.len();
        let mut out = Vec::new();
        for _ in 0..count {
            match self.d.roll(if depth == 0 { 5 } else { 9 }) {
                0 | 1 => {
                    let t = self.d.pick(&[I8, U8, T::B, T::N(true, 16), T::N(true, 32)]);
                    let e = self.value(t, 2);
                    let typed = t != T::B && !anchored(&e) || self.d.roll(2) == 0;
                    // Names of blocks that have ended are free again, and so is the name of the result.
                    let free: Vec<usize> = (result.map_or(0, |_| self.inputs)..self.names).filter(|v| self.seen.iter().all(|s| s.0 != *v)).collect();
                    let name = if !free.is_empty() && self.d.roll(2) == 0 { self.d.pick(&free) } else { self.names += 1; self.names - 1 };
                    out.push(S::Let(name, t, typed, e));
                    self.seen.push((name, t, true));
                }
                2..=4 => {
                    let all: Vec<_> = self.seen.iter().filter(|s| s.2).cloned().collect();
                    if all.is_empty() { continue; }
                    let (v, t, _) = self.d.pick(&all);
                    let depth = 1 + self.d.roll(2) as u32;
                    let e = if t != T::B && self.d.roll(3) == 0 {
                        E::Two(self.d.pick(&["+", "-", "*"]), Box::new(E::Var(v)), Box::new(self.fixed(t, false, true).0))
                    } else {
                        self.value(t, depth)
                    };
                    out.push(S::Set(v, t, e));
                }
                n => {
                    if n == 5 && result.is_none() {
                        let t = self.d.pick(&[I8, U8, T::B]);
                        let e = self.value(t, 2);
                        let t = if t == T::B || anchored(&e) { t } else { I64 };
                        out.push(S::Print(vec![(e, t)]));
                        continue;
                    }
                    let c = self.yes_no(2, false);
                    let (n, m) = (self.d.roll(4), self.d.roll(3));
                    let mut a = self.statements(n, depth - 1, result);
                    let mut b = self.statements(m, depth - 1, result);
                    if let Some(r) = result {
                        // At most one side: when both return, what follows never runs, and that is refused.
                        let side = self.d.roll(4);
                        if side < 2 && !returns(&a) && !returns(&b) {
                            let e = self.value(r, 1);
                            if side == 0 { a.push(S::Return(e)) } else { b.push(S::Return(e)) }
                        }
                    }
                    out.push(S::If(c, a, b));
                }
            }
        }
        // Names made in here are gone after the block, also for the returns that were added above.
        self.seen.truncate(outside);
        out
    }

    fn function(&mut self, name: &str) -> F {
        let mut params: Vec<T> = match self.d.roll(8) { 0 => vec![I8, U8], 1 => vec![I8, I8], 2 => vec![U8, U8], n => vec![if n % 2 == 0 { I8 } else { U8 }] };
        for _ in 0..self.d.roll(3) { let at = self.d.roll(params.len() + 1); params.insert(at, T::B); }
        let result = self.d.pick(&[I8, U8, T::B, I8, U8, T::N(true, 16)]);
        self.seen = params.iter().enumerate().map(|(i, t)| (i, *t, false)).collect();
        self.names = params.len() + 1;
        self.inputs = params.len();
        if self.d.roll(3) == 0 {
            self.only_short = true;
            let value = self.value(result, 2);
            self.only_short = false;
            return F { short: true, name: name.into(), params, result: Some(result), requires: vec![], ensures: vec![], body: vec![S::Return(value)], names: self.names };
        }
        let count = 1 + self.d.roll(5);
        let mut body = self.top(count, result);
        if self.d.roll(3) == 0 {
            // The last statement returns on both sides, and nothing follows it.
            let (c, x, y) = (self.yes_no(1, false), self.value(result, 1), self.value(result, 1));
            body.push(S::If(c, vec![S::Return(x)], vec![S::Return(y)]));
        } else {
            body.push(S::Return(self.value(result, 2)));
        }
        F { short: false, name: name.into(), params, result: Some(result), requires: vec![], ensures: vec![], body, names: self.names }
    }

    /// Statements whose names stay seen, for the body itself.
    fn top(&mut self, count: usize, result: T) -> Vec<S> {
        let mut out = Vec::new();
        for _ in 0..count {
            let mut one = self.statements(1, 3, Some(result));
            if let Some(S::Let(v, t, ..)) = one.first() { self.seen.push((*v, *t, true)); }
            out.append(&mut one);
        }
        out
    }

    /// A contract that is true, almost true or just something, made from what the function really does.
    fn contract(&mut self, f: &mut F, all: &[Vec<i128>]) {
        let done: Vec<Result<i128, Bad>> = all.iter().map(|a| body(f, a, &self.fs).map(|r| r.unwrap())).collect();
        let two = |op, a: E, b: E| E::Two(op, Box::new(a), Box::new(b));
        self.seen = f.params.iter().enumerate().map(|(i, t)| (i, *t, false)).collect();
        let good = |r: &[E], fs: &[F]| {
            let (mut some, mut right) = (false, true);
            for (a, d) in all.iter().zip(&done) { if holds(r, a, &f.params, fs) { some = true; right &= d.is_ok(); } }
            some && right
        };
        if done.iter().any(|d| d.is_err()) || self.d.roll(5) == 0 {
            for _ in 0..12 {
                let mut r = Vec::new();
                for v in 0..f.params.len() {
                    if f.params[v] != T::B && self.d.roll(4) > 0 {
                        let (lo, len) = (self.d.roll(40) as i128 - if f.params[v] == I8 { 20 } else { 0 }, self.d.roll(40) as i128);
                        r.push(two("and", two("<=", E::Num(lo), E::Var(v)), two("<=", E::Var(v), E::Num(lo + len))));
                    }
                }
                if r.is_empty() || self.d.roll(3) == 0 { r.push(self.yes_no(2, true)); }
                f.requires = r;
                if good(&f.requires, &self.fs) { break; }
            }
        }
        let res = f.params.len();
        self.seen.push((res, f.result.unwrap(), false));
        let mut types = f.params.clone();
        types.push(f.result.unwrap());
        for _ in 0..self.d.roll(4) {
            let when = self.yes_no(2, true);
            let e = if f.result == Some(T::B) || self.d.roll(5) == 0 {
                self.yes_no(3, true)
            } else {
                // A sum with the result in it, and the furthest it really goes, or one less.
                let sum = match self.d.roll(3) { 0 => E::Var(res), 1 => { let o = self.number(I8, 2, true); two("-", E::Var(res), o) } _ => { let n = self.fixed(I8, true, false).0; let op = self.d.pick(&["/", "%", "*"]); two(op, E::Var(res), n) } };
                let up = self.d.roll(2) == 0;
                let mut far: Option<i128> = None;
                for (a, d) in all.iter().zip(&done) {
                    let Ok(r) = d else { continue };
                    if !holds(&f.requires, a, &f.params, &self.fs) { continue; }
                    let mut names = a.clone();
                    names.push(*r);
                    if !holds(std::slice::from_ref(&when), &names, &types, &self.fs) { continue; }
                    let n = eval(&sum, I64, &names, &types, &self.fs, true).unwrap();
                    far = Some(far.map_or(n, |m| if up { m.max(n) } else { m.min(n) }));
                }
                let off = (self.d.roll(3) == 0) as i128;
                let far = far.unwrap_or(0) + if up { -off } else { off };
                two("implies", when, two(if up { "<=" } else { ">=" }, sum, E::Num(far)))
            };
            f.ensures.push(e);
        }
    }
}

fn returns(b: &[S]) -> bool {
    b.last().is_some_and(|s| match s { S::Return(_) => true, S::If(_, a, b) => returns(a) && returns(b), _ => false })
}

fn try_one(seed: u64, count: &mut BTreeMap<String, usize>) {
    let mut m = Maker { d: Dice(seed.wrapping_mul(0xD1342543DE82EF95)), seen: vec![], names: 0, inputs: 0, fs: vec![], calls: false, only_short: false };
    let mut src = String::new();
    let mut more = |k: &str| *count.entry(k.into()).or_default() += 1;
    for i in 0..4 {
        m.calls = false;
        let mut f = m.function(&format!("f{i}"));
        let all = inputs(&f.params);
        m.contract(&mut f, &all);
        let own = f_text(&f, &m.fs, &mut m.d);
        let whole = src.clone() + &own;
        let in_contract = format!("{:?}{:?}", f.requires, f.ensures).contains("Call(");
        let allowed: Vec<&Vec<i128>> = all.iter().filter(|a| holds(&f.requires, a, &f.params, &m.fs)).collect();
        let wrong = allowed.iter().find_map(|a| run(&f, a, &m.fs).err().map(|e| (a, e)));
        let right = !allowed.is_empty() && wrong.is_none();
        match arcproof::check(&whole) {
            Ok(_) => {
                assert!(right, "seed {seed}: WRONG THING PROVEN, fails with {wrong:?} ({} inputs allowed)\n{whole}", allowed.len());
                more(if m.calls { "proven, with calls" } else { "proven" });
                if in_contract { more("proven, with a call in the contract"); }
                src = whole;
                m.fs.push(f);
            }
            Err(p) if p.iter().all(|p| p.code == "AP0390") => more("gave up"),
            Err(p) => {
                assert!(p[0].code >= "AP0300", "seed {seed}: not ArcProof? {p:?}\n{whole}");
                assert!(p.iter().all(|p| p.code != "AP0391"), "seed {seed}: {p:?}\n{whole}");
                assert!(m.calls || !right, "seed {seed}: RIGHT THING REFUSED {p:?}\n{whole}");
                more(match (m.calls, right) { (false, _) => "refused and wrong", (true, false) => "refused and wrong, with calls", _ => "refused but never wrong, with calls" });
            }
        }
    }
    // A `main` that calls what is there. It has one run.
    m.seen.clear();
    m.names = 0;
    m.calls = false;
    let n = 2 + m.d.roll(4);
    let body_ = m.statements(n, 2, None);
    let main = F { short: false, name: "main".into(), params: vec![], result: None, requires: vec![], ensures: vec![], body: body_, names: m.names };
    let whole = src + &f_text(&main, &m.fs, &mut m.d);
    let ran = body(&main, &[], &m.fs);
    match arcproof::check(&whole) {
        Ok(_) => { assert!(ran.is_ok(), "seed {seed}: WRONG THING PROVEN, main fails with {ran:?}\n{whole}"); more("main proven") }
        Err(p) => {
            assert!(p[0].code >= "AP0300" && p.iter().all(|p| p.code != "AP0391"), "seed {seed}: {p:?}\n{whole}");
            assert!(m.calls || ran.is_err() || p.iter().any(|p| p.code == "AP0390"), "seed {seed}: RIGHT THING REFUSED {p:?}\n{whole}");
            more("main refused");
        }
    }
}

#[test]
fn every_input_agrees() {
    let number = |k: &str, n: u64| std::env::var(k).map_or(n, |v| v.parse().unwrap());
    let (from, programs, threads) = (number("ARCPROOF_FROM", 1), number("ARCPROOF_PROGRAMS", 300), number("ARCPROOF_THREADS", 4));
    let counts: Vec<BTreeMap<String, usize>> = std::thread::scope(|s| {
        let all: Vec<_> = (0..threads).map(|t| s.spawn(move || {
            let mut c = BTreeMap::new();
            (from..from + programs).filter(|n| n % threads == t).for_each(|n| try_one(n, &mut c));
            c
        })).collect();
        all.into_iter().map(|t| t.join().unwrap()).collect()
    });
    let mut sum = BTreeMap::<String, usize>::new();
    counts.into_iter().flatten().for_each(|(k, n)| *sum.entry(k).or_default() += n);
    println!("{sum:#?}");
    assert!(sum["proven"] > 100 && sum["proven, with calls"] > 20 && sum["proven, with a call in the contract"] > 10);
}
