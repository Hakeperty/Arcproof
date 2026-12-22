//! Random programs with arrays. What is proven must be true on every input tried, an example that is shown must really go
//! wrong, and the program that is built must print what the interpreter prints.

#[path = "support/interp.rs"]
mod interp;
#[path = "support/paste.rs"]
mod paste;
#[path = "support/rust.rs"]
mod rust;

use arcproof::ast::*;
use arcproof::{check, x86};
use interp::Machine;
use std::collections::BTreeMap;
use std::process::Command;

struct Dice(u64);
impl Dice {
    fn roll(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) % n
    }
    fn pick<T: Clone>(&mut self, all: &[T]) -> T {
        all[self.roll(all.len() as u64) as usize].clone()
    }
}

const ELEMENTS: [&str; 5] = ["u8", "i8", "i32", "u16", "bool"];

/// Everything here has elements of one type, so that most of what it writes has the right types.
struct Writer {
    d: Dice,
    of: &'static str,
    /// Arrays that can be seen: the name, its length as text (a number, or `a.len`), and whether it can be changed.
    arrays: Vec<(String, String, bool)>,
    /// Numbers of type i64, each with whether it can be changed.
    numbers: Vec<(String, bool)>,
    made: usize,
    /// Functions from an array of any length and a number to an array of the same length.
    earlier: Vec<String>,
    /// Names of blocks that have ended. They can be used again, for anything.
    gone: Vec<String>,
}

impl Writer {
    fn new(seed: u64) -> Writer {
        Writer { d: Dice(seed), of: "u8", arrays: Vec::new(), numbers: Vec::new(), made: 0, earlier: Vec::new(), gone: Vec::new() }
    }

    fn name(&mut self, start: &str) -> String {
        if !self.gone.is_empty() && self.d.roll(2) == 0 {
            let n = self.d.roll(self.gone.len() as u64) as usize;
            return self.gone.remove(n);
        }
        self.made += 1;
        format!("{start}{}", self.made)
    }

    fn array(&mut self) -> (String, String, bool) {
        let all = self.arrays.clone();
        self.d.pick(&all)
    }

    fn length(a: &(String, String, bool)) -> String {
        if a.1.ends_with("len") { format!("({}.len as i64)", a.0) } else { a.1.clone() }
    }

    /// A place, mostly inside.
    fn place(&mut self, a: &(String, String, bool)) -> String {
        let n = self.d.roll(5);
        match self.d.roll(8) {
            0 => n.to_string(),
            1 => format!("{} - {}", Self::length(a), 1 + self.d.roll(2)),
            2 => { let i = self.d.pick(&self.numbers.clone()).0; format!("{i} {} 1", self.d.pick(&["+", "-"])) }
            3 => { let i = self.d.pick(&self.numbers.clone()).0; format!("{} - 1 - {i}", Self::length(a)) }
            _ => self.d.pick(&self.numbers.clone()).0,
        }
    }

    fn element(&mut self) -> String {
        match self.d.roll(5) {
            0 | 1 if self.of == "bool" => self.d.pick(&["true", "false"]).into(),
            0 | 1 => self.d.roll(4).to_string(),
            2 if self.of != "bool" => { let i = self.d.pick(&self.numbers.clone()).0; format!("(if {i} > 0 and {i} < 9 {{ {i} as {} }} else {{ 0 }})", self.of) }
            _ => { let a = self.array(); let i = self.place(&a); format!("{}[{i}]", a.0) }
        }
    }

    fn compare(&mut self, x: &str, y: &str) -> String {
        let op = if self.of == "bool" { self.d.pick(&["==", "!="]) } else { self.d.pick(&["==", "<=", "<", "!=", "=="]) };
        format!("{x} {op} {y}")
    }

    /// One-line functions that contracts call.
    fn short_ones(&self) -> String {
        "fn at(a: [T], k: u64) -> (r: T) requires 0 <= k < a.len = a[k];
fn has(a: [T], k: u64, v: T) -> (r: bool) = 0 <= k and k < a.len and a[k] == v;
fn ends(a: [T], b: [T]) -> (r: bool) requires a.len > 0 and b.len > 0 = a[0] == b[b.len - 1];
".replace('T', self.of)
    }

    fn call(&mut self) -> String {
        let (a, b, c) = (self.array().0, self.array().0, self.constant());
        let n = self.d.pick(&self.numbers.clone()).0;
        match self.d.roll(6) {
            0 => format!("has({a}, {n}, {c})"),
            1 => format!("at({a}, {n}) == {c}"),
            2 => format!("(0 < {n} and {n} < {a}.len implies at({a}, {n} - 1) == {c})"),
            3 => format!("ends({a}, {b})"),
            4 => format!("ends({a}, [{c}; a.len])"),
            _ => { let i = self.name("i"); format!("(forall {i} in 0..{a}.len: ends({b}, [{c}; 3]) or {a}[{i}] == {c})") }
        }
    }

    /// A `forall` for a contract, mostly about places that exist.
    fn forall(&mut self) -> String {
        if self.d.roll(5) == 0 {
            return self.call();
        }
        let (a, i) = (self.array(), self.name("i"));
        let n = self.d.pick(&self.numbers.clone()).0;
        let long = format!("{}.len", a.0);
        let (lo, hi) = match self.d.roll(7) {
            0 => ("0".into(), n),
            1 => (n, long.clone()),
            2 => ("1".into(), long.clone()),
            3 => ("0".into(), format!("{long} - 1")),
            _ => ("0".into(), long.clone()),
        };
        let here = format!("{}[{i}]", a.0);
        let test = match self.d.roll(9) {
            0 if self.of != "bool" => self.compare(&here, &format!("{i}")),
            1 => { let e = self.element().split("as i64)").collect::<Vec<_>>().concat(); if e.contains(" as ") || e.contains('(') { self.compare(&here, &here) } else { self.compare(&here, &e) } }
            2 => { let b = self.array().0; self.compare(&here, &format!("{b}[{i}]")) }
            3 => self.compare(&here, &format!("{}[{long} - 1 - {i}]", a.0)),
            4 => { let c = self.constant(); format!("({i} % 2 == 0 implies {})", self.compare(&here, &c)) }
            5 => {
                let j = self.name("j");
                let t = self.compare(&here, &format!("{}[{j}]", a.0));
                return format!("(forall {i} in {lo}..{hi}, {j} in {i}..{hi}: {t})");
            }
            6 => { let n = self.d.pick(&self.numbers.clone()).0; let c = self.constant(); format!("({i} != {n} implies {})", self.compare(&here, &c)) }
            _ => { let c = self.constant(); self.compare(&here, &c) }
        };
        format!("(forall {i} in {lo}..{hi}: {test})")
    }

    fn constant(&mut self) -> String {
        if self.of == "bool" { self.d.pick(&["true", "false"]).into() } else { self.d.roll(3).to_string() }
    }

    fn test(&mut self, contract: bool) -> String {
        match self.d.roll(6) {
            0 | 1 if contract => self.forall(),
            2 if contract => format!("not {}", self.forall()),
            3 if contract => { let n = self.d.pick(&self.numbers.clone()).0; format!("({n} > 1 implies {})", self.forall()) }
            0 | 1 if !contract => { let (x, y) = (self.element(), self.element()); self.compare(&x, &y) }
            _ => { let n = self.d.pick(&self.numbers.clone()).0; let k = self.d.roll(5); format!("{n} {} {k}", self.d.pick(&["<", ">", "==", "<="])) }
        }
    }

    fn block(&mut self, count: u64, depth: u32) -> String {
        let (outside, places, mut out) = (self.numbers.len(), self.arrays.len(), String::new());
        for _ in 0..count {
            let open: Vec<_> = self.arrays.iter().filter(|a| a.2).cloned().collect();
            match self.d.roll(if depth == 0 { 5 } else { 8 }) {
                0 => {
                    let (a, x) = (self.array(), self.name("x"));
                    let v = match self.d.roll(4) {
                        0 => { let c = self.constant(); let n = if a.1.ends_with("len") { a.1.clone() } else { "5".into() }; format!("[{c}; {n}]") }
                        1 if !self.earlier.is_empty() => { let (f, n) = (self.d.pick(&self.earlier.clone()), self.d.pick(&self.numbers.clone()).0); format!("{f}({}, {n})", a.0) }
                        _ => a.0.clone(),
                    };
                    out += &format!("let mut {x}: [{}; {}] = {v};\n", self.of, a.1);
                    self.arrays.push((x, a.1, true));
                }
                1..=3 if !open.is_empty() => {
                    let a = self.d.pick(&open);
                    let (i, v) = (self.place(&a), self.element());
                    out += &if self.d.roll(3) > 0 { format!("if 0 <= {i} and {i} < {} {{ {}[{i}] = {v}; }}\n", Self::length(&a), a.0) } else { format!("{}[{i}] = {v};\n", a.0) };
                }
                4 if !open.is_empty() => {
                    let a = self.d.pick(&open);
                    let same: Vec<_> = self.arrays.iter().filter(|b| b.1 == a.1).cloned().collect();
                    let b = self.d.pick(&same).0;
                    let n = self.d.pick(&self.numbers.clone()).0;
                    out += &match self.d.roll(3) {
                        0 if !self.earlier.is_empty() => format!("{} = {}({b}, {n});\n", a.0, self.d.pick(&self.earlier.clone())),
                        1 => { let c = self.d.pick(&same).0; format!("{} = if {n} > 2 {{ {b} }} else {{ {c} }};\n", a.0) }
                        _ => format!("{} = {b};\n", a.0),
                    };
                }
                _ if depth == 0 => {}
                5 | 6 => {
                    // A loop over an array, which says something about the part that it has done.
                    let (a, k) = (self.array(), self.name("k"));
                    out += &format!("let mut {k}: i64 = 0;\n");
                    self.numbers.push((k.clone(), false));
                    out += &format!("while {k} < {}\ninvariant 0 <= {k} and {k} <= {}.len\n", Self::length(&a), a.0);
                    let c = self.constant();
                    let changes = a.2 && self.d.roll(4) > 0;
                    if changes {
                        let i = self.name("i");
                        out += &format!("invariant forall {i} in 0..{k}: {}[{i}] == {c}\n", a.0);
                    }
                    for _ in 0..self.d.roll(2) {
                        out += &format!("invariant {}\n", self.forall());
                    }
                    out += &format!("decreases {}.len - {k}\n{{\n", a.0);
                    let n = self.d.roll(2);
                    out += &self.block(n, depth - 1);
                    if changes {
                        out += &format!("{}[{k}] = {c};\n", a.0);
                    }
                    out += &format!("{k} = {k} + 1;\n}}\n");
                }
                _ => {
                    let (t, n, m) = (self.test(false), 1 + self.d.roll(2), self.d.roll(2));
                    let (x, y) = (self.block(n, depth.saturating_sub(1)), self.block(m, depth.saturating_sub(1)));
                    out += &format!("if {t} {{\n{x}}} else {{\n{y}}}\n");
                }
            }
        }
        self.gone.extend(self.numbers.drain(outside..).map(|n| n.0));
        self.gone.extend(self.arrays.drain(places..).map(|a| a.0));
        out
    }

    /// A function that takes an array and a number, and gives an array of the same length.
    fn function(&mut self, name: &str) -> String {
        self.gone.clear();
        if self.earlier.is_empty() {
            self.of = self.d.pick(&ELEMENTS);
        }
        let any = self.d.roll(3) > 0 || name != "f";
        let long = if any { "a.len" } else { "5" };
        self.arrays = vec![("a".into(), long.into(), false)];
        self.numbers = vec![("n".into(), false)];
        let mut out = format!("fn {name}(a: [{}{}], n: i64) -> (r: [{}; {long}])\n", self.of, if any { "" } else { "; 5" }, self.of);
        out += "requires a.len > 1 and 0 <= n and n < a.len\n";
        if self.d.roll(2) == 0 {
            out += &format!("requires {}\n", self.test(true));
        }
        self.arrays.push(("r".into(), long.into(), false));
        for _ in 0..self.d.roll(3) {
            out += &format!("ensures {}\n", self.test(true));
        }
        self.arrays.pop();
        let count = 1 + self.d.roll(4);
        let start = if self.d.roll(3) > 0 { self.arrays.push(("r".into(), long.into(), true)); "let mut r = a;\n" } else { "" };
        let body = self.block(count, 2);
        let r = if start.is_empty() || self.d.roll(8) == 0 { "a" } else { "r" };
        out + &format!("{{\n{start}{body}return {r};\n}}\n")
    }
}

fn input(d: &mut Dice, of: Ty, n: usize) -> Vec<i128> {
    // Often in order or all the same, because contracts ask for that.
    let kind = d.roll(5);
    let first = d.roll(3) as i128;
    let mut all: Vec<i128> = (0..n).map(|i| match kind {
        0 => first,
        1 => i as i128,
        2 => first + i as i128,
        _ => d.roll(4) as i128 - if matches!(of, Ty::Num(true, _)) { d.roll(2) as i128 } else { 0 },
    }).collect();
    if of == Ty::Bool {
        all.iter_mut().for_each(|x| *x = (*x > 1) as i128);
    }
    all
}

/// The input that an example shows. An element that is not shown is the same as the nearest one before it that is, or else
/// as the first one that is.
fn shown(f: &Function, values: &[(String, String)], m: &mut Machine) -> Option<Vec<i128>> {
    let number = |v: &str| match v { "true" => 1, "false" => 0, n => n.parse().unwrap() };
    let get = |n: &str| values.iter().find(|v| v.0 == n).map(|v| number(&v.1));
    f.params.iter().map(|(n, ty, _)| match ty {
        Ty::Array(_, len) => {
            let len = match len { Length::Fixed(n) => *n as i128, _ => get(&format!("{n}.len")).unwrap() };
            if len > 5000 {
                return None;
            }
            let mut last = values.iter().find(|v| v.0.starts_with(&format!("{n}["))).map_or(0, |v| number(&v.1));
            let all = (0..len).map(|i| { last = get(&format!("{n}[{i}]")).unwrap_or(last); last }).collect();
            Some(m.array(all))
        }
        _ => Some(get(n).unwrap()),
    }).collect()
}

fn programs(least: u64) -> u64 {
    std::env::var("ARCPROOF_PROGRAMS").map_or(least, |n| n.parse().unwrap())
}

#[test]
fn proven_is_true_and_examples_are_real() {
    let (mut proven, mut runs, mut refused, mut real, mut large) = (0, 0u64, 0, 0, 0);
    let (mut last, mut slow) = (BTreeMap::<String, u32>::new(), 0u128);
    let mut good: Vec<(&'static str, String)> = Vec::new();
    for seed in 1..=programs(2_500) {
        let mut w = Writer::new(seed.wrapping_mul(0x9E3779B97F4A7C15));
        let mut src = String::new();
        // Sometimes with a function that is already proven, to call.
        if !good.is_empty() && w.d.roll(3) == 0 {
            let (of, g) = w.d.pick(&good);
            (w.of, src) = (of, g);
            w.earlier.push("g".into());
        }
        let with = !src.is_empty();
        let own = w.function("f");
        if !with {
            src = w.short_ones();
        }
        src += &own;
        let start = std::time::Instant::now();
        let mut answer = check(&src);
        if let Some(better) = answer.as_ref().err().and_then(|p| paste::paste(&src, p)) {
            answer = check(&better);
            assert!(answer.is_ok(), "seed {seed}: the offered invariants are not enough: {answer:?}\n{better}");
            src = better;
        }
        slow = slow.max(start.elapsed().as_millis());
        match answer {
            Ok(program) => {
                proven += 1;
                let mut m = Machine::new(&program);
                let f = m.functions["f"];
                for _ in 0..150 {
                    m.arrays.clear();
                    let Ty::Array(of, n) = f.params[0].1 else { unreachable!() };
                    let n = match n { Length::Fixed(n) => n as usize, _ => 2 + w.d.roll(6) as usize };
                    let a = input(&mut w.d, of.ty(), n);
                    let args = vec![m.array(a), w.d.roll(n as u64) as i128];
                    m.passes = 1_000_000;
                    if m.allows(f, &args) {
                        runs += 1;
                        if let Err(e) = m.call(f, &args) {
                            panic!("seed {seed}: proven, but f({:?}, {}) fails with {e:?}\n{src}", m.arrays[0], args[1]);
                        }
                    }
                }
                if !with && src.contains("fn f(a: [") && !src.contains("; 5], n") && src.contains("ensures") && good.len() < 300 {
                    good.push((w.of, src.replacen("fn f(", "fn g(", 1)));
                }
            }
            Err(problems) => {
                for p in &problems {
                    *last.entry(p.code.into()).or_default() += 1;
                    assert_ne!(p.code, "AP0391", "seed {seed}: {p:?}\n{src}");
                }
                if problems[0].code < "AP0300" {
                    if ["AP0001", "AP0103"].contains(&problems[0].code) { println!("seed {seed}: {:?}\n{src}", problems[0]); }
                    continue;
                }
                refused += 1;
                let mut program = arcproof::parser::parse(&src).unwrap();
                arcproof::types::check(&mut program).unwrap();
                let mut m = Machine::new(&program);
                let f = m.functions["f"];
                for p in problems.iter().filter(|p| !p.values.is_empty()) {
                    m.arrays.clear();
                    let Some(args) = shown(f, &p.values, &mut m) else { large += 1; continue };
                    // A question about the places in a contract comes before what the contract says, so the input may not meet it.
                    let allowed = m.allows(f, &args);
                    if p.unsure || own.contains("g(") || problems[0].code == "AP0311" && !allowed {
                        continue;
                    }
                    let end = m.call(f, &args);
                    if m.too_big {
                        large += 1;
                        m.too_big = false;
                        continue;
                    }
                    assert!(allowed, "seed {seed}: the example is not a possible input: {p:?}\n{src}");
                    let in_ensures = src.lines().nth(p.pos.0 as usize - 1).unwrap().starts_with("ensures");
                    if p.code == "AP0311" && in_ensures && end.as_ref().map_or_else(|e| problems.iter().any(|q| q.code == e.0), |_| true) {
                        // Such a place is asked for every result there can be, and this body does not give that one, or fails
                        // before it for another reason that has been said too.
                        continue;
                    }
                    // The place was wrong first, and that has been said too.
                    if end == Err(("AP0311", end.err().map_or(p.pos, |e| e.1))) && problems[0].code == "AP0311" {
                        continue;
                    }
                    assert_eq!(end.map_err(|e| e.0), Err(p.code), "seed {seed}: this should fail: {p:?}\n{src}");
                    real += 1;
                }
            }
        }
    }
    println!("{proven} proven and run {runs} times, {refused} refused with {real} examples that fail, {large} too large for this test, the slowest took {slow} ms\n{last:?}");
    assert!(proven > 300 && real > 300);
}

/// The program that is built must print what the interpreter prints, and so must the same program in Rust.
#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn the_built_program_does_the_same() {
    let dir = std::env::temp_dir().join(format!("arcproof-arrays-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let mut lines = 0;
    for part in 0..programs(6) {
        let mut w = Writer::new((part + 99).wrapping_mul(0xD1342543DE82EF95));
        let (mut src, mut found) = (String::new(), 0);
        let mut main = String::from("fn main() {\n");
        w.of = ELEMENTS[part as usize % ELEMENTS.len()];
        src += &w.short_ones();
        while found < 25 {
            let name = format!("f{found}");
            // Only what is said about them is known about earlier functions, so few that use them are proven.
            let before = w.earlier.clone();
            let kept = w.of;
            if before.is_empty() { w.earlier.push("none".into()); }
            let mut f = w.function(&name);
            w.of = kept;
            w.earlier = before;
            if f.contains("none(") { continue }
            if let Some(better) = check(&(src.clone() + &f)).err().and_then(|p| paste::paste(&(src.clone() + &f), &p)) {
                f = better[src.len()..].to_string() + "\n";
            }
            let Ok(program) = check(&(src.clone() + &f)) else { continue };
            let mut m = Machine::new(&program);
            for _ in 0..8 {
                let g = m.functions[name.as_str()];
                let Ty::Array(of, _) = g.params[0].1 else { unreachable!() };
                let n = 2 + w.d.roll(5) as usize;
                let a = input(&mut w.d, of.ty(), n);
                let args = vec![m.array(a.clone()), w.d.roll(n as u64) as i128];
                m.passes = 1_000_000;
                if m.allows(g, &args) && m.call(g, &args).is_ok() {
                    let list: Vec<String> = a.iter().map(|x| if of == Flat::Bool { (*x == 1).to_string() } else { x.to_string() }).collect();
                    // `v = f(v, n)` twice: the first may work in the place of v, and the old one must not notice.
                    main += &format!("let mut v{lines}: [{}; {n}] = [{}];\nlet old{lines} = v{lines};\nv{lines} = {name}(v{lines}, {});\nlet two{lines} = {name}(old{lines}, {});\n", of.ty(), list.join(", "), args[1], args[1]);
                    main += &format!("print(\"{name}\"{});\n", (0..n).map(|i| format!(", \" \", v{lines}[{i}], \" \", old{lines}[{i}], \" \", two{lines}[{i}]")).collect::<String>());
                    lines += 1;
                }
            }
            src += &f;
            if f.contains("ensures") { w.earlier.push(name); }
            found += 1;
        }
        let whole = src + &main + "}\n";
        let program = check(&whole).unwrap_or_else(|p| panic!("{p:?}\n{whole}"));
        let mut m = Machine::new(&program);
        m.passes = u64::MAX;
        m.call(m.functions["main"], &[]).unwrap();
        let own = dir.join(format!("own{part}"));
        std::fs::write(&own, x86::linux(&program)).unwrap();
        std::fs::set_permissions(&own, std::os::unix::fs::PermissionsExt::from_mode(0o755)).unwrap();
        let ran = Command::new(&own).output().unwrap();
        assert!(ran.status.success(), "{:?}\n{whole}", ran.status);
        assert_eq!(String::from_utf8(ran.stdout).unwrap(), m.printed, "{whole}");
        let (code, exe) = (dir.join("p.rs"), dir.join("p"));
        std::fs::write(&code, rust::rust(&program)).unwrap();
        let r = Command::new("rustc").current_dir(&dir).args(["--edition=2021", "-Coverflow-checks=on", "p.rs", "-o"]).arg(&exe).output().unwrap();
        assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
        assert_eq!(String::from_utf8(Command::new(&exe).output().unwrap().stdout).unwrap(), m.printed);
    }
    std::fs::remove_dir_all(&dir).unwrap();
    println!("{lines} results compared");
    assert!(lines > 200);
}
