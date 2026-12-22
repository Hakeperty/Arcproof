//! Random programs. What is proven must be true on every input tried, and what is refused must really go wrong.

#[path = "support/interp.rs"]
mod interp;
#[path = "support/paste.rs"]
mod paste;
#[path = "support/rust.rs"]
mod rust;

use arcproof::ast::*;
use arcproof::{check, x86};
use interp::Machine;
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

const TYPES: [&str; 8] = ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64"];

struct Writer {
    d: Dice,
    names: Vec<(String, String, bool)>,
    made: usize,
    /// name, parameter types, result type
    earlier: Vec<(String, Vec<String>, String)>,
    loops: bool,
}

impl Writer {
    fn limit(&mut self, ty: &str) -> i128 {
        let (lo, hi) = Ty::named(ty).unwrap().range();
        let (lo, hi): (i128, i128) = (lo.to_string().parse().unwrap(), hi.to_string().parse().unwrap());
        let small = self.d.roll(12) as i128;
        match self.d.roll(8) { 0 => hi - small, 1 => lo + small, 2 => hi / 2, 3 | 4 if lo < 0 => -small, _ => small }
    }

    fn named(&mut self, ty: &str) -> Option<String> {
        let all: Vec<String> = self.names.iter().filter(|n| n.1 == ty).map(|n| n.0.clone()).collect();
        if all.is_empty() { None } else { Some(self.d.pick(&all)) }
    }

    fn number(&mut self, ty: &str, depth: u32, contract: bool) -> String {
        match self.d.roll(if depth == 0 { 4 } else { 12 }) {
            0..=2 => self.named(ty).unwrap_or_else(|| "7".into()),
            3 => self.limit(ty).to_string(),
            4 if self.d.roll(2) == 0 => format!("(if {} {{ {} }} else {{ {} }})", self.yes_no(1, contract), self.number(ty, depth - 1, contract), self.number(ty, depth - 1, contract)),
            4 | 5 => format!("({} + {})", self.number(ty, depth - 1, contract), self.number(ty, depth - 1, contract)),
            6 => format!("({} - {})", self.number(ty, depth - 1, contract), self.number(ty, depth - 1, contract)),
            7 if self.d.roll(2) == 0 => format!("({} * {})", self.number(ty, depth - 1, contract), self.number(ty, depth - 1, contract)),
            8 if !contract => { let op = self.d.pick(&["/", "%"]); format!("({} {op} {})", self.number(ty, depth - 1, false), self.number(ty, 0, false)) }
            7 => { let n = self.d.roll(5) as i128 - if ty.starts_with('i') { 2 } else { 0 }; format!("({} * {n})", self.number(ty, depth - 1, contract)) }
            8 | 9 => {
                let n = self.d.pick(if ty.starts_with('i') { &[1, 2, 3, 7, 10, -1, -2, -5] } else { &[1, 2, 3, 7, 10, 16, 100, 5] });
                let op = self.d.pick(&["/", "%"]);
                format!("({} {op} {n})", self.number(ty, depth - 1, contract))
            }
            10 if !contract => {
                let from = self.d.pick(&TYPES);
                format!("({} as {ty})", self.named(from).unwrap_or_else(|| "3".into()))
            }
            11 if !contract => {
                let all: Vec<_> = self.earlier.iter().filter(|f| f.2 == ty).cloned().collect();
                if all.is_empty() {
                    return self.number(ty, depth - 1, contract);
                }
                let f = self.d.pick(&all);
                let args: Vec<String> = f.1.iter().map(|t| if t == "bool" { self.yes_no(0, false) } else { self.number(t, 0, false) }).collect();
                format!("{}({})", f.0, args.join(", "))
            }
            _ => self.number(ty, depth - 1, contract),
        }
    }

    fn yes_no(&mut self, depth: u32, contract: bool) -> String {
        match self.d.roll(if depth == 0 { 4 } else { 9 }) {
            0 => self.named("bool").unwrap_or_else(|| "true".into()),
            4 | 5 => {
                let op = self.d.pick(if contract { &["and", "or", "implies"] } else { &["and", "or", "and"] });
                format!("({} {op} {})", self.yes_no(depth - 1, contract), self.yes_no(depth - 1, contract))
            }
            6 => format!("(not {})", self.yes_no(depth - 1, contract)),
            7 => { let op = self.d.pick(&["==", "!="]); format!("({} {op} {})", self.yes_no(depth - 1, contract), self.yes_no(depth - 1, contract)) }
            _ => {
                let all: Vec<String> = self.names.iter().filter(|n| n.1 != "bool").map(|n| n.1.clone()).collect();
                let ty = if all.is_empty() { "i32".into() } else { self.d.pick(&all) };
                let op = self.d.pick(&["<", "<=", ">", ">=", "==", "!="]);
                let depth = depth.min(1);
                format!("({} {op} {})", self.number(&ty, depth, contract), self.number(&ty, depth, contract))
            }
        }
    }

    fn value(&mut self, ty: &str, depth: u32) -> String {
        if ty == "bool" { self.yes_no(depth, false) } else { self.number(ty, depth, false) }
    }

    fn any_type(&mut self) -> String {
        if self.d.roll(6) == 0 { "bool".into() } else { self.d.pick(&TYPES).into() }
    }

    fn statements(&mut self, count: u64, depth: u32, result: &str) -> String {
        let (outside, mut out) = (self.names.len(), String::new());
        for _ in 0..count {
            match self.d.roll(if depth == 0 { 3 } else if self.loops { 8 } else { 5 }) {
                0 | 1 => {
                    let ty = self.any_type();
                    let v = self.value(&ty, 2);
                    self.made += 1;
                    let name = format!("x{}", self.made);
                    out += &format!("let mut {name}: {ty} = {v};\n");
                    self.names.push((name, ty, true));
                }
                2 => {
                    let all: Vec<_> = self.names.iter().filter(|n| n.2).cloned().collect();
                    if !all.is_empty() {
                        let n = self.d.pick(&all);
                        out += &format!("{} = {};\n", n.0, self.value(&n.1, 2));
                    }
                }
                5.. => out += &self.repeat(depth - 1, result),
                _ => {
                    let (test, n, m) = (self.yes_no(2, false), self.d.roll(3), self.d.roll(3));
                    let mut then = self.statements(n, depth - 1, result);
                    if self.d.roll(3) == 0 {
                        then += &format!("return {};\n", self.value(result, 1));
                    }
                    out += &format!("if {test} {{\n{then}}} else {{\n{}}}\n", self.statements(m, depth - 1, result));
                }
            }
        }
        self.names.truncate(outside);
        out
    }

    /// A loop that mostly makes sense: something counts, or gets smaller. The body can still spoil it, and so can a wrong invariant.
    fn repeat(&mut self, depth: u32, result: &str) -> String {
        let ty: String = self.d.pick(&TYPES).into();
        let (n, by) = (self.d.roll(3), 1 + self.d.roll(3) / 2);
        self.made += 1;
        let k = format!("k{}", self.made);
        let end = if self.d.roll(2) == 0 { self.named(&ty) } else { None }.unwrap_or_else(|| self.d.roll(20).to_string());
        let (start, mut test, step, down) = match self.d.roll(6) {
            0 => (end, format!("{k} > 0"), format!("{k} - {by}"), k.clone()),
            1 => (end, format!("{k} >= {by}"), format!("{k} - {by}"), k.clone()),
            2 => (end, format!("{k} > 1"), format!("{k} / 2"), k.clone()),
            3 => ("0".into(), format!("{k} <= {end}"), format!("{k} + {by}"), format!("{end} - {k}")),
            _ => ("0".into(), format!("{k} < {end}"), format!("{k} + {by}"), format!("{end} - {k}")),
        };
        let mut out = format!("let mut {k}: {ty} = {start};\n");
        // Nothing but the last line and strange bodies changes the counter.
        self.names.push((k.clone(), ty, self.d.roll(6) == 0));
        if self.d.roll(4) == 0 {
            test = format!("{test} and {}", self.yes_no(1, false));
        }
        out += &format!("while {test}\n");
        for _ in 0..self.d.roll(3) {
            out += &format!("invariant {}\n", match self.d.roll(3) { 0 => self.yes_no(1, true), 1 => format!("{k} >= 0"), _ => test.replace(" < ", " <= ").split(" and ").next().unwrap().into() });
        }
        let down = if self.d.roll(12) == 0 { self.number("i32", 1, true) } else { down };
        out += &format!("decreases {down}\n{{\n{}", self.statements(n, depth, result));
        if self.d.roll(25) > 0 {
            out += &format!("{k} = {step};\n");
        }
        out + "}\n"
    }

    fn function(&mut self, name: &str) -> String {
        self.names.clear();
        let params: Vec<String> = (0..1 + self.d.roll(3)).map(|_| self.any_type()).collect();
        for (i, ty) in params.iter().enumerate() {
            self.names.push((format!("p{i}"), ty.clone(), false));
        }
        let result = self.any_type();
        let shown: Vec<String> = self.names.iter().map(|n| format!("{}: {}", n.0, n.1)).collect();
        let mut out = format!("fn {name}({}) -> (r: {result})\n", shown.join(", "));
        // Keep some inputs small, or almost every calculation can go too far.
        for n in self.names.clone() {
            if n.1 != "bool" && self.d.roll(3) > 0 {
                out += &format!("requires {} <= {} and {} >= {}\n", n.0, 5 + self.d.roll(20), n.0, self.d.roll(3));
            }
        }
        if self.d.roll(4) == 0 {
            out += &format!("requires {}\n", self.yes_no(1, true));
        }
        self.names.push(("r".into(), result.clone(), false));
        for _ in 0..self.d.roll(3) {
            out += &format!("ensures {}\n", self.yes_no(2, true));
        }
        self.names.pop();
        let count = self.d.roll(5);
        out += &format!("{{\n{}return {};\n}}\n", self.statements(count, 2, &result), self.value(&result, 2));
        self.earlier.push((name.into(), params, result));
        out
    }
}

fn some_inputs(d: &mut Dice, f: &Function) -> Vec<i128> {
    f.params.iter().map(|(_, ty, _)| {
        if *ty == Ty::Bool {
            return d.roll(2) as i128;
        }
        let (lo, hi) = ty.range();
        let (lo, hi): (i128, i128) = (lo.to_string().parse().unwrap(), hi.to_string().parse().unwrap());
        match d.roll(6) { 0 => lo + d.roll(3) as i128, 1 => hi - d.roll(3) as i128, 2 if lo < 0 => -(d.roll(30) as i128), _ => d.roll(30) as i128 }
    }).collect()
}

#[test]
fn proven_is_true_and_refused_is_false() {
    let (mut proven, mut runs, mut refused, mut shown, mut late, mut open, mut skipped) = (0, 0, 0, 0, 0, 0, 0);
    let mut good: Vec<String> = Vec::new();
    let mut last = std::collections::BTreeMap::<String, u32>::new();
    // ARCPROOF_PROGRAMS=1000000 tries more.
    for seed in 1..=std::env::var("ARCPROOF_PROGRAMS").map_or(12_000u64, |n| n.parse().unwrap()) {
        let mut w = Writer { d: Dice(seed.wrapping_mul(0x9E3779B97F4A7C15)), names: Vec::new(), made: 0, earlier: Vec::new(), loops: false };
        // Sometimes with a function that is already proven, to call.
        let mut src = String::new();
        let with = !good.is_empty() && w.d.roll(2) == 0;
        if with {
            let g = w.d.pick(&good);
            let parsed = arcproof::parser::parse(&g).unwrap();
            w.earlier.push(("g".into(), parsed[0].params.iter().map(|p| p.1.to_string()).collect(), parsed[0].result.as_ref().unwrap().1.to_string()));
            src = g;
        }
        let own = w.function("f");
        src += &own;
        match check(&src) {
            Ok(program) => {
                proven += 1;
                let mut m = Machine::new(&program);
                let f = m.functions["f"];
                for _ in 0..300 {
                    let args = some_inputs(&mut w.d, f);
                    m.too_big = false;
                    if m.allows(f, &args) {
                        runs += 1;
                        let end = m.call(f, &args);
                        if m.too_big {
                            skipped += 1;
                        } else if let Err(e) = end {
                            panic!("seed {seed}: proven, but f({args:?}) fails with {e:?}\n{src}");
                        }
                    }
                }
                if !with {
                    good.push(own.replacen("fn f(", "fn g(", 1));
                }
            }
            Err(problems) => {
                for p in &problems {
                    *last.entry(p.code.into()).or_default() += 1;
                    assert_ne!(p.code, "AP0391", "seed {seed}: {p:?}\n{src}");
                    if p.code == "AP0392" {
                        open += 1;
                    }
                    if p.code == "AP0390" {
                        late += 1;
                        println!("seed {seed}: gave up\n{src}");
                    }
                }
                if problems[0].code < "AP0300" {
                    continue;
                }
                refused += 1;
                // The values shown have to make exactly this go wrong. After a call that is not certain: they may be values
                // that the called function never gives, but that its contract allows.
                let mut program = arcproof::parser::parse(&src).unwrap();
                arcproof::types::check(&mut program).unwrap();
                let mut m = Machine::new(&program);
                let f = m.functions["f"];
                for p in problems.iter().filter(|p| !p.values.is_empty()) {
                    let args: Vec<i128> = f.params.iter().map(|q| {
                        let v = &p.values.iter().find(|v| v.0 == q.0).unwrap().1;
                        match v.as_str() { "true" => 1, "false" => 0, n => n.parse().unwrap() }
                    }).collect();
                    m.too_big = false;
                    let (allowed, end) = (m.allows(f, &args), m.call(f, &args));
                    if m.too_big {
                        skipped += 1;
                        continue;
                    }
                    assert!(allowed, "seed {seed}: the example {args:?} is not a possible input\n{src}");
                    if !own.contains("g(") {
                        assert_eq!(end, Err((p.code, p.pos)), "seed {seed}: f({args:?}) should fail: {p:?}\n{src}");
                        shown += 1;
                    }
                }
            }
        }
    }
    println!("{proven} proven and run {runs} times, {refused} refused with {shown} examples that fail, {late} given up, {open} not settled, {skipped} too large for this test\n{last:?}");
    assert!(proven > 1000 && shown > 1000);
    assert_eq!(late, 0);
    // Only products of two variables, or dividing by one, may stay open, and rarely.
    assert!(open * 50 < refused, "{open} of {refused} not settled");
}

/// The loop that has something at this place in its invariants or `decreases`, and whether another loop is inside it.
fn loop_at(block: &Block, pos: Pos) -> Option<(&Stmt, bool)> {
    fn has(e: &Expr, pos: Pos) -> bool {
        e.pos == pos || matches!(&e.kind, ExprKind::Two(Op::And, a, b) if has(a, pos) || has(b, pos))
    }
    fn any(b: &Block) -> bool {
        b.iter().any(|s| match &s.kind { StmtKind::While { .. } => true, StmtKind::If(_, a, b) => any(a) || any(b), _ => false })
    }
    block.iter().find_map(|s| match &s.kind {
        StmtKind::While { invariants, decreases, body, .. } => {
            if decreases.pos == pos || invariants.iter().any(|e| has(e, pos)) { Some((s, any(body))) } else { loop_at(body, pos) }
        }
        StmtKind::If(_, a, b) => loop_at(a, pos).or_else(|| loop_at(b, pos)),
        _ => None,
    })
}

fn as_number(v: &str) -> i128 {
    match v { "true" => 1, "false" => 0, n => n.parse().unwrap() }
}

/// Loops: what is proven holds and ends, also with invariants that the compiler offered. A pass that is shown really goes wrong.
#[test]
fn proven_loops_hold_and_end() {
    let (mut proven, mut offered, mut runs, mut passes, mut long, mut refused, mut shown, mut late, mut open) = (0, 0, 0u64, 0u64, 0, 0, 0, 0, 0);
    let mut last = std::collections::BTreeMap::<String, u32>::new();
    const PASSES: u64 = 2_000;
    for seed in 1..=std::env::var("ARCPROOF_PROGRAMS").map_or(12_000u64, |n| n.parse().unwrap()) {
        let mut w = Writer { d: Dice(seed.wrapping_mul(0xA0761D6478BD642F)), names: Vec::new(), made: 0, earlier: Vec::new(), loops: true };
        let src = w.function("f");
        if !src.contains("while") {
            continue;
        }
        let (src, answer) = match check(&src) {
            Err(p) => match paste::paste(&src, &p) {
                Some(better) => {
                    offered += 1;
                    let answer = check(&better);
                    assert!(answer.is_ok(), "seed {seed}: the offered invariants are not enough: {answer:?}\n{better}");
                    (better, answer)
                }
                None => (src, Err(p)),
            },
            ok => (src, ok),
        };
        match answer {
            Ok(program) => {
                proven += 1;
                let mut m = Machine::new(&program);
                let f = m.functions["f"];
                for _ in 0..200 {
                    let args = some_inputs(&mut w.d, f);
                    if m.allows(f, &args) {
                        m.passes = PASSES;
                        match m.call(f, &args) {
                            Ok(_) => { runs += 1; passes += PASSES - m.passes }
                            // So far every pass did what was proven, and `decreases` still gets smaller.
                            Err((interp::LONG, _)) => long += 1,
                            Err(e) => panic!("seed {seed}: proven, but f({args:?}) fails with {e:?}\n{src}"),
                        }
                    }
                }
            }
            Err(problems) => {
                let mut program = arcproof::parser::parse(&src).unwrap();
                if arcproof::types::check(&mut program).is_err() {
                    continue;
                }
                refused += 1;
                let mut m = Machine::new(&program);
                let f = m.functions["f"];
                for p in &problems {
                    *last.entry(p.code.into()).or_default() += 1;
                    assert_ne!(p.code, "AP0391", "seed {seed}: {p:?}\n{src}");
                    if p.code == "AP0392" {
                        open += 1;
                    }
                    if p.code == "AP0390" {
                        late += 1;
                        println!("seed {seed}: gave up\n{src}");
                    }
                    if p.values.is_empty() {
                        continue;
                    }
                    let mut names: interp::Names = p.values.iter().map(|(n, v)| (n.clone(), as_number(v))).collect();
                    let inputs: interp::Names = f.params.iter().map(|q| names.iter().find(|v| v.0 == q.0).unwrap().clone()).collect();
                    let args: Vec<i128> = inputs.iter().map(|i| i.1).collect();
                    assert!(m.allows(f, &args), "seed {seed}: the example {args:?} is not a possible input\n{src}");
                    m.passes = PASSES;
                    if !p.unsure {
                        assert_eq!(m.call(f, &args), Err((p.code, p.pos)), "seed {seed}: f({args:?}) should fail: {p:?}\n{src}");
                        shown += 1;
                    } else if let ("AP0307" | "AP0308" | "AP0309", Some((s, false))) = (p.code, loop_at(&f.body, p.pos)) {
                        assert_eq!(m.pass(f, s, &mut names, &inputs), Err((p.code, p.pos)), "seed {seed}: this pass should fail: {p:?}\n{src}");
                        for (n, v) in &p.after {
                            assert_eq!(names.iter().find(|x| x.0 == *n).unwrap().1, as_number(v), "seed {seed}: {n} after the pass: {p:?}\n{src}");
                        }
                        shown += 1;
                    }
                }
            }
        }
    }
    println!("{proven} proven ({offered} with offered invariants) and run {runs} times with {passes} passes, {long} runs stopped after {PASSES} passes");
    println!("{refused} refused with {shown} examples that fail, {late} given up, {open} not settled\n{last:?}");
    assert!(proven > 1000 && offered > 100 && shown > 1000);
    assert_eq!(late, 0);
    // Only products of two variables, or dividing by one, may stay open, and rarely.
    assert!(open * 50 < refused, "{open} of {refused} not settled");
}

/// The program that is built must print what the interpreter prints.
#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn the_built_program_does_the_same() {
    compare(false);
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn the_built_program_does_the_same_with_loops() {
    compare(true);
}

fn compare(loops: bool) {
    let dir = std::env::temp_dir().join(format!("arcproof-test-{}-{loops}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (mut lines, mut passes) = (0, 0);
    for part in 0..6u64 {
        let mut w = Writer { d: Dice((part + 77).wrapping_mul(0xD1342543DE82EF95)), names: Vec::new(), made: 0, earlier: Vec::new(), loops };
        let (mut src, mut main, mut found) = (String::new(), String::from("fn main() {\nprint(\"{} \\\\ \\\" \\n\\t\u{e5}\u{1f43c}\");\n"), 0);
        while found < 40 {
            let name = format!("f{found}");
            let before = w.earlier.len();
            let mut f = w.function(&name);
            if loops {
                if !f.contains("while") {
                    w.earlier.truncate(before);
                    continue;
                }
                if let Some(better) = check(&f).err().and_then(|p| paste::paste(&f, &p)) {
                    f = better + "\n";
                }
            }
            let Ok(program) = check(&(src.clone() + &f)) else {
                w.earlier.truncate(before);
                continue;
            };
            let mut m = Machine::new(&program);
            for _ in 0..20 {
                let args = some_inputs(&mut w.d, m.functions[name.as_str()]);
                let g = m.functions[name.as_str()];
                m.passes = 1_000;
                if m.allows(g, &args) && (!loops || m.call(g, &args).is_ok()) {
                    passes += 1_000 - m.passes;
                    let shown: Vec<String> = args.iter().zip(&m.functions[name.as_str()].params).map(|(a, p)| if p.1 == Ty::Bool { (*a == 1).to_string() } else { a.to_string() }).collect();
                    main += &format!("print(\"{name} \", {name}({}));\n", shown.join(", "));
                    lines += 1;
                }
            }
            src += &f;
            found += 1;
        }
        let program = check(&(src + &main + "}\n")).unwrap_or_else(|p| panic!("{p:?}"));
        let mut m = Machine::new(&program);
        m.passes = u64::MAX;
        m.call(m.functions["main"], &[]).unwrap();
        // Our own machine code.
        let own = dir.join(format!("own{part}"));
        std::fs::write(&own, x86::linux(&program)).unwrap();
        std::fs::set_permissions(&own, std::os::unix::fs::PermissionsExt::from_mode(0o755)).unwrap();
        let ran = Command::new(&own).output().unwrap();
        assert!(ran.status.success(), "{:?}", ran.status);
        assert_eq!(String::from_utf8(ran.stdout).unwrap(), m.printed);
        // The same through Rust: if both tests of ours share a mistake about what a program means, this shows it.
        let (code, exe) = (dir.join("p.rs"), dir.join("p"));
        std::fs::write(&code, rust::rust(&program)).unwrap();
        let r = Command::new("rustc").current_dir(&dir).args(["--edition=2021", "-Coverflow-checks=on", "p.rs", "-o"]).arg(&exe).output().unwrap();
        assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
        assert_eq!(String::from_utf8(Command::new(&exe).output().unwrap().stdout).unwrap(), m.printed);
    }
    std::fs::remove_dir_all(&dir).unwrap();
    println!("{lines} results compared, after {passes} passes of loops");
    assert!(lines > 1000 && (!loops || passes > 1000));
}
