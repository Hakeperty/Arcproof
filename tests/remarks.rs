//! Remarks on proven programs. A remark has to be true: where it says that something never runs, nothing there can go wrong.

use arcproof::ast::Problem;
use arcproof::{check, remarks};

fn all(src: &str) -> Vec<Problem> {
    remarks(&check(src).unwrap_or_else(|p| panic!("{p:?}\n{src}")))
}

fn codes(src: &str) -> Vec<(&'static str, u32)> {
    all(src).iter().map(|p| (p.code, p.pos.0)).collect()
}

#[test]
fn what_is_probably_not_meant_gets_a_remark() {
    for (want, src) in [
        (vec![("AP0401", 1)], "fn f(a: i32) -> (r: i32) requires a > 0 ensures a < 0 implies r == 77 ensures r == 5 { return 5; }"),
        // The condition is about the result, and what the body does rules it out.
        (vec![("AP0401", 1)], "fn f(a: u8) -> (r: u8) ensures r > 9 implies a > 9 ensures r <= 5 { return 5; }"),
        (vec![("AP0402", 2)], "fn f(a: u8) -> (r: u8) ensures r <= 5 {\nif a > 255 { return 5; }\nreturn 1; }"),
        (vec![("AP0402", 2)], "fn f(a: u8) -> (r: u8) ensures r <= 5 {\nif a >= 0 { return 5; } else { return 2; } }"),
        (vec![("AP0402", 3)], "fn f(a: u8) -> (r: u8) ensures r <= 5 {\nif a > 10 { return 5; }\nlet b = if a > 20 { 1 } else { 2 };\nreturn b; }"),
        (vec![("AP0402", 3)], "fn f(a: u8) -> (r: u8) ensures r <= 5 {\nlet mut k = a / 200;\nwhile k > 1 decreases k { k -= 1; }\nreturn 1; }"),
        (vec![], "fn f(a: u8) -> (r: u8) ensures r <= 5 {\nlet mut k = a / 100;\nwhile k > 1 decreases k { k -= 1; }\nreturn 1; }"),
        // Only the outermost.
        (vec![("AP0402", 2)], "fn f(a: u8) -> (r: u8) ensures r <= 5 {\nif a > 255 { if a > 3 { return 5; }\nif a < 3 { return 1; } }\nreturn 1; }"),
        (vec![("AP0403", 1)], "fn f(a: i32) -> (r: i32) { return a; }"),
        (vec![("AP0403", 1)], "fn f(a: u8) -> (r: u8) ensures r <= 255 { return a; }"),
        (vec![("AP0403", 1)], "fn f(a: u8, b: u8) -> (r: bool) ensures r implies a + b >= a { return true; }"),
    ] {
        assert_eq!(codes(src), want, "{src}");
    }
}

/// Nothing is said about these: they are as they should be, or it is not certain.
#[test]
fn a_good_program_gets_no_remark() {
    for src in [
        "fn f(a: i32) -> (r: i32) = a / 2;",
        "fn f(a: i32) -> (r: i32) ensures a > 0 implies r < a { return a / 2; }",
        // A check without an `else` that is always needed for nothing is not worth a word.
        "fn f(a: u8) -> (r: u8) ensures r <= 5 { if a <= 254 { return 5; } return 2; }",
        // It says nothing about the result, but a caller cannot find this product by itself.
        "fn grows(a: u32, b: u32, c: u32) -> (ok: bool) requires a <= b ensures a * c <= b * c { return true; }",
        // Both sides run, in different passes.
        "fn main() { let mut k = 0; while k < 5 invariant 0 <= k decreases 5 - k { if k == 3 { print(k); } else { print(0); } k += 1; } }",
        "fn main() { if true { print(1); } }",
        "fn main() { }",
        // Only what the contract says is known after a call, so nothing is certain about it.
        "fn g(a: i32) -> (r: i32) ensures r >= 0 { return 3; } fn main() { if g(1) == 3 { print(1); } else { print(2); } }",
    ] {
        assert_eq!(codes(src), [], "{src}");
    }
}

/// A whole array that is copied without need. Changed in its place, or small: nothing to say.
#[test]
fn copies_of_arrays_get_a_remark() {
    let slow = "fn f(m: [i64; 1000]) -> (r: [i64; 1000]) {\nlet mut r = m;\nr[1] = 5;\nr[2] = m[1];\nreturn r; }";
    let p = all(slow);
    let p = p.iter().find(|p| p.code == "AP0404").unwrap_or_else(|| panic!("{p:?}"));
    assert!(p.text.contains("8000"), "{p:?}");
    for src in [slow.replace("r[2] = m[1];", "r[2] = 1;"), slow.replace("1000", "10")] {
        assert!(!codes(&src).iter().any(|c| c.0 == "AP0404"), "{src}");
    }
    // What an array says about a branch counts too.
    assert!(codes("fn f(a: [u8; 9]) -> (r: u8) requires forall i in 0..9: a[i] < 5 ensures r < 5 {\nif a[3] > 7 { return 1; }\nreturn a[2]; }").contains(&("AP0402", 2)));
}

/// Every program in the repository that is proven: the remarks are few, and all of them are about these files.
#[test]
fn remarks_on_the_examples_are_true() {
    for dir in ["examples", "examples/everyday", "examples/arrays"] {
        for f in std::fs::read_dir(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(dir)).unwrap() {
            let path = f.unwrap().path();
            if path.extension().is_none_or(|e| e != "arcp") { continue; }
            if let Ok(p) = check(&std::fs::read_to_string(&path).unwrap()) {
                let bad: Vec<_> = remarks(&p).into_iter().filter(|r| r.code != "AP0403").collect();
                assert!(bad.is_empty(), "{path:?}: {bad:?}");
            }
        }
    }
}

struct Dice(u64);
impl Dice {
    fn roll(&mut self, n: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) % n
    }
}

/// Small programs with conditions that often come out the same. Each branch is tried with every input, by asking in another way.
#[test]
fn what_never_runs_never_runs() {
    let mut d = Dice(5);
    let (mut never, mut always, mut quiet, mut empty) = (0, 0, 0, 0);
    for _ in 0..1500 {
        let (lo, len) = (d.roll(20) as i64, d.roll(30) as i64);
        let mut test = || {
            let n = d.roll(60) as i64;
            let op = ["<", "<=", ">", ">=", "==", "!="][d.roll(6) as usize];
            (op, n, format!("a {op} {n}"))
        };
        let (one, two, when) = (test(), test(), test());
        let holds = |t: &(&str, i64, String), a: i64| match t.0 { "<" => a < t.1, "<=" => a <= t.1, ">" => a > t.1, ">=" => a >= t.1, "==" => a == t.1, _ => a != t.1 };
        let src = format!("fn f(a: i32) -> (r: i32)
requires {lo} <= a <= {}
ensures {} implies r <= 3
ensures 0 <= r <= 3
{{
if {} {{
return 1; }} else {{ let b = a; }}
if {} {{
return 2; }} else {{
return 3; }}
}}", lo + len, when.2, one.2, two.2);
        let found = codes(&src);
        let has = |line: u32| found.iter().any(|c| c.1 == line);
        let inputs = lo..=lo + len;
        let (first, rest): (Vec<i64>, Vec<i64>) = inputs.clone().partition(|a| holds(&one, *a));
        // Exactly when the runs say so: these questions are all small enough to be settled in time.
        assert_eq!(has(6), first.is_empty() || rest.is_empty(), "{found:?}\n{src}");
        let (yes, no): (Vec<i64>, Vec<i64>) = rest.iter().partition(|a| holds(&two, **a));
        assert_eq!(has(8), !rest.is_empty() && (yes.is_empty() || no.is_empty()), "{found:?}\n{src}");
        assert_eq!(has(3), inputs.clone().all(|a| !holds(&when, a)), "{found:?}\n{src}");
        never += first.is_empty() as u32;
        always += rest.is_empty() as u32;
        empty += has(3) as u32;
        quiet += found.is_empty() as u32;
    }
    println!("{never} never, {always} always, {empty} without a use, {quiet} without a remark");
    assert!(never > 50 && always > 50 && empty > 50 && quiet > 20);
}
