//! Small programs that have to be proven, and small programs that have to be refused with exactly one code.

use arcproof::{check, exit_code};

/// The code and line of the first problem, or None when it is proven.
fn first(src: &str) -> Option<(&'static str, u32, i32)> {
    check(src).err().map(|p| (p[0].code, p[0].pos.0, exit_code(&p)))
}

fn f(params: &str, contract: &str, body: &str) -> String {
    format!("fn f({params}) -> (r: i32)\n{contract}\n{{\n{body}\n}}")
}

#[test]
fn right_programs_are_proven() {
    for src in [
        f("a: i32", "requires a < 2147483647 ensures r == a + 1", "return a + 1;"),
        f("a: i32", "requires a > -2147483648 ensures r == a - 1", "return a - 1;"),
        f("a: i32", "requires a > -2147483648 ensures r >= 0 and (r == a or r == -a)", "if a < 0 { return -a; } return a;"),
        f("a: i32", "ensures r * 7 <= a or a < 0", "return a / 7;"),
        f("a: i32", "ensures -7 < r and r < 7", "return a % 7;"),
        // Rounds towards zero, and the rest has the sign of the left side.
        f("", "ensures r == -3", "return -7 / 2;"),
        f("", "ensures r == -1", "return -7 % 2;"),
        f("a: u8", "ensures r == a", "return a as i32;"),
        // In a contract the sum has no size.
        f("a: i32, b: i32", "requires a + b <= 2147483647 and a + b >= -2147483648 ensures r == a + b", "return a + b;"),
        // The right side of `and` is looked at only when the left side is true.
        f("a: i32", "", "if a < 100 and a + 1 < 50 { return 1; } return 0;"),
        f("a: i32", "", "if a >= 100 or a + 1 < 50 { return 1; } return 0;"),
        // A value that changed, after two branches come together.
        f("b: bool", "ensures 1 <= r and r <= 2", "let mut t = 1; if b { t = t + 1; } return t;"),
        // The caller knows what the contract of the other function says.
        "fn g(a: i32) -> (r: i32) requires a >= 0 ensures r <= a and r >= 0 { return a / 2; }
         fn h(a: i32) -> (r: i32) requires a >= 5 ensures r <= a { return g(a); }".into(),
        "fn main() { print(\"hi\", 1, true); }".into(),
        f("a: i32, b: i32", "ensures r == if a > b { a } else { b }", "let r = if a > b { a } else { b }; return r;"),
        f("a: i32", "", "return if a < 100 { a + 1 } else if a == 100 { 7 } else { a - 1 };"),
        f("a: i32, b: i32", "", "let c = if b > 0 { a / b } else { 0 }; return c;"),
        f("a: u8, b: u8", "ensures r == a + b", "return if a > b { a as i32 + b as i32 } else { b as i32 + a as i32 };"),
        "fn main() { }".into(),
        f("a: i32", "", "if 0 < a < 5 { return 1; } return 2;"),
    ] {
        assert_eq!(first(&src), None, "{src}");
    }
}

#[test]
fn wrong_programs_are_refused() {
    let deep = format!("return {}1{};", "(".repeat(200), ")".repeat(200));
    let long = format!("return 1{};", " + 1".repeat(200));
    for (code, line, src) in [
        // At the end of the line where the `;` is missing.
        ("AP0001", 4, f("", "", "return 1")),
        ("AP0001", 4, f("a: i32", "", "return a && 1;")),
        ("AP0001", 4, f("a: i32", "", "if 0 < a > 5 { return 1; } return 2;")),
        ("AP0001", 4, f("", "", "return 1.5;")),
        ("AP0001", 4, f("", "", "return 1_;")),
        ("AP0001", 4, f("", "", "return 1__0;")),
        ("AP0111", 4, f("", "", "while true { }")),
        ("AP0001", 1, "".into()),
        ("AP0001", 1, "// nothing".into()),
        ("AP0001", 1, "fn main() { print(\"open); }".into()),
        ("AP0001", 1, "fn main() { print(\"\\x41\"); }".into()),
        ("AP0001", 1, "fn f(a: i32) -> i32 { return a; }".into()),
        ("AP0002", 4, f("", "", &deep)),
        ("AP0002", 4, f("", "", &long)),
        ("AP0002", 1, " ".repeat((1 << 20) + 1)),
        ("AP0101", 4, f("", "", "return a;")),
        ("AP0101", 4, f("", "", "return g(1);")),
        // The result has no value in the body, and a `requires` cannot talk about it.
        ("AP0101", 4, f("", "", "return r;")),
        ("AP0101", 2, f("", "requires r > 0", "return 1;")),
        ("AP0101", 4, f("", "", "if true { let a = 1; } return a;")),
        ("AP0102", 4, f("a: i32", "", "let a = 1; return a;")),
        ("AP0102", 1, f("a: i32, a: i32", "", "return a;")),
        ("AP0102", 2, "fn g() -> (r: i32) { return 1; }\nfn g() -> (r: i32) { return 1; }".into()),
        ("AP0103", 4, f("a: i64", "", "return a;")),
        ("AP0103", 4, f("a: i32", "", "if a { return 1; } return 2;")),
        ("AP0103", 4, f("a: i32, b: i64", "", "if a == b { return 1; } return 2;")),
        ("AP0103", 4, f("", "", "return true;")),
        ("AP0001", 4, f("a: i32", "", "let b = if a > 0 { 1 }; return b;")),
        ("AP0001", 4, f("a: i32", "", "return a > 0 ? 1 : 2;")),
        ("AP0103", 4, f("a: i32", "", "return if a > 0 { 1 } else { true };")),
        ("AP0104", 4, f("a: i32", "", "a = 1; return a;")),
        ("AP0104", 4, f("", "", "let a = 1; a = 2; return a;")),
        ("AP0105", 4, f("", "", "return 2147483648;")),
        ("AP0105", 4, f("", "", "let a: u8 = 256; return 1;")),
        ("AP0105", 4, f("", "", "let a: u8 = -1; return 1;")),
        ("AP0105", 4, f("", "", &format!("return {};", "9".repeat(50)))),
        // At the `}` that is reached.
        ("AP0106", 5, f("a: i32", "", "if a > 0 { return 1; }")),
        ("AP0107", 4, f("", "", "return 1; return 2;")),
        ("AP0108", 2, "fn g(a: i32) -> (r: i32) { return a; }\nfn h() -> (r: i32) { return g(1, 2); }".into()),
        ("AP0109", 1, "fn main(a: i32) -> (r: i32) { return a; }".into()),
        ("AP0109", 1, "fn main(a: i32) ensures true { }".into()),
        // What `main` requires is code: the program works it out.
        ("AP0205", 1, "fn main(a: bool) requires a implies a { }".into()),
        ("AP0103", 1, "fn main(a: u8, b: i64) requires a < b { }".into()),
        ("AP0105", 1, "fn main(a: u8) requires a < 300 { }".into()),
        ("AP0101", 1, "fn main(a: u8) requires b < 3 { }".into()),
        ("AP0109", 1, "fn f() -> (r: i32) { return main(1); }\nfn main(a: i32) { }".into()),
        ("AP0109", 1, "fn main() requires true { }".into()),
        ("AP0109", 1, "fn g() { }".into()),
        ("AP0110", 4, f("", "", "print(1); return 1;")),
        ("AP0202", 2, f("a: i32, b: i32", "requires b > 0 ensures r == a / b", "return a / b;")),
        ("AP0202", 2, f("a: i32, b: i32", "requires b > 0 ensures r == a % b", "return a % b;")),
        ("AP0203", 4, f("a: i32", "", "return a / 0;")),
        ("AP0203", 4, f("a: i32", "", "return a % (3 - 3);")),
        ("AP0204", 4, f("a: i32", "", "return f(a);")),
        ("AP0204", 2, "fn g() -> (r: i32) { return h(); }\nfn h() -> (r: i32) { return g(); }".into()),
        ("AP0205", 2, f("a: i32", "ensures r == a as i32", "return a;")),
        ("AP0205", 2, f("a: i32", "ensures r == f(a)", "return a;")),
        ("AP0205", 4, f("a: bool", "", "if a implies a { return 1; } return 2;")),
    ] {
        assert_eq!(first(&src), Some((code, line, 2)), "{src:.300}");
    }
}

#[test]
fn unproven_programs_are_refused() {
    for (code, line, src) in [
        // Each of these is one off from something that is right.
        ("AP0301", 4, f("a: i32", "requires a <= 2147483647", "return a + 1;")),
        ("AP0301", 4, f("a: i32", "", "return -a;")),
        // What `main` requires is worked out by the program: here that does not fit, or divides by zero.
        ("AP0301", 1, "fn main(a: u8, b: u8) requires a + b < 100 { }".into()),
        ("AP0306", 1, "fn main(a: u8, b: u8) requires a / b < 100 { }".into()),
        ("AP0304", 1, "fn main(a: u8) requires a < 3 and a > 5 { }".into()),
        ("AP0301", 1, "fn main(a: u8) requires a <= 200 { print(a + 100); }".into()),
        ("AP0301", 4, f("a: i32", "", "return a / -1;")),
        ("AP0301", 4, f("a: i32", "", "if a % -1 == 0 { return 1; } return 0;")),
        ("AP0301", 4, f("a: i32", "requires a <= 1073741824 and a >= 0", "return a * 2;")),
        ("AP0301", 4, f("a: u8", "", "let b = a - 1; return 1;")),
        ("AP0301", 4, f("a: i32", "", "if a + 1 < 50 and a < 100 { return 1; } return 0;")),
        ("AP0302", 2, "fn g(a: i32) -> (r: i32) requires a > 0 { return a; }\nfn h(a: i32) -> (r: i32) requires a >= 0 { return g(a); }".into()),
        ("AP0301", 4, f("a: i32", "", "return if a <= 0 { a - 1 } else { 0 };")),
        ("AP0303", 4, f("a: i32, b: i32", "ensures r >= b", "return if a > b { b } else { a };")),
        ("AP0303", 4, f("a: i32", "ensures r > a", "return a;")),
        ("AP0303", 4, f("a: i32", "ensures r >= 0", "return a % 7;")),
        ("AP0303", 4, f("", "ensures r == -4", "return -7 / 2;")),
        // Only the contract of the other function counts, not what it does.
        ("AP0303", 2, "fn g() -> (r: i32) { return 1; }\nfn h() -> (r: i32) ensures r == 1 { return g(); }".into()),
        ("AP0304", 2, f("a: i32", "requires false", "return a + 1;")),
        ("AP0304", 2, f("a: i32", "requires a > 5 and a < 6", "return a + 1;")),
        ("AP0304", 2, f("a: u8", "requires a > 255", "return 1;")),
        ("AP0306", 4, f("a: i32, b: i32", "requires b >= 0", "return a / b;")),
        ("AP0301", 4, f("a: i32, b: i32", "requires b != 0", "return a / b;")),
        ("AP0301", 4, f("a: i32, b: i32", "", "return a * b;")),
        ("AP0305", 4, f("a: i64", "", "return a as i32;")),
        ("AP0305", 4, f("a: i32", "requires a >= -1", "let b = a as u8; return 1;")),
    ] {
        assert_eq!(first(&src), Some((code, line, 1)), "{src}");
    }
}

/// The same call gives the same answer, also when the contract allows more than one. On two paths it is still the same call.
#[test]
fn the_same_call_gives_the_same_answer() {
    let g = "fn g(a: i32) -> (r: i32) requires a > 0 ensures r <= a { return a / 2; } ";
    let ok = |s: &str| assert_eq!(first(&format!("{g}{s}")), None, "{s}");
    let no = |s: &str| assert_eq!(first(&format!("{g}{s}")).map(|p| p.0), Some("AP0303"), "{s}");
    ok("fn h(a: i32) -> (r: bool) requires a > 0 ensures r { return g(a) == g(a); }");
    ok("fn h(a: i32, b: bool) -> (r: i32) requires a > 0 ensures r <= a { let mut x = 0; if b { x = g(a); } else { x = g(a); } return x; }");
    ok("fn h(a: i32) -> (r: bool) requires a > 0 ensures r { let x = g(a); let mut k = 0; while k < 3 decreases 3 - k { k = k + 1; } return x == g(a); }");
    no("fn h(a: i32, b: i32) -> (r: bool) requires a > 0 and b > 0 ensures r { return g(a) == g(b); }");
    no("fn h(a: i32) -> (r: bool) requires a > 0 ensures r { let mut k = a; let x = g(k); let mut i = 0; while i < 1 invariant k > 0 decreases 1 - i { k = 1; i = i + 1; } return x == g(k); }");
    // Each call has to be allowed at its own place.
    assert_eq!(first(&format!("{g}fn h(a: i32) -> (r: i32) {{ if a > 0 {{ return g(a); }} return g(a); }}")).map(|p| p.0), Some("AP0302"));
    let p = check(&format!("{g}fn h(a: i32) -> (r: i32) requires a > 0 ensures r >= 0 {{ return g(a); }}")).unwrap_err();
    assert!(p[0].hint.contains("Of `g` only the `ensures` is known"), "{p:?}");
    // Not when the call has nothing to do with it.
    let p = check(&format!("{g}fn h(a: i32, b: i32) -> (r: i32) requires a > 0 {{ let x = g(a); return b + 1; }}")).unwrap_err();
    assert!(!p[0].hint.contains("Of `g`"), "{p:?}");
    let p = check(&format!("{g}fn h(a: i32) -> (r: u8) requires a > 0 {{ let mut x = g(a); if a > 5 {{ x = x + 0; }} return x as u8; }}")).unwrap_err();
    assert!(p[0].hint.contains("Of `g`"), "{p:?}");
}

/// Every condition of a long function has thousands of facts, so they cannot all be kept at once.
#[test]
fn a_long_function_fits_in_memory() {
    let lines: String = (0..1500).map(|i| format!("let x{i}: i32 = a + {i};\n")).collect();
    assert_eq!(first(&f("a: i32", "requires a >= 0 and a < 100", &(lines + "return a;"))), None);
    #[cfg(target_os = "linux")]
    {
        let status = std::fs::read_to_string("/proc/self/status").unwrap();
        let most: u64 = status.lines().find_map(|l| l.strip_prefix("VmHWM:")).unwrap().trim().trim_end_matches(" kB").trim().parse().unwrap();
        assert!(most < 400_000, "needed {most} kB");
    }
}

#[test]
fn right_loops_are_proven() {
    for src in [
        f("n: i32", "requires n >= 0 ensures r == n", "let mut k = 0; while k < n invariant 0 <= k and k <= n decreases n - k { k = k + 1; } return k;"),
        // Without a pass, what was known before is what counts.
        f("n: i32", "requires n == 0 ensures r == 5", "let mut k = 5; while k < n invariant k == 5 decreases n - k { k = k + 1; } return k;"),
        f("", "ensures r == 1", "let mut k = 1; while false invariant k == 1 decreases 0 { k = 7; } return k;"),
        // What the loop does not change stays known, also when it was changed before.
        f("a: i32", "requires a >= 3 and a < 100 ensures r > 3", "let mut b = a; b = b + 1; let mut k: u8 = 0; while k < 9 decreases 9 - k { k = k + 1; } return b;"),
        // The invariants say nothing about what a `return` inside the loop needs: that has to follow at its own place.
        f("n: i32", "requires n >= 0 ensures r == 3 or r == n", "let mut k = 0; while k < n invariant k <= n decreases n - k { if k == 3 { return k; } k = k + 1; } return k;"),
        // Every path through the body returns, so there is no second pass, and `decreases` does not have to get smaller.
        f("a: i32", "", "while a > 0 decreases 0 { return 1; } return 2;"),
        f("n: u8", "ensures r <= 255", "let mut k: u8 = 0; while true invariant k <= n decreases n - k { if k == n { return k as i32; } k = k + 1; } return 0;"),
        // `decreases` has no size: as a u8, n - k and k - 300 would not fit. After the last pass it may be below 0.
        f("n: u8", "", "let mut k: i32 = 0; while k < (n as i32) decreases n - k { k = k + 100; } return k;"),
        f("n: u8", "", "let mut k: u8 = 0; while k < n decreases 300 - k { k = k + 1; } return 1;"),
        f("", "", "let mut k: u64 = 0; while k < 18446744073709551615 invariant k <= 18446744073709551615 decreases 18446744073709551615 - k { k = k + 1; } return 1;"),
        // The condition is worked out once more after the last pass, and fits because of the invariant.
        f("n: i32", "requires n >= 0", "let mut k = 0; while k + 1 <= n invariant k <= n and n < 2147483647 decreases n - k { k = k + 1; } return k;").replace("requires n >= 0", "requires n >= 0 and n < 2147483647"),
        // A loop in a loop; both loops change s.
        f("n: u8", "ensures r == 3 * n", "let mut s: i32 = 0; let mut a: u8 = 0;
           while a < n invariant a <= n and s == 3 * a decreases n - a {
             let mut b = 0; while b < 3 invariant b <= 3 and s == 3 * a + b decreases 3 - b { s = s + 1; b = b + 1; }
             a = a + 1;
           } return s;"),
        // A division of something that no pass changes stays the same division.
        f("p: i32", "requires p / 3 > p % 7 ensures p / 3 > p % 7", "let mut k = 9; while k > 0 invariant p / 3 > p % 7 decreases k { k = k - 1; } return k;"),
        // Yes/no values that a loop changes.
        f("n: i32", "requires n > 0 ensures r == n", "let mut on = true; let mut k = 0; while on invariant k <= n and (on or k == n) and (on implies k < n) decreases n - k { k = k + 1; on = k < n; } return k;"),
        "fn main(a: u8, b: u8) requires a < 100 requires b != 0 and b < 100 requires a + b < 150 and a / b < 9 { print(a + b + 100); }".into(),
        "fn half(a: i32) -> (r: i32) ensures r == a / 2 { return a / 2; }
         fn main(a: i32, on: bool) requires half(a) > 5 or on requires a as i64 < 100 { if not on { print(100 / (a - 11)); } }".into(),
        "fn main() { let mut k = 3; while k > 0 decreases k { print(k); k = k - 1; } print(\"go\"); }".into(),
        "fn g(a: i32) -> (r: i32) requires a > 0 ensures 0 <= r and r < a { return a / 2; }
         fn h(a: i32) -> (r: i32) { let mut x = a; while x > 0 decreases x { x = g(x); } return x; }".into(),
    ] {
        assert_eq!(first(&src), None, "{src}");
    }
}

#[test]
fn wrong_loops_are_refused() {
    for (code, line, src) in [
        ("AP0111", 4, f("n: i32", "", "let mut k = 0; while k < n invariant k <= n { k = k + 1; } return k;")),
        ("AP0001", 4, f("n: i32", "", "let mut k = 0; while k < n decreases n - k invariant k <= n { k = k + 1; } return k;")),
        ("AP0001", 4, f("n: i32", "", "let mut k = 0; while k < n decreases n - k decreases n { k = k + 1; } return k;")),
        ("AP0001", 4, f("n: i32", "", "let mut k = 0; while k < n invariant k <= n; decreases n - k { k = k + 1; } return k;")),
        ("AP0103", 4, f("n: i32", "", "let mut k = 0; while k < n decreases k < n { k = k + 1; } return k;")),
        ("AP0103", 4, f("n: i32", "", "let mut k = 0; while k < n invariant k decreases n - k { k = k + 1; } return k;")),
        ("AP0103", 4, f("n: i32", "", "let mut k = 0; while k decreases n - k { k = k + 1; } return k;")),
        // A name from the body has no value outside a pass, and the result has none at all.
        ("AP0101", 4, f("", "", "while false invariant a == 1 decreases 0 { let a = 1; } return 1;")),
        ("AP0101", 4, f("", "", "while false decreases 0 { let a = 1; } return a;")),
        ("AP0101", 4, f("", "", "while false invariant r == 1 decreases 0 { } return 1;")),
        ("AP0102", 4, f("a: i32", "", "while false decreases 0 { let a = 1; } return 1;")),
        ("AP0104", 4, f("a: i32", "", "while a > 0 decreases a { a = a - 1; } return a;")),
        // The loop may run zero times.
        ("AP0106", 5, f("", "", "while true decreases 0 { return 1; }")),
        ("AP0107", 4, f("", "", "while true decreases 0 { return 1; return 2; } return 3;")),
        ("AP0110", 4, f("", "", "while false decreases 0 { print(1); } return 1;")),
        ("AP0204", 4, f("a: i32", "", "while f(a) > 0 decreases 0 { return 1; } return 1;")),
        ("AP0204", 4, f("a: i32", "", "while a > 0 decreases 0 { return f(a); } return 1;")),
        ("AP0205", 4, f("a: i32", "", "while a > 0 invariant f(a) > 0 decreases 0 { return 1; } return 1;")),
    ] {
        assert_eq!(first(&src), Some((code, line, 2)), "{src}");
    }
    for (code, src) in [
        // One pass too many.
        ("AP0307", f("n: i32", "requires 0 <= n and n < 100 ensures r == n", "let mut k = 0; while k <= n invariant k <= n decreases n - k { k = k + 1; } return k;")),
        ("AP0303", f("n: i32", "requires 0 <= n and n < 100 ensures r == n", "let mut k = 0; while k <= n invariant k <= n + 1 decreases n - k { k = k + 1; } return k;")),
        // Two at a time goes past n.
        ("AP0307", f("n: i32", "requires 0 <= n and n < 100", "let mut k = 0; while k < n invariant k <= n decreases n - k { k = k + 2; } return k;")),
        ("AP0307", f("n: i32", "requires 0 <= n and n < 100", "let mut k = 0; while k < n invariant k * k <= n decreases n - k { k = k + 1; } return k;")),
        // Not kept on one of two paths.
        ("AP0307", f("n: i32", "requires 0 <= n and n < 100", "let mut k = 0; let mut c = 0; while k < n invariant k <= n and c <= k decreases n - k { if k == 7 { c = c + 2; } k = k + 1; } return k;")),
        // Not true at the start: also when the loop never runs.
        ("AP0310", f("n: i32", "", "let mut k = 0; while k < n invariant k <= n decreases n - k { k = k + 1; } return k;")),
        ("AP0310", f("", "", "while false invariant false decreases 0 { } return 1;")),
        ("AP0310", f("n: u8", "", "let mut k: u8 = 0; while k < n invariant 1 <= k and k <= n decreases n - k { k = k + 1; } return 1;")),
        // The start of the inner loop, on a later pass of the outer one.
        ("AP0310", f("", "", "let mut a = 0; let mut b = 0; while a < 5 decreases 5 - a { while b < 3 invariant b == 0 or b < 3 decreases 3 - b { b = b + 1; } a = a + 1; } return a;")),
        // Endless.
        ("AP0309", f("n: i32", "", "let k = 0; while k < n decreases n - k { } return k;")),
        ("AP0309", f("", "", "while true decreases 5 { } return 1;")),
        ("AP0309", f("n: i32", "requires n < 100", "let mut k = 0; while k < n decreases n - k { if k != 50 { k = k + 1; } } return k;")),
        ("AP0309", f("n: i32", "", "let mut k = n; while k > 0 decreases k { k = k / 1; } return k;")),
        // Gets smaller for ever.
        ("AP0308", f("n: i32", "", "let mut k = 0; while k != n decreases n - k { k = k + 1; } return k;")),
        ("AP0308", f("n: i32", "requires 0 <= n and n < 100", "let mut k = 0; while k < n invariant 0 <= k decreases n - 2 * k { k = k + 1; } return k;")),
        ("AP0308", f("n: u8", "", "let mut k: u8 = 0; while k < n decreases n - k - 2 { k = k + 1; } return 1;")),
        // The last pass, or the condition after it, does not fit.
        ("AP0301", f("", "", "let mut k: u8 = 0; while k <= 255 decreases 255 - k { k = k + 1; } return 1;")),
        ("AP0301", f("n: i32", "", "let mut k = 0; while k + 1 <= n invariant k <= n or k == 0 decreases n - k { k = k + 1; } return k;")),
        ("AP0301", f("n: u8", "", "let mut k = n; while k >= 0 decreases k { k = k - 1; } return 1;")),
        // Only the invariants are known after the loop, however clear it is what it does.
        ("AP0303", f("", "ensures r == 3", "let mut k = 0; while k < 3 decreases 3 - k { k = k + 1; } return k;")),
        ("AP0303", f("", "ensures r == 0", "let mut s = 0; let mut k = 0; while k < 3 decreases 3 - k { s = 0; k = k + 1; } return s;")),
        // A `return` in the loop.
        ("AP0303", f("n: i32", "ensures r < 7", "let mut k = 0; while k < n decreases n - k { if k == 7 { return k; } k = k + 1; } return 0;")),
        ("AP0302", "fn g(a: i32) -> (r: i32) requires a > 0 { return a; }
          fn h() -> (r: i32) { let mut k = 5; while k >= 0 decreases k + 1 { let v = g(k); k = k - 1; } return k; }".into()),
    ] {
        let p = check(&src).expect_err(&src);
        assert_eq!((p[0].code, exit_code(&p)), (code, 1), "{src}");
    }
}

/// An error in a loop shows the pass, and does not claim more than it knows.
#[test]
fn loop_errors_say_what_they_know() {
    let has = |all: &[(String, String)], n: &str| all.iter().find(|v| v.0 == n).map(|v| v.1.parse::<i64>().unwrap());
    // The start is known exactly.
    let p = check(&f("n: i32", "", "let mut k = 0; while k < n invariant k <= n decreases n - k { k = k + 1; } return k;")).unwrap_err();
    assert!(p[0].code == "AP0310" && !p[0].unsure && has(&p[0].values, "k") == Some(0) && has(&p[0].values, "n") < Some(0), "{p:?}");
    // A later pass is not. Only what the pass changed is shown again.
    let p = check(&f("n: i32", "requires 0 <= n and n < 100", "let mut k = 0; while k < n invariant k <= n decreases n - k { k = k + 2; } return k;")).unwrap_err();
    let (k, n) = (has(&p[0].values, "k").unwrap(), has(&p[0].values, "n").unwrap());
    assert!(p[0].code == "AP0307" && p[0].unsure && k < n && has(&p[0].after, "k") == Some(k + 2) && k + 2 > n && p[0].after.len() == 1, "{p:?}");
    // The hint is one that works.
    let p = check(&f("n: i32", "", "let mut k = 0; while k < n { k = k + 1; } return k;")).unwrap_err();
    assert!(p[0].hint.contains("`decreases n - k`"), "{p:?}");
}

/// Text of any kind gives an answer, and never a crash.
#[test]
fn strange_text_never_crashes() {
    let parts = ["while", "invariant", "decreases", "fn", "f", "main", "(", ")", "{", "}", "->", ":", "i32", "u8", "bool", "requires", "ensures", "let", "mut", "if", "else", "return",
        "print", "=", "==", "<", "+", "-", "*", "/", "%", "and", "not", "implies", "as", ";", ",", "1", "0", "99999999999999999999", "\"", "\\", "\n",
        "//", "\0", "é", "\u{202e}", "🦀", "a", "r", "true", "&", "[", ".", "]", "const", "forall", "in", "..", ".len", "[u8; 3]", "[u8]", "a[i]"];
    let mut n = 1u64;
    let mut pick = |to: usize| {
        n ^= n << 13;
        n ^= n >> 7;
        n ^= n << 17;
        (n % to as u64) as usize
    };
    let programs = [include_str!("../examples/clamp.arcp"), include_str!("../examples/arrays/insertion_sort.arcp"), include_str!("../examples/arrays/tile_map.arcp")];
    for n in 0..4_000 {
        let whole = programs[n % programs.len()];
        let text: String = (0..pick(40)).map(|_| parts[pick(parts.len())].to_string() + if pick(3) == 0 { "" } else { " " }).collect();
        let _ = check(&text);
        // A right program with something put in, or cut off.
        let chars: Vec<char> = whole.chars().collect();
        let at = pick(chars.len());
        let cut: String = chars[..at].iter().collect();
        let _ = arcproof::parser::parse(&cut);
        let rest: String = chars[at..].iter().collect();
        if let Ok(mut p) = arcproof::parser::parse(&(cut + parts[pick(parts.len())] + &rest)) {
            let _ = arcproof::types::check(&mut p);
        }
    }
}
