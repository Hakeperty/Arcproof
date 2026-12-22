//! Constants, arrays and `forall`: what has to be proven, and what has to be refused with exactly one code.

#[path = "support/interp.rs"]
#[allow(dead_code)]
mod interp;
#[path = "support/paste.rs"]
mod paste;

use arcproof::{check, exit_code};

fn first(src: &str) -> Option<(&'static str, u32, i32)> {
    check(src).err().map(|p| (p[0].code, p[0].pos.0, exit_code(&p)))
}

fn yes(all: &[&str]) {
    for src in all {
        assert!(check(src).is_ok(), "{src}\n{:?}", check(src).err());
    }
}

fn no(code: &str, all: &[&str]) {
    for src in all {
        let p = check(src).err().unwrap_or_else(|| panic!("proven, but it is wrong: {src}"));
        assert_eq!(p[0].code, code, "{src}\n{p:?}");
    }
}

#[test]
fn constants() {
    yes(&[
        "const WIDTH: u8 = 10; fn f(a: u8) -> (r: u8) requires a < WIDTH ensures r < 2 * WIDTH { return a + WIDTH; }",
        // Without a type it is the same as writing the number.
        "const N = 10; fn f(a: u8, b: i64) -> (r: bool) { return a < N and b < N; }",
        "const A = 3; const B = A * 7 - 1; fn f(a: [u8; B]) -> (r: u8) { return a[19]; }",
        "const ON = true; fn f() -> (r: bool) ensures r { return ON; }",
        "const T: [i8; 3] = [-1, 5, 7]; fn f(i: u8) -> (r: i8) requires i < T.len ensures r >= -1 and r <= 7 { return T[i]; }",
        "const T: [u8; 1000] = [7; 1000]; fn f(i: u32) -> (r: u8) requires i < 1000 ensures r == 7 { return T[i]; }",
        "const T: [bool; 2] = [true, false]; fn f(i: u8) -> (r: bool) requires i < 2 ensures r == (i == 0) { return T[i]; }",
        "const T: [u8; 3] = [2, 4, 6]; fn f(i: u8) -> (r: u8) requires i < 3 ensures r == 2 * i + 2 { return T[i]; }",
    ]);
    no("AP0101", &["fn f() -> (r: i32) { return N; } const N = 1;"]);
    no("AP0102", &["const N = 1; fn f(N: i32) -> (r: i32) { return N; }", "const N = 1; const N = 2; fn main() { }", "const N = 1; fn f() -> (r: i32) { let N = 2; return N; }"]);
    no("AP0103", &[
        "const N: u8 = 1; fn f(a: i32) -> (r: i32) { return a / N; }",
        "const N: bool = 1; fn main() { }",
        "const N: u8 = true; fn main() { }",
        "const T: [u8; 3] = [1, 2]; fn main() { }",
        "const T = [1, 2]; fn main() { }",
        "const T: [u8; 2] = [1, true]; fn main() { }",
    ]);
    no("AP0105", &["const N: u8 = 256; fn main() { }", "const N = 300; fn f() -> (r: u8) { return N; }", "const T: [u8; 2] = [1, -1]; fn main() { }"]);
    no("AP0101", &["const N = M; fn main() { }"]);
    no("AP0113", &["const N = 1 / 0; fn main() { }", "const N = 1 < 2; fn main() { }"]);
    no("AP0303", &["const T: [u8; 3] = [2, 4, 7]; fn f(i: u8) -> (r: u8) requires i < 3 ensures r == 2 * i + 2 { return T[i]; }"]);
}

#[test]
fn elements() {
    yes(&[
        "fn f(a: [i32; 5], i: i32) -> (r: i32) requires 0 <= i and i < 5 ensures r == a[i] { return a[i]; }",
        "fn f(a: [i32], i: i64) -> (r: i32) requires 0 <= i and i < a.len ensures r == a[i] { return a[i]; }",
        "fn f(a: [i32]) -> (r: i32) { if a.len > 0 and a[0] > 3 { return a[a.len - 1]; } return 0; }",
        "fn f() -> (r: i32) ensures r == 7 { let mut a = [0; 10]; a[3] = 7; a[4] = 8; return a[3]; }",
        // Two places that may be the same.
        "fn f(i: u8, j: u8) -> (r: i32) requires i < 10 and j < 10 ensures r == if i == j { 2 } else { 1 } { let mut a = [0; 10]; a[i] = 1; a[j] = 2; return a[i]; }",
        "fn f(a: [bool; 4], i: u8) -> (r: bool) requires i < 4 ensures r != a[i] { let mut b = a; b[i] = not b[i]; return b[i]; }",
        // A copy is another array.
        "fn f() -> (r: i32) ensures r == 1 { let mut a = [1, 2]; let b = a; a[0] = 9; return b[0]; }",
        "fn f(c: bool) -> (r: i32) ensures r == if c { 5 } else { 1 } { let mut a = [1, 2]; if c { a[0] = 5; } return a[0]; }",
        "fn f(c: bool) -> (r: i32) ensures r <= 3 { let a = if c { [1, 2] } else { [3, 0] }; return a[0]; }",
        "fn f(a: [u8]) -> (r: u64) ensures r <= 1073741824 { return a.len; }",
        "fn g(a: [u8; 3]) -> (r: u8) ensures r == a[1] { return a[1]; } fn f() -> (r: u8) ensures r == 6 { return g([5, 6, 7]); }",
        // The same array gives the same answer, and one that was changed is another array.
        "fn g(a: [u8]) -> (r: u8) { return 1; } fn f(a: [u8; 3]) -> (r: bool) ensures r { return g(a) == g(a); }",
    ]);
    no("AP0311", &[
        "fn f(a: [i32; 5], i: i32) -> (r: i32) requires 0 <= i and i <= 5 { return a[i]; }",
        "fn f(a: [i32; 5], i: i32) -> (r: i32) requires i < 5 { return a[i]; }",
        "fn f(a: [i32]) -> (r: i32) { return a[0]; }",
        "fn f(a: [i32]) -> (r: i32) requires a.len > 0 { return a[a.len]; }",
        "fn f() -> (r: i32) { let mut a = [0; 10]; a[10] = 1; return 0; }",
        "fn f() -> (r: i32) { let mut a = [0; 10]; a[-1] = 1; return 0; }",
        "fn f(a: [i32; 4]) -> (r: i32) { let mut k = 0; let mut s = 0; while k <= 4 invariant 0 <= k decreases 4 - k { if a[k] == 2 { s = 1; } k = k + 1; } return s; }",
        // Also in a contract.
        "fn f(a: [i32; 5]) -> (r: i32) requires a[5] == 1 { return 1; }",
        "fn f(a: [i32; 5]) -> (r: i32) ensures r == a[r] { return 1; }",
        "fn f(a: [i32]) -> (r: i32) ensures forall i in 0..a.len: a[i] <= a[i + 1] { return 1; }",
        "fn f(a: [i32]) -> (r: i32) ensures forall i in 0..a.len + 1: a[i] <= 5 { return 1; }",
        "fn f(a: [i32]) -> (r: i32) { let mut k = 0; while k < a.len invariant a[k] < 5 or k > 0 decreases a.len - k { k = k + 1; } return 1; }",
        "fn f(a: [i32], n: i32) -> (r: i32) requires a[n] > 0 and 0 <= n and n < a.len { return 1; }",
    ]);
    no("AP0303", &[
        "fn f(i: u8, j: u8) -> (r: i32) requires i < 10 and j < 10 ensures r == 1 { let mut a = [0; 10]; a[i] = 1; a[j] = 2; return a[i]; }",
        "fn f() -> (r: i32) ensures r == 9 { let mut a = [1, 2]; let b = a; a[0] = 9; return b[0]; }",
        "fn f(c: bool) -> (r: i32) ensures r == 5 { let mut a = [1, 2]; if c { a[0] = 5; } return a[0]; }",
        "fn g(a: [u8]) -> (r: u8) { return 1; } fn f(a: [u8; 3]) -> (r: bool) ensures r { let mut b = a; b[0] = 1; return g(a) == g(b); }",
        // What a call gives is only what its `ensures` says.
        "fn g(a: [u8; 3]) -> (r: [u8; 3]) ensures r[0] == a[0] { return a; } fn f(a: [u8; 3]) -> (r: bool) ensures r { let b = g(a); return a[1] == b[1]; }",
    ]);
    no("AP0112", &[
        "fn f(a: [i32; 0]) -> (r: i32) { return 1; }",
        "fn f(a: [i32; 1073741825]) -> (r: i32) { return 1; }",
        "fn f(a: [[i32; 2]; 2]) -> (r: i32) { return 1; }",
        "fn f() -> (r: i32) { let a: [i32] = [1]; return 1; }",
        "fn f(n: i32) -> (r: i32) { let a = [0; n]; return 1; }",
        "fn f(a: [i32]) -> (r: [i32]) { return a; }",
        "fn f() -> (r: i32) { let a = [1]; let b = [a, a]; return 1; }",
    ]);
    no("AP0103", &[
        "fn f(a: [i32; 5]) -> (r: i32) { return a; }",
        "fn f(a: [i32; 5]) -> (r: [i32; 6]) { return a; }",
        "fn f(a: [i32], b: [i32]) -> (r: [i32; a.len]) { return b; }",
        "fn f(a: [i32], b: [i32]) -> (r: bool) { return a == b; }",
        "fn f(a: [i32], b: [i32]) -> (r: bool) ensures a == b { return true; }",
        "fn f(a: i32) -> (r: i32) { return a[0]; }",
        "fn f(a: i32) -> (r: i32) { let mut b = a; b[0] = 1; return 1; }",
        "fn f(a: [i32; 5]) -> (r: i64) { return a[0]; }",
        "fn f(a: [i32; 5]) -> (r: i32) { return a[true]; }",
        "fn f() -> (r: i32) { let mut a = [1, 2]; a[0] = true; return 1; }",
        "fn f() -> (r: i32) { let a = [1, true]; return 1; }",
        "fn g(a: [u8; 3]) -> (r: u8) { return 1; } fn f(a: [u8; 4]) -> (r: u8) { return g(a); }",
        "fn g(a: [u8]) -> (r: u8) { return 1; } fn f(a: [i8; 4]) -> (r: u8) { return g(a); }",
        "fn g(a: [u8]) -> (r: u8) { return 1; } fn f(a: u8) -> (r: u8) { return g(a); }",
        "fn main() { print([1, 2]); }",
    ]);
    no("AP0104", &["fn f(a: [i32; 5]) -> (r: i32) { a[0] = 1; return 1; }", "fn f() -> (r: i32) { let a = [1, 2]; a[0] = 1; return 1; }", "const T: [u8; 2] = [1, 2]; fn f() -> (r: u8) { let t = T; t[0] = 1; return 1; }"]);
    no("AP0101", &["fn f() -> (r: i32) { a[0] = 1; return 1; }"]);
    no("AP0105", &["fn f(a: [u8; 300]) -> (r: u8) { return a.len; }"]);
    no("AP0301", &["fn f(a: [u8; 3]) -> (r: u8) { return a[0] + a[1]; }"]);
}

#[test]
fn forall() {
    yes(&[
        // Nothing is said about no places.
        "fn f(a: [i32]) -> (r: i32) requires forall i in 0..a.len: a[i] > 5 ensures a.len > 0 implies r > 5 { if a.len == 0 { return 0; } return a[0]; }",
        "fn f(a: [i32], n: i32) -> (r: bool) requires n <= 0 ensures r == forall i in 0..n: false { return true; }",
        "fn f(a: [i32]) -> (r: bool) ensures r == forall i in 5..5: a[i] == 0 { return true; }",
        "fn f(a: [u8; 9]) -> (r: bool) requires not forall i in 0..9: a[i] == 0 ensures r == true { return true; }",
        "fn f(a: [i32]) -> (r: [i32; a.len]) requires a.len > 2 ensures r[1] == 5 and forall i in 0..a.len: i != 1 implies r[i] == a[i] { let mut r = a; r[1] = 5; return r; }",
        "fn f(a: [i32]) -> (r: i32) requires a.len > 9 and forall i in 0..a.len - 1: a[i] <= a[i + 1] ensures a[3] <= a[4] and a[4] <= a[5] { return 1; }",
        "fn f(a: [i32; 100]) -> (r: i32) requires forall i in 0..100: a[i] == i ensures r == 42 { return a[42]; }",
        "fn f(a: [u8; 100]) -> (r: u8) requires forall i in 0..100: a[i] == i / 10 + i % 10 ensures r == 6 { return a[42]; }",
        "fn f(a: [u8; 200], x: i32, y: i32) -> (r: u8) requires 0 <= x and x < 10 and 0 <= y and y < 20 and forall i in 0..200: i / 10 == y implies a[i] == 3 ensures r == 3 { return a[y * 10 + x]; }",
        "fn f(n: u8) -> (r: [u8; 50]) ensures forall i in 0..50: r[i] == n { return [n; 50]; }",
        "fn f() -> (r: [u8; 5]) ensures forall i in 0..5: r[i] == 2 * i { return [0, 2, 4, 6, 8]; }",
        "fn f() -> (r: i32) requires forall i in 0..1000000: i >= 0 { return 1; }",
        // The same name in two contracts, and in the body.
        "fn f(a: [u8; 3]) -> (r: u8) requires forall i in 0..3: a[i] < 5 ensures forall i in 0..3: a[i] < 6 { let i = 0; return a[i]; }",
        // A loop that leaves the rest alone has to say so, and then it is known.
        "fn f(a: [i32]) -> (r: [i32; a.len]) ensures forall i in 0..a.len: r[i] == 0 { let mut r = a; let mut k = 0; while k < a.len invariant k <= a.len and forall i in 0..k: r[i] == 0 decreases a.len - k { r[k] = 0; k = k + 1; } return r; }",
        "fn f(a: [i32], b: [i32; a.len]) -> (r: bool) ensures r == forall i in 0..a.len: a[i] == b[i] { let mut k = 0; while k < a.len invariant k <= a.len and forall i in 0..k: a[i] == b[i] decreases a.len - k { if a[k] != b[k] { return false; } k = k + 1; } return true; }",
    ]);
    no("AP0303", &[
        "fn f(a: [i32]) -> (r: i32) requires a.len > 5 and forall i in 0..5: a[i] > 5 ensures r > 5 { return a[5]; }",
        "fn f(a: [i32]) -> (r: [i32; a.len]) ensures forall i in 0..a.len: r[i] == a[i] { let mut r = a; if a.len > 3 { r[3] = 1; } return r; }",
        "fn f(a: [i32]) -> (r: bool) ensures r == forall i in 0..a.len: a[i] == 0 { return a.len == 0 or a[0] == 0; }",
        "fn f(a: [i32; 100]) -> (r: i32) requires forall i in 0..100: a[i] == i ensures r == 42 { return a[41]; }",
        "fn f(a: [i32]) -> (r: i32) requires a.len > 9 and forall i in 0..a.len - 1: a[i] <= a[i + 1] ensures a[4] <= a[3] { return 1; }",
        // Every second place says nothing about the others.
        "fn f(a: [u8; 100]) -> (r: u8) requires forall i in 0..50: a[2 * i] == 1 ensures r == 1 { return a[51]; }",
        // What was known about an array before a loop that changes it is gone.
        "fn f(a: [i32; 9]) -> (r: i32) ensures r == a[8] { let mut b = a; let mut k = 0; while k < 5 invariant 0 <= k decreases 5 - k { b[k] = 0; k = k + 1; } return b[8]; }",
    ]);
    no("AP0307", &[
        // A write that breaks an invariant.
        "fn f(a: [i32; 9]) -> (r: i32) { let mut b = [0; 9]; let mut k = 0; while k < 9 invariant 0 <= k and forall i in 0..9: b[i] == 0 decreases 9 - k { b[k] = a[k]; k = k + 1; } return 1; }",
        // One off: the last place is not done yet.
        "fn f(a: [i32]) -> (r: [i32; a.len]) { let mut r = a; let mut k = 0; while k < a.len invariant k <= a.len and forall i in 0..k: r[i] == 0 decreases a.len - k { if k > 0 { r[k - 1] = 0; } k = k + 1; } return r; }",
    ]);
    no("AP0310", &["fn f(a: [i32; 9]) -> (r: i32) { let mut k = 1; while k < 9 invariant 1 <= k and forall i in 0..k: a[i] == 0 decreases 9 - k { k = k + 1; } return 1; }"]);
    no("AP0302", &["fn g(a: [i32]) -> (r: i32) requires forall i in 0..a.len: a[i] > 0 { return 1; } fn f(a: [i32; 9]) -> (r: i32) requires forall i in 0..8: a[i] > 0 { return g(a); }"]);
    no("AP0304", &["fn f(a: [i32; 9]) -> (r: i32) requires a[3] == 1 and forall i in 0..9: a[i] > 1 { return 1; }"]);
    no("AP0205", &["fn f(a: [i32; 9]) -> (r: i32) { if forall i in 0..9: a[i] > 1 { return 1; } return 2; }"]);
    no("AP0206", &[
        "fn f(a: [i32; 9]) -> (r: i32) ensures forall i in 0..9: forall j in 0..9: a[i] == a[j] { return 1; }",
        "fn f(a: [i32; 9]) -> (r: i32) ensures forall i in 0..9, j in 0..9, k in 0..9: a[i] == a[j] { return 1; }",
        "fn f(a: [i32; 9], n: i32) -> (r: i32) ensures forall i in 0..9: a[i] == i * n { return 1; }",
        "fn f(a: [i32; 9]) -> (r: i32) ensures forall i in 0..9: i * i > 0 { return 1; }",
        "fn f(a: [i32; 9]) -> (r: i32) ensures forall i in 0..3, j in 0..3: a[i * 3 + j] == 0 { return 1; }",
        "fn f(a: [i32; 9]) -> (r: i32) requires forall i in 0..9: 0 <= a[i] and a[i] < 9 ensures forall i in 0..9: a[a[i]] == 0 { return 1; }",
        "fn f(a: [i32; 9]) -> (r: i32) ensures forall i in 0..9: (if i > 3 { 1 } else { 2 }) > 0 { return 1; }",
        "fn f(a: [i32; 9]) -> (r: i32) ensures forall i in 0..9, j in 0..a[i]: j > 0 { return 1; }",
    ]);
    no("AP0102", &["fn f(a: [i32; 9], i: i32) -> (r: i32) ensures forall i in 0..9: a[i] == 1 { return 1; }"]);
    no("AP0203", &["fn f(a: [i32; 9]) -> (r: i32) ensures forall i in 0..9: i / 0 == 1 { return 1; }"]);
}

#[test]
fn functions_that_change_an_array() {
    let g = "fn put(a: [i32], k: u64, v: i32) -> (r: [i32; a.len]) requires k < a.len ensures r[k] == v and forall i in 0..a.len: i != k implies r[i] == a[i] { let mut r = a; r[k] = v; return r; } ";
    let with = |s: &str| format!("{g}{s}");
    yes(&[
        &with("fn f() -> (r: i32) ensures r == 7 { let mut x = [1, 2, 3]; x = put(x, 1, 7); return x[1]; }"),
        &with("fn f() -> (r: i32) ensures r == 3 { let mut x = [1, 2, 3]; x = put(x, 1, 7); return x[2]; }"),
        // One array given twice, and the old one is still what it was.
        &with("fn f() -> (r: i32) ensures r == 2 { let x = [1, 2, 3]; let y = put(x, 1, 7); return x[1]; }"),
        "fn both(a: [i32; 3], b: [i32; 3]) -> (r: [i32; 3]) ensures r[0] == a[0] + 0 and r[1] == b[0] { let mut r = a; r[1] = b[0]; return r; }
         fn f() -> (r: i32) ensures r == 1 { let mut x = [1, 2, 3]; x = both(x, x); return x[1]; }",
    ]);
    no("AP0303", &[
        &with("fn f() -> (r: i32) ensures r == 7 { let x = [1, 2, 3]; let y = put(x, 1, 7); return x[1]; }"),
        &with("fn f() -> (r: i32) ensures r == 7 { let mut x = [1, 2, 3]; let y = x; x = put(x, 1, 7); return y[1]; }"),
    ]);
    no("AP0302", &[&with("fn f() -> (r: i32) { let mut x = [1, 2, 3]; x = put(x, 3, 7); return x[2]; }")]);
}

#[test]
fn errors_show_only_the_elements_that_matter() {
    let p = check("fn f(a: [i32], i: u64) -> (r: i32) requires i < a.len ensures r >= 0 { return a[i]; }").unwrap_err();
    let get = |n: &str| p[0].values.iter().find(|v| v.0 == n).map(|v| v.1.clone());
    let i = get("i").unwrap();
    assert!(get(&format!("a[{i}]")).unwrap().starts_with('-') && get("a.len").is_some() && p[0].values.iter().filter(|v| v.0.starts_with("a[")).count() == 1, "{p:?}");
    assert_eq!(first("fn f(a: [i32], i: u64) -> (r: i32)\n{ return a[i]; }"), Some(("AP0311", 2, 1)));
}

/// An input without a length can be as long as an array can be, and also have nothing in it.
#[test]
fn every_length_counts() {
    yes(&["fn f(a: [u8]) -> (r: u64) ensures 0 <= r and r <= 1073741824 { return a.len; }"]);
    no("AP0303", &["fn f(a: [u8]) -> (r: u64) ensures r <= 1073741823 { return a.len; }", "fn f(a: [u8]) -> (r: u64) ensures r >= 1 { return a.len; }"]);
}

/// Each of these is nearly right. None may be proven.
#[test]
fn nearly_right() {
    for src in [
        "fn f(n: i32) -> (r: i32) requires forall i in 0..n: i < 5 ensures n <= 4 { return 1; }",
        "fn f(n: i32) -> (r: i32) requires forall i in -n..n: i / -3 <= 2 ensures n <= 7 { return 1; }",
        "fn f(n: i64) -> (r: i32) requires forall i in 0..n: i % 7 != 6 ensures n <= 5 { return 1; }",
        "fn f(a: [u8; 100]) -> (r: u8) requires forall i in 0..100: a[99 - i] == i ensures r == 41 { return a[59]; }",
        "fn f(a: [u8; 100]) -> (r: u8) requires forall i in 0..34: a[3 * i] == 1 ensures r == 1 { return a[98]; }",
        "fn f(a: [i32], b: [i32; a.len]) -> (r: bool) requires forall i in 0..a.len: a[i] == b[i] ensures not r { return a.len == 0; }",
        "fn f(a: [i32; 9], c: bool) -> (r: i32) ensures r == a[0] { let mut x = a; let mut y = a; y[0] = 3; if c { x = y; } return x[0]; }",
        "fn f(a: [i32; 9], c: bool) -> (r: i32) ensures r == a[1] { let x = if c { a } else { [0; 9] }; return x[1]; }",
        "fn f(i: u8) -> (r: i32) requires i < 3 ensures r == 5 { let mut x = [5, 5, 6]; x[i] = 5; return x[2]; }",
        "fn f(a: [bool; 3]) -> (r: bool) requires forall i in 0..3, j in i + 1..3: a[i] != a[j] ensures r { return true; }",
        "fn f(a: [bool; 2]) -> (r: bool) requires forall i in 0..2, j in i + 1..2: a[i] != a[j] ensures r == a[0] { return a[1]; }",
        "fn g(a: [i32]) -> (r: [i32; a.len]) ensures forall i in 0..a.len: r[i] >= a[i] { return a; } fn f(a: [i32; 4]) -> (r: bool) ensures r { let b = g(a); let c = g(a); return b[2] == a[2]; }",
        "fn g(a: [i32], k: u64) -> (r: [i32; a.len]) { return a; } fn f(a: [i32; 4]) -> (r: bool) ensures r { let b = g(a, 1); let c = g(a, 2); return b[2] == c[2]; }",
        "fn f(a: [i32]) -> (r: i32) requires a.len == 5 ensures r > 0 { let mut s = 0; let mut k = 0; while k < a.len invariant k <= a.len decreases a.len - k { if a[k] > 0 { s = 1; } k = k + 1; } return s; }",
        "fn f(a: [i32; 5]) -> (r: [i32; 5]) ensures forall i in 0..5: r[i] == a[i] { let mut r = a; let mut k = 0; while k < 5 invariant 0 <= k decreases 5 - k { let t = r[k]; r[k] = t; k = k + 1; } return r; }",
        "fn f(a: [u8; 5], b: [u8; 5]) -> (r: bool) ensures r == forall i in 0..5: a[i] == b[4 - i] { return a[0] == b[4] and a[1] == b[3] and a[2] == b[2] and a[3] == b[1]; }",
        "const T: [u8; 4] = [1, 2, 3, 4]; fn f() -> (r: bool) ensures r == forall i in 0..T.len: T[i] < 4 { return true; }",
        "const T: [u8; 4] = [1, 2, 3, 4]; fn f(i: u8, j: u8) -> (r: bool) requires i < 4 and j < 4 ensures r { return T[i] + T[j] != 7; }",
        "fn f(a: [i64], x: i64) -> (r: i32) requires a.len > 0 and forall i in 0..a.len: a[i] < x ensures x > -9223372036854775807 { return 1; }",
        "fn f(a: [u8; 1000000]) -> (r: i32) requires forall i in 0..999999: a[i] <= a[i + 1] ensures a[0] <= a[1000] and a[1000] < 255 { return 1; }",
        "fn f(a: [u8; 6]) -> (r: i32) requires forall i in 0..6, j in 0..6: a[i] + 5 >= a[j] ensures a[0] + 4 >= a[5] { return 1; }",
        "fn f(a: [i32], n: u64) -> (r: bool) requires n <= a.len ensures r == forall i in 0..n: a[i] == 0 { let mut k = 0; while k < n invariant k <= n and forall i in 0..k: a[i] == 0 decreases n - k { if a[k] != 0 { return false; } k = k + 1; } return n > 0; }",
        "fn main() { let mut a = [0; 3]; let mut k = 0; while k < 3 invariant 0 <= k decreases 3 - k { a[k] = 9; k = k + 1; } let b = [1, 2, 3, 4]; if a[2] == 0 { print(b[a[0] / 100000000]); } }",
        "fn f(a: [i32; 3]) -> (r: i32) ensures (forall i in 0..3: a[i] == 0) or (forall i in 0..3: a[i] != 0) { return 1; }",
        "fn f(a: [i32]) -> (r: i32) ensures (forall i in 0..a.len: a[i] <= 0) or not (forall i in 0..a.len: a[i] <= 1) { return 1; }",
        "fn f(a: [u16; 70000], i: u32) -> (r: u16) requires i < 70000 and forall k in 0..65536: a[k] == 1 ensures r == 1 { return a[i]; }",
    ] {
        let p = check(src).err().unwrap_or_else(|| panic!("proven, but it is wrong: {src}"));
        assert!(p[0].code >= "AP0300" && p[0].code != "AP0391", "{src}\n{p:?}");
    }
    yes(&[
        "fn f(n: i32) -> (r: i32) requires forall i in 0..n: i < 5 ensures n <= 5 { return 1; }",
        "fn f(n: i64) -> (r: i32) requires forall i in 0..n: i % 7 != 6 ensures n <= 6 { return 1; }",
        "fn f(n: i32) -> (r: i32) requires forall i in -n..n: i / -3 <= 2 ensures n <= 9 { return 1; }",
        "fn f(a: [bool; 3]) -> (r: bool) requires a[0] != a[1] ensures not forall i in 0..3, j in i + 1..3: a[i] != a[j] { return true; }",
        "fn f(a: [u8; 1000000]) -> (r: i32) requires forall i in 0..1000000, j in i..1000000: a[i] <= a[j] ensures a[0] <= a[1000] { return 1; }",
        "fn f(a: [u8; 1000]) -> (r: i32) requires forall i in 0..999: a[i] <= a[i + 1] ensures a[0] <= a[30] { return 1; }",
        "fn f(n: i32) -> (r: i32) requires forall i in -n..n: i / -3 <= 2 ensures n <= 8 { return 1; }",
    ]);
    // True, but it needs 300 steps from one element to the next. That is not settled, and not proven.
    let p = check("fn f(a: [u8; 1000]) -> (r: i32) requires forall i in 0..999: a[i] <= a[i + 1] ensures a[0] <= a[300] { return 1; }").unwrap_err();
    assert_eq!((p[0].code, exit_code(&p)), ("AP0393", 3));
}

/// An element inside a product: the instance is used, and an example is only shown when it really fails.
#[test]
fn elements_in_products() {
    let f = "fn f(a: [u64], k: u64, m: u64) -> (r: u64) requires k < a.len and m < 1000 requires forall i in 0..a.len: a[i] < 1000 ensures r == a[k] * m { return a[k] * m; }";
    let g = "const N = 8; const B = 1000; fn g(m: [i64; N], at: u32, by: i64) -> (r: i64) requires at < N and -B < by < B requires forall x in 0..N: -B < m[x] and m[x] < B ensures r == by * m[at] { return by * m[at]; }";
    let times = "fn times(a: [u64], m: u64) -> (r: [u64; a.len]) requires m < 1000000000 requires forall i in 0..a.len: a[i] < 1000000000 ensures forall i in 0..a.len: r[i] < 1000000000 {
        let mut r = a; let mut carry: u64 = 0; let mut k: u64 = 0;
        while k < a.len invariant k <= a.len and carry < 1000000000 invariant forall i in 0..a.len: r[i] < 1000000000 decreases a.len - k { let all = a[k] * m + carry; r[k] = all % 1000000000; carry = all / 1000000000; k += 1; }
        return r; }";
    yes(&[f, g, times]);
    // Too large a product: refused, and if there is an example it fits what the function requires.
    for src in [f.replace("a[i] < 1000 ", "a[i] < 100000000000000000 "), g.replace("m[x] < B", "m[x] < 9223372036854775807")] {
        let p = check(&src).expect_err(&src);
        assert!(["AP0301", "AP0393", "AP0392"].contains(&p[0].code), "{p:?}");
    }
}

/// One-line functions of arrays are written out in a contract, with their own lengths, and their places are proven there.
#[test]
fn short_functions_of_arrays() {
    let at = "fn at(a: [i32], k: i64) -> (r: i32) requires 0 <= k < a.len = a[k]; fn first(a: [i32]) -> (r: i32) requires a.len > 0 = a[0]; fn half(n: i64) -> (r: i64) = n / 2; fn pos(x: i32) -> (r: bool) = x > 0; ";
    let with = |s: &str| format!("{at}{s}");
    for good in [
        "fn f(a: [i32]) -> (r: i32) requires a.len > 2 and first(a) < 100 ensures r == at(a, 0) + 1 { return a[0] + 1; }",
        "fn f(a: [i32], k: i64) -> (r: bool) requires (0 <= k and k < a.len) implies at(a, k) > 0 ensures r { return true; }",
        "fn f(a: [i32]) -> (r: i32) requires a.len > 3 and forall i in 0..half(a.len): a[i] >= first(a) ensures r >= first(a) { return a[1]; }",
    ] {
        yes(&[&with(good)]);
    }
    no("AP0311", &[&with("fn f(a: [i32]) -> (r: i32) ensures r >= first(a) { return 2147483647; }"), &with("fn f(a: [i32], k: i64) -> (r: bool) requires k > 5 implies at(a, k) > 0 { return true; }")]);
    // Half of the elements are known, this is not one of them.
    let p = check(&with("fn f(a: [i32]) -> (r: i32) requires a.len > 3 and forall i in 0..half(a.len): a[i] >= first(a) ensures r >= first(a) { return a[3]; }")).unwrap_err();
    assert!(exit_code(&p) != 0 && p[0].code != "AP0311", "{p:?}");
    no("AP0206", &[&with("fn f(a: [i32]) -> (r: bool) requires forall i in 0..a.len: pos(a[i]) { return true; }")]);
    no("AP0205", &["fn all(a: [i32]) -> (r: bool) = forall i in 0..a.len: a[i] > 0;"]);
    no("AP0001", &["fn m(a: [u8]) -> (r: [u8; a.len]) = a;"]);
    // `[0; a.len]` has the length that `a` has for the caller, also when the called function has another `a`.
    let lengths = "fn long(a: [i32], b: [i32]) -> (r: u64) = b.len;
        fn g(b: [i32], a: [i32]) -> (r: u64) ensures r == long(b, [0; a.len]) { return a.len; }
        fn h(x: [i32]) -> (r: u64) requires x.len == 3 ensures r == 4 { return g(x, [1, 2, 3, 4]); }";
    yes(&[lengths]);
    no("AP0303", &[&lengths.replace("r == 4", "r == 3")]);
}

#[test]
fn chains_and_short_changes() {
    let f = "fn f(a: [i32]) -> (r: i32) requires a.len > 0 and forall i in 0..a.len: 0 <= a[i] < 10 ensures 0 <= r < 10 { return a[a.len - 1]; }";
    yes(&[f, "fn f(a: [u8], k: u32) -> (r: [u8; a.len]) requires k < a.len and a[k] < 9 ensures r[k] == a[k] + 1 { let mut r = a; r[k] += 1; return r; }"]);
    no("AP0303", &[&f.replace("a[i] < 10", "a[i] <= 10")]);
    no("AP0311", &["fn f(a: [u8], k: u32) -> (r: [u8; a.len]) { let mut r = a; r[k] += 1; return r; }"]);
}

/// What the interpreter and the machine code print.
fn prints(src: &str, text: &str) {
    let program = check(src).unwrap_or_else(|p| panic!("{src}\n{p:?}"));
    let mut m = interp::Machine::new(&program);
    m.passes = 1000;
    m.call(m.functions["main"], &[]).unwrap();
    assert_eq!(m.printed, text, "{src}");
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    assert_eq!(built::run(&program), (Some(0), text.to_string()), "{src}");
}

/// A name is free after its block, and the next one may be another kind of array or a number.
#[test]
fn a_name_is_used_again() {
    prints("fn f(a: [i32; 2], c: bool) -> (r: [i32; 2]) ensures not c implies r[0] == a[0] ensures c implies r[0] == 9 {
    if c { let r = [9, 9]; return r; }
    let r = a; return r;
}
fn g(a: [i32; 2], c: bool) -> (r: i32) ensures r == (if c { 9 } else { a[1] }) {
    if c { let mut x = a; x[1] = 9; return x[1]; }
    let x = a[1];
    if x > 5 { let y = [1, 2, 3]; if y[2] == 3 { return x; } }
    let mut y = [x, 7]; y[1] += 1;
    return y[0];
}
fn main() { let v = [3, 4]; let p = f(v, true); let q = f(v, false); print(p[0], \" \", q[0], \" \", v[0], \" \", g(v, true), \" \", g(v, false), \" \", g([1, 8], false)); }", "9 3 3 9 4 8\n");
}

/// Each way out of a function that changes its input in its place gives the right array, and the caller's own one stays.
#[test]
fn every_way_out_of_a_change() {
    prints("fn wrong(a: [i64; 1000]) -> (r: [i64; 1000]) ensures r[0] == -1 { let mut r = a; r[0] = -1; return r; }
fn f(m: [i64; 1000], k: u64) -> (r: [i64; 1000]) requires k < 1000 {
  if k == 5 { let o = m; return o; }
  if k == 6 { return [7; 1000]; }
  let mut r = m;
  if k > 900 { return wrong(r); }
  if k > 800 { let z = r[3]; return if z == 3 { r } else { wrong(r) }; }
  r[k] = 3;
  if k > 700 { return m2(r, r); }
  return r;
}
fn m2(a: [i64; 1000], b: [i64; 1000]) -> (r: [i64; 1000]) { let mut r = a; r[1] = 5; r[2] = b[1]; return r; }
fn slow(m: [i64; 1000]) -> (r: [i64; 1000]) { let mut r = m; r[1] = 5; r[2] = m[1]; return r; }
fn main() {
  let mut x = [0; 1000]; let old = x;
  x = f(x, 3); print(x[3], x[0]);
  x = f(x, 801); print(x[0]);
  x = f(x, 750); print(x[750], \" \", x[1], \" \", x[2]);
  x = f(x, 901); print(x[0], x[750]);
  x = f(x, 5); print(x[0], x[750]);
  x = slow(x); print(x[2]);
  let y = f(x, 6); print(y[999], x[999], old[3]);
  let mut i = 0;
  while i < 500 invariant 0 <= i <= 500 decreases 500 - i { x = f(x, 950); i += 1; }
}", "30\n0\n3 5 0\n-13\n-13\n5\n700\n");
}

/// The programs in examples/arrays stay proven and print what they should.
#[test]
fn examples() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/examples/arrays/");
    let printed = [
        ("binary_search", "3 6\n"), ("checksum", "0\n"), ("clear_rows", "0000000000\n0000000000\n0000000000\n3333033333\n"),
        ("collision", "true false false true\n"), ("highest", "the highest score is 870\n"), ("insertion_sort", "-2 0 1 5 5 9\n"),
        ("linear_search", "2 6\n"), ("reverse", "54321\n"), ("merge", "3377\n"), ("platform", "319 479\n"), ("rectangle", "990000\n"), ("snake", "66 34 33 1110\n"),
        ("tile_map", "111111111\n100020011\n101110011\n111111111\n"),
    ];
    assert_eq!(std::fs::read_dir(dir).unwrap().count(), printed.len());
    for (name, text) in printed {
        let program = check(&std::fs::read_to_string(format!("{dir}{name}.arcp")).unwrap()).unwrap_or_else(|p| panic!("{name}: {p:?}"));
        let mut m = interp::Machine::new(&program);
        m.passes = u64::MAX;
        m.call(m.functions["main"], &[]).unwrap();
        println!("{name}: {:?}", m.printed);
        assert_eq!(m.printed, text, "{name}");
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        assert_eq!(built::run(&program), (Some(0), text.to_string()), "{name}");
    }
}

/// Loops over arrays without an invariant: what is offered is enough, and says it with a `forall`.
#[test]
fn missing_invariants_are_offered() {
    for src in [
        "fn f(a: [i32]) -> (r: [i32; a.len])\nensures forall i in 0..a.len: r[i] == 0\n{\nlet mut r = a;\nlet mut k = 0;\nwhile k < a.len\ndecreases a.len - k\n{\nr[k] = 0;\nk = k + 1;\n}\nreturn r;\n}",
        "fn f(a: [i32; 50], x: i32) -> (r: bool)\nensures r == forall i in 0..50: a[i] == x\n{\nlet mut k = 0;\nwhile k < 50\ndecreases 50 - k\n{\nif a[k] != x { return false; }\nk = k + 1;\n}\nreturn true;\n}",
        // What is not reached yet has to stay what it was. And a name that is used twice.
        "fn f(a: [i32]) -> (r: [i32; a.len])\nrequires forall i in 0..a.len: a[i] < 100\nensures forall i in 0..a.len: r[i] == a[i] + 1\n{\nlet mut r = a;\nlet mut i = 0;\nwhile i < a.len\ndecreases a.len - i\n{\nr[i] = r[i] + 1;\ni = i + 1;\n}\nreturn r;\n}",
        // From the back.
        "fn f(a: [i32; 9]) -> (r: [i32; 9])\nensures forall i in 0..9: r[i] == i\n{\nlet mut r = a;\nlet mut k = 8;\nwhile k >= 0\ndecreases k + 1\n{\nr[k] = k as i32;\nk = k - 1;\n}\nreturn r;\n}",
        "fn f(a: [i32], x: i32) -> (r: u64)\nrequires forall i in 0..a.len, j in i..a.len: a[i] <= a[j]\nensures r <= a.len\nensures r < a.len implies a[r] == x\nensures r == a.len implies forall i in 0..a.len: a[i] != x\n{\nlet mut low = 0;\nlet mut high = a.len;\nwhile low < high\ndecreases high - low\n{\nlet mid = (low + high) / 2;\nif a[mid] == x { return mid; }\nif a[mid] < x { low = mid + 1; } else { high = mid; }\n}\nreturn a.len;\n}",
    ] {
        let problems = check(src).expect_err("it has no invariant");
        let better = paste::paste(src, &problems).unwrap_or_else(|| panic!("nothing is offered for\n{src}\n{problems:?}"));
        assert!(better.contains("invariant forall") && check(&better).is_ok(), "{better}\n{:?}", check(&better).err());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod built {
    use super::*;
    use arcproof::{ast::Function, parser, types, x86};
    use std::sync::atomic::{AtomicU32, Ordering};

    static COUNT: AtomicU32 = AtomicU32::new(0);

    /// The exit code, or none when the program was stopped, and what it printed. With a stack of 256 KB.
    pub fn run(program: &[Function]) -> (Option<i32>, String) {
        let (code, out, _) = run_with(program, &[]);
        (code, out)
    }

    /// The same with inputs, and what it says on the error output.
    fn run_with(program: &[Function], inputs: &[&str]) -> (Option<i32>, String, String) {
        let file = std::env::temp_dir().join(format!("arcproof-array-{}-{}", std::process::id(), COUNT.fetch_add(1, Ordering::Relaxed)));
        std::fs::write(&file, x86::linux(program)).unwrap();
        std::fs::set_permissions(&file, std::os::unix::fs::PermissionsExt::from_mode(0o755)).unwrap();
        let out = std::process::Command::new("sh").args(["-c", "ulimit -c 0; ulimit -s 256; exec \"$0\" \"$@\""]).arg(&file).args(inputs).output().unwrap();
        std::fs::remove_file(&file).unwrap();
        (out.status.code(), String::from_utf8(out.stdout).unwrap(), String::from_utf8(out.stderr).unwrap())
    }

    /// Without the proof.
    fn unproven(src: &str) -> Vec<Function> {
        let mut p = parser::parse(src).unwrap();
        types::check(&mut p).unwrap_or_else(|e| panic!("{src}\n{e:?}"));
        p
    }

    #[test]
    fn a_large_array_does_not_break_the_stack() {
        let src = "const N = 20000000;
            fn fill(a: [u8; N]) -> (r: [u8; N]) ensures forall i in 0..N: r[i] == 1 { let mut r = a; let mut k = 0; while k < N invariant 0 <= k and k <= N and forall i in 0..k: r[i] == 1 decreases N - k { r[k] = 1; k = k + 1; } return r; }
            fn main() { let mut x: [u8; N] = [0; N]; let old = x; x = fill(x); print(x[0], x[N - 1], old[N - 1]); }";
        assert_eq!(run(&check(src).unwrap()), (Some(0), "110\n".into()));
        // Not in the file.
        assert!(x86::linux(&check(src).unwrap()).len() < 20_000);
        let p = check("fn main() { let a: [u64; 200000000] = [1; 200000000]; print(a[5]); }").unwrap();
        assert!(x86::try_linux(&p).is_err());
    }

    /// 10000 changes of an array of 10 MB: copying it each time would be 100 GB.
    #[test]
    fn an_array_that_is_replaced_is_not_copied() {
        let src = "const N = 10000000;
            fn put(a: [u8], k: u64, v: u8) -> (r: [u8; a.len]) requires k < a.len ensures r[k] == v { let mut r = a; r[k] = v; return r; }
            fn main() { let mut x: [u8; N] = [0; N]; let mut k: u64 = 0; while k < 10000 invariant k <= 10000 decreases 10000 - k { x = put(x, k, 3); k = k + 1; } print(x[9999], x[10000]); }";
        let p = check(src).unwrap();
        let start = std::time::Instant::now();
        assert_eq!(run(&p), (Some(0), "30\n".into()));
        assert!(start.elapsed().as_millis() < 1500, "{:?}", start.elapsed());
    }

    /// A proven program never has a wrong index. If a mistake in ArcProof lets one through, the program stops.
    #[test]
    fn a_wrong_index_stops_the_program() {
        for (i, ok) in [("3", false), ("2", true), ("-1", false), ("0", true), ("4294967296", false), ("-9223372036854775808", false)] {
            for with in [format!("let mut a: [i32; 3] = [7; 3]; let i = {i}; a[i] = 5; print(1);"), format!("let a: [i32; 3] = [7; 3]; let i = {i}; print(a[i] - 6);"), format!("let i = {i}; print(g([1, 2, 3], i));")] {
                let src = format!("fn g(a: [i32], i: i64) -> (r: i32) {{ let x = a[i]; return 1; }} fn main() {{ {with} }}");
                let (code, text) = run(&unproven(&src));
                assert_eq!((code == Some(0), text.as_str()), (ok, if ok { "1\n" } else { "" }), "{src}");
            }
        }
    }

    /// The lowest and highest value of each type, in each way to make an array, and the elements next to a changed one.
    #[test]
    fn every_kind_of_element() {
        for (ty, lo, hi) in [("i8", "-128", "127"), ("i16", "-32768", "32767"), ("i32", "-2147483648", "2147483647"), ("i64", "-9223372036854775808", "9223372036854775807"),
            ("u8", "0", "255"), ("u16", "0", "65535"), ("u32", "0", "4294967295"), ("u64", "0", "18446744073709551615"), ("bool", "false", "true")] {
            let src = format!("const T: [{ty}; 3] = [{lo}, {hi}, {lo}];
                fn id(x: {ty}) -> (r: {ty}) ensures r == x {{ return x; }}
                fn swap(a: [{ty}]) -> (r: [{ty}; a.len]) requires a.len == 3 {{ let mut r = a; let x = r[0]; r[0] = r[1]; r[1] = x; return r; }}
                fn other(a: [{ty}], c: bool) -> (r: [{ty}; a.len]) {{ if c {{ return a; }} return [{hi}; a.len]; }}
                fn main() {{
                    let mut a: [{ty}; 5] = [{lo}; 5]; a[2] = {hi}; print(a[0], \" \", a[1], \" \", a[2], \" \", a[3], \" \", a[4]);
                    let mut b: [{ty}; 5] = [{hi}; 5]; b[2] = {lo}; print(b[0], \" \", b[1], \" \", b[2], \" \", b[3], \" \", b[4]);
                    let c = [id({hi}), id({lo}), id({hi})]; let d = swap(c); print(c[0], \" \", c[1], \" \", c[2], \" \", d[0], \" \", d[1], \" \", d[2]);
                    let e = other(T, true); let f = other(T, false); print(T[0], \" \", T[1], \" \", e[1], \" \", e[2], \" \", f[0], \" \", f[2]);
                    let g = other(if e[1] == {hi} {{ c }} else {{ T }}, true); print(g[0], \" \", g[1]);
                }}");
            let program = check(&src).unwrap_or_else(|p| panic!("{src}\n{p:?}"));
            let text = format!("{lo} {lo} {hi} {lo} {lo}\n{hi} {hi} {lo} {hi} {hi}\n{hi} {lo} {hi} {lo} {hi} {hi}\n{lo} {hi} {hi} {lo} {hi} {hi}\n{hi} {lo}\n");
            assert_eq!(run(&program), (Some(0), text.clone()), "{src}");
            let mut m = interp::Machine::new(&program);
            m.call(m.functions["main"], &[]).unwrap();
            assert_eq!(m.printed, text, "{src}");
        }
    }

    /// Two inputs of any length: each has its own, also for what is made from it.
    #[test]
    fn every_array_has_its_own_length() {
        let src = "fn last(a: [i32], b: [i32]) -> (r: i32) requires a.len > 0 and b.len > 0 {
                let mut x: [i32; a.len] = [1; a.len]; let mut y: [i32; b.len] = b;
                x[a.len - 1] = a[a.len - 1]; y[0] = 0;
                if a.len < b.len { return y[b.len - 1]; }
                return x[a.len - 1];
            }
            fn main() { print(last([1, 2], [3, 4, 5, 6, 7]), \" \", last([1, 2, 3, 4, 5], [6, 7]), \" \", last([8], [9])); }";
        let program = check(src).unwrap_or_else(|p| panic!("{src}\n{p:?}"));
        assert_eq!(run(&program), (Some(0), "7 5 8\n".into()));
    }

    /// What `main` requires is checked when the program starts, also when a function for arrays of any length works it out.
    #[test]
    fn inputs_choose_an_element() {
        let src = "const T: [i32; 4] = [5, 6, 7, 8];
            fn long(a: [i32]) -> (r: u64) ensures r == a.len { return a.len; }
            fn main(i: u64) requires i < long(T) and T[i] != 7 { print(T[i]); }";
        let program = check(src).unwrap_or_else(|p| panic!("{p:?}"));
        for (given, code, text) in [("0", 0, "5\n"), ("3", 0, "8\n"), ("2", 64, ""), ("4", 64, ""), ("18446744073709551615", 64, ""), ("-1", 64, "")] {
            let (end, out, said) = run_with(&program, &[given]);
            assert_eq!((end, out.as_str()), (Some(code), text), "{given}");
            assert_eq!(said.contains("long(T)"), code == 64, "{said}");
        }
        no("AP0311", &["const T: [i32; 4] = [5, 6, 7, 8]; fn main(i: u64) { print(T[i]); }", "const T: [i32; 4] = [5, 6, 7, 8]; fn main(i: u64) requires T[i] != 7 { print(1); }"]);
        no("AP0109", &["fn main(a: [i32; 4]) { print(a[0]); }", "fn main(a: [i32]) { print(1); }"]);
        no("AP0205", &["fn main(n: i64) requires forall i in 0..n: i < 5 { print(1); }"]);
    }

    /// The same array given twice, an old one kept, and calls in calls: nobody sees that an array was changed in its place.
    #[test]
    fn an_array_never_changes_under_another_name() {
        let src = "fn f(a: [u8], b: [u8; a.len]) -> (r: [u8; a.len]) requires a.len == 2 { let mut r = a; r[0] = b[1]; r[1] = b[0]; return r; }
            fn main() {
                let mut x = [1, 2]; let mut y = x; let old = x;
                x = f(x, x); print(x[0], x[1], y[0], y[1], old[0], old[1]);
                x = f(x, y); print(x[0], x[1], y[0], y[1]);
                y = f(f(x, y), f(y, y)); print(x[0], x[1], y[0], y[1]);
                let mut z = [1, 2, 3]; z = [z[2], z[0], z[1] + z[0]]; print(z[0], z[1], z[2]);
                x = f(old, f(x, old)); print(x[0], x[1], old[0], old[1]);
                let mut k = 0;
                while k < 3 invariant 0 <= k decreases 3 - k { let w = x; x = f(w, x); print(w[0], w[1], x[0], x[1]); k = k + 1; }
            }";
        let program = check(src).unwrap();
        let mut m = interp::Machine::new(&program);
        m.passes = 100;
        m.call(m.functions["main"], &[]).unwrap();
        assert_eq!(m.printed.lines().next(), Some("211212"));
        assert_eq!(m.printed.lines().nth(3), Some("313"));
        assert_eq!(run(&program), (Some(0), m.printed.clone()));
    }
}

/// Numbers in a contract have no size, so an element of an array that is written there can be outside its type.
#[test]
fn elements_that_do_not_fit() {
    let get = "fn get(a: [u8], k: u64) -> (r: u8) requires k < a.len = a[k]; fn first(a: [u8; 1]) -> (r: u8) = a[0]; ";
    for f in [
        "fn f(x: u8, k: u64) -> (r: u8) requires k < 2 ensures get([x + 1, x + 1], k) <= 255 { return 0; }",
        "fn f(x: u8, k: u64) -> (r: u8) requires k < 2 ensures get([x + 1; 2], k) <= 255 { return 0; }",
        "fn f(x: u8, k: u64) -> (r: u8) requires k < 2 ensures get([x - 1, 0], k) >= 0 { return 0; }",
        "fn f(x: u8, y: u8, k: u64) -> (r: u8) requires k < 2 ensures get([x + y, x + y], k) <= 255 { return 0; }",
        "fn f(k: u64) -> (r: u8) requires k < 2 ensures get([300, 300], k) == 5 { return 0; }",
        "fn f(x: u8, c: bool) -> (r: u8) ensures first(if c { [x + 1] } else { [x + 1] }) <= 255 { return 0; }",
    ] {
        no("AP0303", &[&format!("{get}{f}")]);
    }
    yes(&[
        &format!("{get}fn f(x: u8, k: u64) -> (r: u8) requires k < 2 ensures get([x + 1, x + 1], k) == x + 1 {{ return 0; }}"),
        &format!("{get}fn f(x: u8, k: u64) -> (r: u8) requires k < 2 and x < 9 ensures get([x + 1, x + 2], k) <= 10 {{ return 0; }}"),
    ]);
}

/// That a value fits is only known on the path that puts it in an array. On another path it does not have to fit.
#[test]
fn elements_of_another_path() {
    no("AP0303", &[
        "fn f(a: [u8; 4], x: u8, i: u64, j: u64) -> (r: u8) requires i < 4 and j < 4 ensures r == 7 {
           let mut b = a; if x < 255 { b[i] = x + 1; if b[j] == 0 { return 7; } } if x == 255 and i == j { return 3; } return 7; }",
        "fn f(x: u8, j: u64) -> (r: u8) requires j < 2 ensures r == 7 {
           if x < 255 { let b = [x + 1, x + 1]; if b[j] == 0 { return 7; } } if x == 255 { return 3; } return 7; }",
        "fn f(x: u8, j: u64) -> (r: u8) requires j < 2 ensures r == 7 {
           if x < 255 { let b = [x + 1; 2]; if b[j] == 0 { return 7; } } if x == 255 { return 3; } return 7; }",
        "fn f(x: i64, j: u64) -> (r: u8) requires j < 2 ensures r == 7 {
           if 0 <= x and x < 256 { let b = [x as u8, x as u8]; if b[j] == 77 { return 7; } } if x == 300 { return 3; } return 7; }",
    ]);
    // On its own path it is known to fit, however the array was made.
    yes(&[
        "fn f(a: [u8; 4], x: u8, i: u64, j: u64) -> (r: u16) requires i < 4 and j < 4 and x < 255 ensures r <= 256 { let mut b = a; b[i] = x + 1; return b[j] as u16 + 1; }",
        "fn f(a: [u8; 4], x: u8, i: u64, j: u64) -> (r: u16) requires i < 4 and j < 4 ensures r <= 256 { let mut b = a; if x < 255 { b[i] = x + 1; } return b[j] as u16 + 1; }",
        "fn f(x: u8, c: bool, j: u64) -> (r: u8) requires j < 2 and x > 0 { let b = if c { [x - 1, 3] } else { [0; 2] }; return b[j] / 2; }",
    ]);
}

/// While the places in a contract are asked for, a `forall` in it means what it says.
#[test]
fn places_behind_a_forall() {
    no("AP0311", &[
        "fn f(a: [i32; 4]) -> (r: i32) ensures (forall i in 0..4: (i / 2) * 2 + i % 2 == i) implies a[1000] == a[1000] { return 0; }",
        "fn f(a: [i32; 4]) -> (r: i32) ensures (forall i in 0..4: i % 2 < 2) implies a[1000] == a[1000] { return 0; }",
        "fn f(a: [i32; 4]) -> (r: i32) ensures (forall i in 0..4: a[i] == a[i]) implies a[4] == a[4] { return 0; }",
        "fn f(a: [i32; 4]) -> (r: i32) requires (forall i in 0..4: i / 2 <= 1) implies a[4] == a[4] { return 0; }",
        "fn f(a: [i32; 4]) -> (r: i32) ensures forall i in 0..9: a[i / 2] == a[i / 2] { return 0; }",
    ]);
    yes(&[
        "fn f(a: [i32; 4], k: u64) -> (r: i32) ensures (forall i in 0..4: i + k < 8) implies a[k / 2] == a[k / 2] { return 0; }",
        "fn f(a: [i32; 4], k: u64) -> (r: i32) ensures (forall i in 0..4: i / 2 + k < 3) implies a[k] == a[k] { return 0; }",
        "fn f(a: [i32; 4]) -> (r: i32) ensures forall i in 0..8: a[i / 2] == a[i / 2] { return 0; }",
    ]);
}

#[test]
fn arrays_that_stopped_the_compiler() {
    prints("fn main() { let a = [1, 2]; let b = [3, 4]; let c = if true { a } else { b }; let d = if false { a } else { b }; print(c[0], d[0]); }", "13\n");
    prints("fn get(a: [u8], k: u64) -> (r: u8) requires k < a.len = a[k];
        fn f(k: u64) -> (r: u8) requires k < 2 ensures r == get([3, 3], k) { return 3; } fn main() { print(f(1)); }", "3\n");
    // One that is too large alone, and two that are together. The size is refused before memory is taken for it.
    for src in [
        "const T: [u64; 1000000000] = [1; 1000000000]; fn main() { let k = 5; print(T[k]); }",
        "const T: [u8; 600000000] = [1; 600000000]; const U: [u8; 600000000] = [2; 600000000]; fn main() { let k = 5; print(T[k], U[k]); }",
    ] {
        let wrong = arcproof::x86::try_linux(&check(src).unwrap()).expect_err("it is too large");
        assert!(wrong.contains("is the most"), "{wrong}");
    }
}

/// After the last pass `decreases` can name an element that is not there. That proves nothing false: a loop goes on only when the
/// place is inside, and the element is always the same.
#[test]
fn decreases_with_elements() {
    yes(&["fn f() -> (r: u64) { let a = [0; 3]; let mut k = 0u64; while k < 3 decreases a[k] + 3 - k { k += 1; } return k; }"]);
    no("AP0311", &["fn f() -> (r: u64) { let a = [0; 3]; let mut k = 0u64; while k < 4 decreases a[k] + 4 - k { k += 1; } return k; }"]);
    no("AP0309", &["fn f(a: [u8; 3]) -> (r: u64) { let mut k = 0u64; while k < 3 decreases a[k] { k += 1; } return k; }"]);
}
