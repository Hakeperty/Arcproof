//! Shorter ways to write things: `+=`, comparisons that follow each other, numbers with their type, one-line functions and calls
//! of them in contracts, and names that are used again after their block.

#[path = "support/interp.rs"]
mod interp;
#[path = "support/paste.rs"]
mod paste;

use arcproof::check;
use interp::Machine;

fn proven(src: &str) {
    check(src).unwrap_or_else(|p| panic!("{p:?}\n{src}"));
}

fn refused(code: &str, src: &str) {
    let p = check(src).expect_err(src);
    assert_eq!(p[0].code, code, "{p:?}\n{src}");
}

/// What `main` prints, by the interpreter and by the program that is built.
#[cfg_attr(not(all(target_os = "linux", target_arch = "x86_64")), allow(unused_variables))]
fn prints(name: &str, src: &str, want: &str) {
    let program = check(src).unwrap_or_else(|p| panic!("{p:?}\n{src}"));
    let mut m = Machine::new(&program);
    m.call(m.functions["main"], &[]).unwrap();
    assert_eq!(m.printed, want);
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let file = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("short-{name}"));
        let _ = std::fs::remove_file(&file);
        std::fs::write(&file, arcproof::x86::linux(&program)).unwrap();
        std::fs::set_permissions(&file, std::os::unix::fs::PermissionsExt::from_mode(0o755)).unwrap();
        let ran = std::process::Command::new(&file).output().unwrap();
        assert!(ran.status.success(), "{:?}", ran.status);
        assert_eq!(String::from_utf8(ran.stdout).unwrap(), want);
    }
}

#[test]
fn a_name_changes_by_an_amount() {
    prints("amount", "fn main() { let mut x = 10; x += 5; print(x); x -= 3 - 1; print(x); x *= 2 + 3; print(x); }", "15\n13\n65\n");
    refused("AP0301", "fn f(a: u8) -> (r: u8) { let mut x = a; x += 1; return x; }");
    refused("AP0104", "fn f(a: u8) -> (r: u8) { let x = a; x -= 1; return x; }");
    refused("AP0103", "fn f(a: u8, b: u16) -> (r: u8) { let mut x = a; x += b; return x; }");
}

#[test]
fn comparisons_follow_each_other() {
    for (short, long) in [("a < b <= c", "a < b and b <= c"), ("a > b > c >= 3", "a > b and b > c and c >= 3"), ("0 <= a - b < 10", "0 <= a - b and a - b < 10")] {
        // In a body and in a contract.
        let f = |x: &str, y: &str| format!("fn f(a: i8, b: i8, c: i8) -> (r: bool) requires a >= 0 and b >= 0 ensures r == ({x}) {{ return {y}; }}");
        proven(&f(long, short));
        proven(&f(short, long));
    }
    proven("fn f(a: i32) -> (r: bool) ensures r == (not (0 <= a < 10)) { return not 0 <= a < 10; }");
    for bad in ["a < b > c", "a == b == c", "a < b == c", "a != b < c", "a >= b < c"] {
        refused("AP0001", &format!("fn f(a: i32, b: i32, c: i32) -> (r: bool) {{ return {bad}; }}"));
    }
    refused("AP0303", "fn f(a: i32) -> (r: i32) ensures 0 <= r < 10 { return a % 11; }");
    // What is in the middle is in the tree twice, but wrong only once.
    let p = check("fn f(a: i32) -> (r: bool) { return 0 < a + 1 < 5; }").unwrap_err();
    assert_eq!(p.len(), 1, "{p:?}");
    // Inside each other they would double each time.
    let mut deep = String::from("a");
    for _ in 0..40 {
        deep = format!("if 0 < {deep} < 9 {{ 1 }} else {{ 0 }}");
    }
    refused("AP0002", &format!("fn f(a: i32) -> (r: i32) {{ return {deep}; }}"));
}

#[test]
fn a_number_can_have_its_type_with_it() {
    proven("fn f(a: u32) -> (r: u64) requires a < 5 ensures r == a + 2000 { let x = 0u32 + a; return x as u64 + 2000u64; }");
    proven("fn f() -> (r: i8) ensures r == -128 { return -128i8; }");
    proven("fn f() -> (r: u64) ensures r == 1000000 { let x = 1_000_000u64; return x; }");
    refused("AP0103", "fn f() -> (r: u32) { return 1u64; }");
    refused("AP0103", "fn f(a: u32) -> (r: u32) requires a < 9 { return a + 1i32; }");
    refused("AP0105", "fn f() -> (r: u8) { return 256u8; }");
    refused("AP0105", "fn f() -> (r: u8) { return -1u8; }");
    refused("AP0001", "fn f() -> (r: u8) { return 1u7; }");
    refused("AP0001", "fn f() -> (r: bool) { return 1bool; }");
}

/// Too large for an i64 and not for a u64: then it is a u64.
#[test]
fn a_very_large_number_is_a_u64() {
    proven("fn f(a: u64) -> (r: bool) ensures r == (a == 18446744073709551615) { let max = 18446744073709551615; return a == max; }");
    prints("large", "fn main() { let max = 18446744073709551615; print(max); print(9223372036854775808); print(-9223372036854775808); }", "18446744073709551615\n9223372036854775808\n-9223372036854775808\n");
    refused("AP0105", "fn main() { let max = 18446744073709551616; print(max); }");
    refused("AP0105", "fn f(a: i64) -> (r: bool) { return a < 9223372036854775808; }");
    let p = check("fn f(a: i64) -> (r: bool) { let max = 18446744073709551615; return a == max; }").unwrap_err();
    assert_eq!((p[0].code, p[0].text.as_str()), ("AP0103", "expected i64, found u64"));
}

const DAYS: &str = "
fn is_leap(year: u32) -> (leap: bool) = year % 4 == 0 and (year % 100 != 0 or year % 400 == 0);
fn days_in_month(year: u32, month: u32) -> (days: u32)
  requires 1 <= month <= 12
  = if month == 2 { if is_leap(year) { 29 } else { 28 } } else if month == 4 or month == 6 or month == 9 or month == 11 { 30 } else { 31 };
";

#[test]
fn one_line_functions_are_their_own_contract() {
    proven("fn minutes(h: u16, n: u16) -> (m: u16) requires h < 24 and n < 60 = h * 60 + n;\nfn g() -> (r: u16) ensures r == 754 { return minutes(12, 34); }");
    // Also with `as`, a product, and more that it promises.
    proven("fn area(w: u32, h: u32) -> (a: u64) = w as u64 * h as u64;\nfn g(w: u32, h: u32) -> (r: bool) ensures r { return area(w, h) == w as u64 * h as u64; }");
    proven("fn clamp(x: i32) -> (r: i32) ensures 0 <= r <= 255 = if x < 0 { 0 } else if x > 255 { 255 } else { x };");
    // It is proven like any other function.
    refused("AP0301", "fn minutes(h: u16, n: u16) -> (m: u16) = h * 60 + n;");
    refused("AP0303", "fn half(a: i32) -> (r: i32) ensures r < a = a / 2;");
    refused("AP0302", "fn small(a: u8) -> (r: u8) requires a < 9 = a;\nfn f(a: u8) -> (r: u8) = small(a);");
    refused("AP0103", "fn f(a: i32) -> (r: bool) = a;");
    refused("AP0204", "fn f(a: i32) -> (r: i32) = f(a);");
    refused("AP0202", "fn f(a: u32, b: u32) -> (r: u32) requires b > 0 = a / b;");
    refused("AP0205", "fn g(a: i32) -> (r: i32) { return a; }\nfn f(a: i32) -> (r: i32) = g(a);");
}

#[test]
fn contracts_can_call_one_line_functions() {
    let valid = "fn day_after(year: u32, month: u32, day: u32) -> (next: u32)
      requires 1 <= month <= 12 and 1 <= day <= days_in_month(year, month)
      ensures  1 <= next <= days_in_month(year, month)";
    proven(&format!("{DAYS}{valid} {{ if day == days_in_month(year, month) {{ return 1; }} return day + 1; }}"));
    // One too far, found only on the last day of a month.
    refused("AP0303", &format!("{DAYS}{valid} {{ return day + 1; }}"));
    let p = check(&format!("{DAYS}{valid} {{ if day > 28 {{ return 1; }} return day + 1; }}")).unwrap_err();
    let day: u32 = p[0].values.iter().find(|v| v.0 == "day").unwrap().1.parse().unwrap();
    assert!(p[0].code == "AP0303" && day == 28, "{p:?}");
    // At a call, in an invariant and in `decreases`.
    refused("AP0302", &format!("{DAYS}{valid} {{ if day == 1 {{ return 1; }} return day - 1; }}\nfn main() {{ print(day_after(2023, 2, 29)); }}"));
    proven(&format!("{DAYS}{valid} {{ if day == 1 {{ return 1; }} return day - 1; }}\nfn main() {{ print(day_after(2024, 2, 29)); }}"));
    proven("fn left(n: i32, k: i32) -> (r: i32) requires 0 <= n - k <= 100 = n - k;
      fn f(n: i32) -> (r: i32) requires 0 <= n <= 100 ensures r == n { let mut k = 0; while k < n invariant left(n, k) >= 0 decreases left(n, k) { k += 1; } return k; }");
}

/// A call in a contract is only another way to write the value: no limits, and nothing known or asked because of `requires`.
#[test]
fn a_call_in_a_contract_is_only_the_value() {
    let twice = "fn twice(a: u8) -> (r: u8) requires a < 100 = a * 2;\n";
    proven(&format!("{twice}fn f(x: u16) -> (r: u32) ensures r == twice(x) {{ return x as u32 * 2; }}"));
    refused("AP0303", &format!("{twice}fn f(x: u16) -> (r: u32) ensures r == twice(x) {{ return (x % 256) as u32 * 2; }}"));
    // If the `requires` was believed, this would be proven.
    refused("AP0303", &format!("{twice}fn f(x: u8) -> (r: bool) ensures twice(x) == 2 * x and x < 100 {{ return true; }}"));
    refused("AP0303", &format!("{twice}fn f(x: u8) -> (r: bool) requires twice(x) >= 0 ensures x < 100 {{ return true; }}"));
    // If the result was believed to be a u8, too.
    refused("AP0303", &format!("{twice}fn f(x: u8) -> (r: bool) ensures twice(x) <= 255 {{ return true; }}"));
    // In a body the `requires` counts.
    refused("AP0302", &format!("{twice}fn f(x: u8) -> (r: u8) ensures r == twice(x) {{ return twice(x); }}"));
    // Inside `implies` and `if`, with the rest of a division in it, only the inputs decide.
    proven("fn rest(a: i32) -> (r: i32) = a % 7;\nfn f(a: i32, b: i32) -> (r: i32) ensures a > 0 implies r == rest(a) ensures a <= 0 implies r == rest(b) { return if a > 0 { rest(a) } else { rest(b) }; }");
    refused("AP0303", "fn rest(a: i32) -> (r: i32) = a % 7;\nfn f(a: i32, b: i32) -> (r: i32) ensures a > 0 implies r == rest(b) { return rest(a); }");
    // Its own contract can use it as well.
    proven("fn f(a: i32) -> (r: i32) requires f(a) < 5 ensures r == f(a) = a;");
    refused("AP0205", "fn g(a: i32) -> (r: i32) ensures r == a { return a; }\nfn f(a: i32) -> (r: i32) ensures r == g(a) { return a; }");
}

/// Written out, this would be longer than any memory.
#[test]
fn one_line_functions_cannot_grow_without_end() {
    let mut src = String::from("fn f0(a: i64) -> (r: i64) requires 0 <= a <= 1 = a;\n");
    for i in 1..40 {
        src += &format!("fn f{i}(a: i64) -> (r: i64) requires 0 <= a <= 1 = f{0}(a) - f{0}(a);\n", i - 1);
    }
    refused("AP0002", &src);
    // Inside each other as inputs.
    let deep = format!("{}a{}", "same(".repeat(60), ")".repeat(60));
    proven(&format!("fn same(a: bool) -> (r: bool) = a == (a or a);\nfn f(a: bool) -> (r: bool) ensures r == {deep} {{ return {deep}; }}"));
}

#[test]
fn a_name_is_free_after_its_block() {
    prints("names", "fn half(a: i32) -> (r: i32) requires a >= 0 ensures 0 <= r and r <= a { let b = a / 2; return b; }
        fn main() {
          let first = 7;
          if first > 3 { let x = half(first); let y = 1u8; print(x, \" \", y); } else { let x = true; print(x); }
          if first > 5 { let y = half(40); let x = first < 9; let z = half(50); print(x, \" \", y, \" \", z, \" \", first); }
          let mut k = 0;
          while k < 2 invariant 0 <= k decreases 2 - k { let x = k * 10; let y = half(100); print(x, \" \", y, \" \", first); k += 1; }
          let x = 5; let y = half(8); let z = half(6);
          print(x, \" \", y, \" \", z, \" \", first);
        }", "3 1\ntrue 20 25 7\n0 50 7\n10 50 7\n5 4 3 7\n");
    // The old value is forgotten.
    refused("AP0303", "fn f(a: bool, b: i32) -> (r: i32) ensures r == 1 { if a { let x = 1; if x == 2 { return x; } } let x = b; return x; }");
    refused("AP0101", "fn f(a: bool) -> (r: i32) { if a { let x = 1; } return x; }");
    refused("AP0102", "fn f(a: bool) -> (r: i32) { let x = 1; if a { let x = 2; } return x; }");
    refused("AP0102", "fn f(a: bool) -> (r: i32) { if a { let a = 2; } return 1; }");
}

/// The search for invariants keeps two names apart that are written the same.
#[test]
fn offered_invariants_know_which_name_is_meant() {
    let src = "fn f(n: u8, b: bool) -> (r: i32)
  ensures b implies r == 2 * n
  ensures not b implies r == n
{
  if b {
    let mut k: u8 = 0;
    let mut s: i32 = 0;
    while k < n
      decreases n - k
    { s += 2; k += 1; }
    return s;
  }
  let mut s: u8 = n;
  let mut k: i32 = 0;
  while s > 0
    decreases s
  { s -= 1; k += 1; }
  return k;
}";
    let p = check(src).unwrap_err();
    let better = paste::paste(src, &p).unwrap_or_else(|| panic!("{p:?}"));
    proven(&better);
}
