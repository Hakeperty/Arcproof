//! What people write who know another language, and what they are told: which place, what is wrong and what to write instead.
//! tests/hints.rs puts what a hint says into the program.

use arcproof::ast::{Pos, Problem};
use arcproof::check;

const FEE: &str = "fn fee(cents: u32, member: bool) -> (r: u32)
  requires cents <= 4999
  ensures  r <= cents
{
  if member { return 0; }
  return cents / 50;
}
fn main() {
  let c = fee(4999, false);
  print(c);
}
";

/// The place of the first of these words in a text.
fn place(src: &str, part: &str) -> Pos {
    let at = src.find(part).unwrap_or_else(|| panic!("{part} is not in\n{src}"));
    let before = &src[..at];
    Pos(before.matches('\n').count() as u32 + 1, before.rsplit('\n').next().unwrap().chars().count() as u32 + 1)
}

fn one(src: &str) -> Problem {
    let mut p = check(src).expect_err(src);
    assert_eq!(p.len(), 1, "{p:?}\n{src}");
    p.remove(0)
}

#[test]
fn slips_are_named_at_their_place_with_what_to_write() {
    check(FEE).unwrap();
    // The right line, what somebody wrote, where the mark goes in it, the code, and parts of the text and the hint.
    for (right, wrong, at, code, text, hint) in [
        ("if member {", "if cents = 0 {", "= 0", "AP0001", "expected `==`, found `=`", "`==` compares"),
        ("if member {", "if member && cents > 1 {", "&&", "AP0001", "found `&&`", "`and`"),
        ("if member {", "if !member {", "!", "AP0001", "found `!`", "`not`"),
        ("if member { return 0; }", "if member { return 0; } elif cents > 9 { return 1; }", "elif", "AP0001", "no `elif`", "`else if`"),
        ("if member { return 0; }", "if member return 0;", " return 0", "AP0001", "a `{` is missing", "`{` and `}`"),
        ("if member {", "If member {", "If", "AP0001", "`If`", "`if`"),
        ("return cents / 50;", "cents / 50;", "cents / 50;", "AP0001", "nothing is done with this value", "`return cents / 50;`"),
        ("return cents / 50;", "cents / 50", "cents / 50", "AP0001", "nothing is done with this value", "`return cents / 50;`"),
        ("return cents / 50;", "return cents / 50", "\n}\nfn main", "AP0001", "a `;` is missing here", "end of this line"),
        ("return cents / 50;", "return cent / 50;", "cent / 50", "AP0101", "`cent`", "`cents`"),
        ("return cents / 50;", "return cents / 50.5;", "50.5", "AP0001", "decimal point", "cents instead of euros"),
        ("return cents / 50;\n", "", "}\nfn main", "AP0106", "without a `return`", "`return` in front of this `}`"),
        ("return cents / 50;", "for i in 3 { }", "for", "AP0001", "found `for`", "`while`"),
        ("return cents / 50;", "return if member { 1; } else { 2 };", "; } else", "AP0001", "no `;` behind a value", "leave it out"),
        ("let c = fee(4999, false);", "var c = fee(4999, false);", "var", "AP0001", "`var` does not make a name", "`let`"),
        ("let c = fee(4999, false);", "int c = fee(4999, false);", "int", "AP0001", "`int` does not make a name", "`let`"),
        ("let c = fee(4999, false);", "let c = 1; c = 2;", "c = 2", "AP0104", "`c` cannot be changed", "`let mut c`"),
        ("let c = fee(4999, false);", "let c = 1; let c = 2;", "let c = 2", "AP0102", "`c` already exists", "write `let mut c` the first time and `c = 2;` here"),
        ("let c = fee(4999, false);", "let mut c = 1; c++;", "++", "AP0001", "found `++`", "`c += 1;`"),
        ("let c = fee(4999, false);", "let c = 1; fee(5, true);", "fee(5", "AP0001", "the result of `fee(5, true)` is not used", "`let result = fee(5, true);`"),
        ("let c = fee(4999, false);", "let c = fe(4999, false);", "fe(", "AP0101", "no function called `fe`", ""),
        ("let c = fee(4999, false);", "let c = feee(4999, false);", "feee(", "AP0101", "no function called `feee`", "`fee`"),
        ("let c = fee(4999, false);", "let c = fee(4999, False);", "False", "AP0101", "`False`", "`false`"),
        ("let c = fee(4999, false);", "let c = fee(4999, 1);", "1)", "AP0103", "expected bool", "`true`"),
        ("let c = fee(4999, false);", "let c = fee(4999);", "fee(4999", "AP0108", "`fee` takes 2 inputs, not 1", "`fee(cents: u32, member: bool)`"),
        ("let c = fee(4999, false);", "let c = fee(4999 false);", " false", "AP0001", "a `,` is missing", "`,`"),
        ("let c = fee(4999, false);", "let c = fee(-5000, false);", "-5000", "AP0105", "-5000 does not fit u32", "no negative numbers"),
        ("let c = fee(4999, false);", "let c = fee(5000, false);", "fee(5000", "AP0302", "requires cents <= 4999", "`cents` is 5000 here, and that is above 4999"),
        ("print(c);", "print('c');", "'c'", "AP0001", "between two \"", "\""),
        ("print(c);", "# c", "#", "AP0001", "a comment starts with `//`", "`//`"),
        ("requires cents <= 4999", "requires cents <= 4999;", ";", "AP0001", "no `;` after `requires`", "leave it out"),
        ("requires cents <= 4999", "requires cents <= 4999, cents > 0", ",", "AP0001", "found `,`", "`and`"),
        ("ensures  r <= cents", "ensures  member => r == 0", "=>", "AP0001", "found `=>`", "`implies`"),
        ("ensures  r <= cents", "ensures  result <= cents", "result", "AP0101", "`result`", "the result is called `r` here"),
        ("cents: u32", "cents: int", "int", "AP0001", "no type `int`", "`i32`"),
        ("cents: u32", "cents: uint", "uint", "AP0001", "no type `uint`", "`u32`"),
    ] {
        let line = |s: &str| s.replacen(right, wrong, 1);
        let src = line(FEE);
        assert_ne!(src, FEE, "{right}");
        let p = check(&src).expect_err(&src);
        let p = &p[0];
        // Look for the mark only from where the line was changed.
        let from = FEE.find(right).unwrap();
        let mark = src[from..].find(at).map(|n| from + n).unwrap_or_else(|| panic!("{at}\n{src}"));
        let before = &src[..mark];
        let want = Pos(before.matches('\n').count() as u32 + 1, before.rsplit('\n').next().unwrap().chars().count() as u32 + 1);
        assert_eq!((p.code, p.pos), (code, want), "{p:?}\n{src}");
        assert!(p.text.contains(text) && p.hint.contains(hint), "{p:?}\n{src}");
    }
}

/// Everywhere the message of one `1` is not "1 inputs".
#[test]
fn small_things_are_said_right() {
    let p = one("fn f(a: i32) -> (r: i32) { return a; }\nfn main() { print(f(1, 2)); }");
    assert_eq!(p.text, "`f` takes 1 input, not 2");
    let p = one("fn f(a: i32) -> (r: i32) requires a > 0; { return a; }");
    assert!(p.pos == Pos(1, 40) && p.hint == "leave it out", "{p:?}");
    let p = one("fn f(a: i32) -> (r: i32) { let mut x = a; x /= 2; return x; }");
    assert!(p.hint.contains("`x = x / ...;`"), "{p:?}");
    let p = one("fn f(a: i32, b: i32) -> (r: bool) { return a == b == true; }");
    assert!(p.text.contains("cannot follow each other") && p.hint.contains("a == b and b == c"), "{p:?}");
}

/// The input that is shown really comes to the end, and none is shown that cannot.
#[test]
fn a_missing_return_shows_who_gets_there() {
    let p = one("fn f(a: i32) -> (r: i32)\n  requires a > 3\n{\n  if a > 4 { return 1; }\n}");
    assert_eq!((p.code, p.pos), ("AP0106", Pos(5, 1)));
    assert_eq!(p.values, [("a".to_string(), "4".to_string())]);
    // Everything returns, but only the proof knows that.
    let p = one("fn f(a: u8) -> (r: i32) { if a >= 0 { return 1; } }");
    assert!(p.code == "AP0106" && p.values.is_empty(), "{p:?}");
}

#[test]
fn several_errors_come_in_one_run() {
    let src = "fn f(a: i32) -> (r: i32) {
  if a = 1 { return 1; }
  return a + b;
}
fn g(a: i32) -> (r: int) {
  let x = a
  return x;
}
fn h(a: i32) -> (r: i32) { return a +; }
fn main() {
  print(f(true));
  print(h(1), k(2));
  let z = wrong; print(z, z + 1);
}
";
    let p = check(src).unwrap_err();
    let all: Vec<_> = p.iter().map(|p| (p.code, p.pos.0)).collect();
    // `h` could not be read, so a call of it is not wrong, and neither is a name whose value is.
    assert_eq!(all, [("AP0001", 2), ("AP0101", 3), ("AP0001", 5), ("AP0001", 6), ("AP0001", 9), ("AP0103", 11), ("AP0101", 12), ("AP0101", 13)], "{p:?}");
    // The mistakes of one line are said one by one.
    assert_eq!(place(src, "k(2)"), p[6].pos);
    // Never more than anybody reads.
    let many: String = (0..500).map(|i| format!("fn f{i}() -> (r: i32) {{ return x; }}\n")).collect();
    assert_eq!(check(&many).unwrap_err().len(), 20);
}

/// To find who comes to the end, the program is looked at like a right one. So nothing may call itself, also not in what a contract
/// calls, and errors that are not shown count too.
#[test]
fn a_missing_return_does_not_hide_what_else_is_wrong() {
    let codes = |src: &str| check(src).expect_err(src).iter().map(|p| p.code).collect::<Vec<_>>();
    assert_eq!(codes("fn a(x: i32) -> (r: i32) = b(x);\nfn b(x: i32) -> (r: i32) = a(x);\nfn f(x: i32) -> (r: i32) ensures r == a(x) { }"), ["AP0204", "AP0106"]);
    let many: String = (0..20).map(|i| format!("fn f{i}(x: i32) -> (r: i32) {{ if x > 0 {{ return g(x); }} }}\n")).collect();
    assert_eq!(codes(&(many + "fn g(x: i32) -> (r: i32) requires nothing > 0 { return 1; }")), ["AP0106"; 20]);
}

/// Whatever is noted on the way, a file that is not right is refused.
#[test]
fn a_slip_is_never_accepted() {
    for src in [
        "fn main() { print(1) }", "fn main() { let x: int = 1; }", "fn main() { 1; }", "fn main() { # x\n }", "fn main() { if true && true { } }",
        "fn main() { print(1 2); }", "fn main() { print('a'); }", "fn main() { let x = 1.5; }", "fn main() { let x = 5kg; }", "def main() { }", "fn main() = 1;",
        "fn main() { while true { } }", "fn main() { return; }", "fn main() { print(\"\\q\"); }", "fn main() {", "fn main() { } }", "fn main() { ~; }", "fn main() { @ }",
        "fn main() { let x = 1u_8; }",
        // A one-line function is read once as a trial, and that must not lose what was wrong.
        "fn f(a: i32, b: i32) -> (r: bool) requires a > 0 = a = b; fn main() { if f(1, 1) { print(1); } }",
        "fn f(a: i32) -> (r: i32) ensures r <= 3 = if a == 1 { 1 } elif a == 2 { 2 } else { 3 }; fn main() { print(f(1)); }",
    ] {
        let p = check(src).expect_err(src);
        assert!(!p[0].code.is_empty() && p[0].code < "AP0300", "{p:?}\n{src}");
    }
}
