//! Programs of more than one file, and the library.

#[path = "support/interp.rs"]
#[allow(dead_code)]
mod interp;

use arcproof::ast::{Problem, Ty};
use arcproof::{check, check_file, files, promises, Promise};
use std::fs;
use std::path::{Path, PathBuf};

fn folder(name: &str, all: &[(&str, &str)]) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("files").join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    for (file, text) in all {
        let file = dir.join(file);
        fs::create_dir_all(file.parent().unwrap()).unwrap();
        fs::write(file, text).unwrap();
    }
    dir
}

/// Code, file and line of the first problem. The file is seen from `dir`.
fn wrong(dir: &Path, main: &str) -> (&'static str, String, u32) {
    let p = first(dir, main);
    (p.code, p.file.strip_prefix(&format!("{}/", dir.display())).unwrap_or(&p.file).to_string(), p.pos.0)
}

fn first(dir: &Path, main: &str) -> Problem {
    check_file(&dir.join(main)).expect_err("this has to be refused").remove(0)
}

const ONE: &str = "fn one() -> (r: i64) ensures r == 1 { return 1; }\n";

#[test]
fn files_go_together() {
    let dir = folder("right", &[
        ("main.arcp", "use \"a/x.arcp\";\nuse \"b/y.arcp\";\nuse \"a/x.arcp\";\nfn main() { print(two() + one()); }"),
        // Up and down again, and a circle back to the main file.
        ("a/x.arcp", "use \"../b/y.arcp\"; use \"../main.arcp\"; use \"x.arcp\"; fn two() -> (r: i64) ensures r == 2 { return one() + 1; }\nfn main() { print(two()); }"),
        ("b/y.arcp", &format!("{ONE}fn main() {{ print(0); }}")),
    ]);
    let program = check_file(&dir.join("main.arcp")).unwrap();
    let names: Vec<&str> = program.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(names, ["main", "two", "one"]);
    // Every file is a program too. In a used one the folder is its own, so what is above it is out of reach.
    assert!(check_file(&dir.join("b/y.arcp")).is_ok());
    assert_eq!(first(&dir, "a/x.arcp").code, "AP0131");
}

#[test]
fn an_error_says_its_file_and_line() {
    let bad = "\n\nfn f(a: i32) -> (r: i32) {\n  return a + 1;\n}\n";
    let dir = folder("places", &[
        ("proof.arcp", "use \"ok.arcp\"; use \"lib/bad.arcp\"; use \"ok.arcp\";\nfn main() { print(f(1)); }"),
        ("ok.arcp", ONE),
        ("lib/bad.arcp", bad),
        ("both.arcp", "use \"lib/bad.arcp\";\nfn g(a: u8) -> (r: u8) {\n return a - 1; }"),
        ("form.arcp", "use \"ok.arcp\";\nuse \"form2.arcp\";"),
        ("form2.arcp", "\n\n// text\nfn f( {"),
        ("sign.arcp", "use \"sign2.arcp\";"),
        ("sign2.arcp", "\n $"),
        ("type.arcp", "use \"type2.arcp\";"),
        ("type2.arcp", "\nfn f(a: u8) -> (r: i32) {\n\n\n return a; }"),
        ("loop.arcp", "use \"loop2.arcp\";\n\n"),
        ("loop2.arcp", "\nfn f(n: u8) -> (r: u8) ensures r == n {\n let mut k: u8 = 0;\n while k < n\n  decreases n - k { k = k + 1; } return k; }"),
        ("last.arcp", "use \"last2.arcp\";"),
        ("last2.arcp", "\n\nfn f() -> (r: i32) {\n"),
        ("deep.arcp", "use \"deep2.arcp\";"),
        ("deep2.arcp", "// one\nuse \"none.arcp\";"),
    ]);
    assert_eq!(wrong(&dir, "proof.arcp"), ("AP0301", "lib/bad.arcp".into(), 4));
    let both = check_file(&dir.join("both.arcp")).unwrap_err();
    assert_eq!(both.iter().map(|p| p.pos.0).collect::<Vec<_>>(), [3, 4]);
    assert!(both[0].file.ends_with("both.arcp") && both[1].file.ends_with("bad.arcp"));
    assert_eq!(wrong(&dir, "form.arcp"), ("AP0001", "form2.arcp".into(), 4));
    assert_eq!(wrong(&dir, "sign.arcp"), ("AP0001", "sign2.arcp".into(), 2));
    assert_eq!(wrong(&dir, "type.arcp"), ("AP0103", "type2.arcp".into(), 5));
    assert_eq!(wrong(&dir, "last.arcp"), ("AP0001", "last2.arcp".into(), 3));
    assert_eq!(wrong(&dir, "deep.arcp"), ("AP0130", "deep2.arcp".into(), 2));
    // The lines that an error offers have the place in their own file too.
    let p = first(&dir, "loop.arcp");
    assert!(p.file.ends_with("loop2.arcp"), "{p:?}");
    assert!(!p.add.is_empty() && p.add.iter().all(|a| a.0.0 == 5), "{p:?}");
}

/// Code, file, line and shown line of all problems.
fn every(dir: &Path, main: &str) -> Vec<(&'static str, String, u32, String)> {
    check_file(&dir.join(main)).expect_err("this has to be refused").into_iter()
        .map(|p| (p.code, p.file.strip_prefix(&format!("{}/", dir.display())).unwrap_or(&p.file).to_string(), p.pos.0, p.source.0)).collect()
}

fn list(all: &[(&'static str, &str, u32, &str)]) -> Vec<(&'static str, String, u32, String)> {
    all.iter().map(|p| (p.0, p.1.to_string(), p.2, p.3.to_string())).collect()
}

#[test]
fn errors_in_several_files_come_in_one_run() {
    let dir = folder("several", &[
        // A slip, a name and a type in three files, and a call of what could not be read, which is no error of its own.
        ("a.arcp", "use \"b.arcp\";\nuse \"c.arcp\";\nfn main() {\n  if true && true { print(lost(1)); }\n  print(nothing);\n}"),
        ("b.arcp", "\nfn lost(a: i64) -> (r: i64) {\n  return a +;\n}\nfn b() -> (r: i64) {\n  return 1\n}"),
        ("c.arcp", "fn c(a: u8) -> (r: bool) {\n\n  return a; }"),
        // One wrong `use` does not hide the next, and what is missing because of it is not reported.
        ("uses.arcp", "use \"none.arcp\";\nuse maths;\nuse \"c.arcp\" as c;\nuse \"b2.arcp\"\nuse \"d.arcp\";\nfn main() { print(gone(1), d());\n print(x); }"),
        ("b2.arcp", "fn b2() -> (r: i64) { return hidden(); }"),
        ("d.arcp", "fn d() -> (r: i64) { return 1; }"),
        ("both.arcp", "use \"d.arcp\"; use \"d2.arcp\";\nfn main() { print(d());\n print(y); }"),
        ("d2.arcp", "\nfn d() -> (r: bool) { return true; }"),
        ("brace.arcp", "use \"d.arcp\"; use \"brace2.arcp\";"),
        ("brace2.arcp", "\nfn f(a: i64) -> (r: i64) {\n  if a > 0 {\n  return 1;\n"),
        ("far.arcp", "use \"none.arcp\"; use \"far2.arcp\";\nfn main() { print(d()); }"),
        ("far2.arcp", "use \"d.arcp\";"),
    ]);
    assert_eq!(every(&dir, "a.arcp"), list(&[
        ("AP0001", "a.arcp", 4, "  if true && true { print(lost(1)); }"), ("AP0101", "a.arcp", 5, "  print(nothing);"),
        ("AP0001", "b.arcp", 3, "  return a +;"), ("AP0001", "b.arcp", 6, "  return 1"), ("AP0103", "c.arcp", 3, "  return a; }"),
    ]));
    assert_eq!(every(&dir, "uses.arcp"), list(&[
        ("AP0130", "uses.arcp", 1, "use \"none.arcp\";"), ("AP0132", "uses.arcp", 2, "use maths;"), ("AP0001", "uses.arcp", 3, "use \"c.arcp\" as c;"),
        ("AP0001", "uses.arcp", 4, "use \"b2.arcp\""), ("AP0101", "uses.arcp", 7, " print(x); }"), ("AP0101", "b2.arcp", 1, "fn b2() -> (r: i64) { return hidden(); }"),
    ]));
    assert_eq!(every(&dir, "both.arcp"), list(&[("AP0101", "both.arcp", 3, " print(y); }"), ("AP0102", "d2.arcp", 2, "fn d() -> (r: bool) { return true; }")]));
    // A line that is named in a text is one of that file.
    let p = first(&dir, "brace.arcp");
    assert!(p.pos.0 == 4 && p.hint.contains("line 3"), "{p:?}");
    // `d` may be meant to come from the file that is missing.
    assert_eq!(every(&dir, "far.arcp").iter().map(|p| p.0).collect::<Vec<_>>(), ["AP0130"]);
    // At most 20, also when they are in many files, and those of the first file first.
    let many: String = (0..15).map(|i| format!("fn f{i}() -> (r: i64) {{ return x; }}\n")).collect();
    fs::write(dir.join("m1.arcp"), format!("use \"m2.arcp\";\n{many}")).unwrap();
    fs::write(dir.join("m2.arcp"), many.replace("fn f", "fn g")).unwrap();
    let all = every(&dir, "m1.arcp");
    assert!(all.len() == 20 && all[14].1 == "m1.arcp" && all[15].1 == "m2.arcp" && all[19].2 == 5, "{all:?}");
}

/// A contract can call a one-line function of a file that is used, and of no other.
#[test]
fn contracts_call_functions_of_other_files() {
    let twice = "fn twice(a: i64) -> (r: i64) requires -100 <= a <= 100 = a * 2;";
    let dir = folder("contracts", &[
        ("twice.arcp", twice),
        ("right.arcp", "use \"twice.arcp\";\nfn f(a: i64) -> (r: i64)\n  requires 0 <= twice(a) <= 10\n  ensures r == twice(a)\n{ return a + a; }"),
        ("loop.arcp", "use \"twice.arcp\"; fn f() -> (r: i64) ensures r == twice(5) { let mut k = 0; let mut s = 0;\n while k < 5 invariant s == twice(k) and k <= 5 decreases twice(5) - k { k += 1; s += 2; } return s; }"),
        ("false.arcp", "use \"twice.arcp\";\nfn f(a: i64) -> (r: i64)\n  requires 0 <= a <= 10\n  ensures r == twice(a)\n{\n  return a * 3; }"),
        ("through.arcp", "use \"right.arcp\";\nfn g(a: i64) -> (r: bool)\n  ensures r implies twice(a) == 4\n{ return false; }"),
        ("loop2.arcp", "use \"right.arcp\"; fn g() -> (r: i64) { let mut k = 3; while k > 0\n decreases twice(k) { k -= 1; } return k; }"),
        ("body.arcp", "use \"body2.arcp\";\nfn g(a: i64) -> (r: bool)\n  ensures r implies more(a) == 4\n{ return false; }"),
        ("body2.arcp", "fn more(a: i64) -> (r: i64) requires a < 9 { return a + 1; }"),
        ("near.arcp", "use \"twice.arcp\"; fn g(a: i64) -> (r: bool) ensures r implies twise(a) == 4 { return false; }"),
        ("value.arcp", "use \"twice.arcp\"; fn four(a: i64) -> (r: i64) requires a == 1 = twice(twice(a)); fn g() -> (r: i64) ensures r == four(1) { return 4; }"),
    ]);
    for main in ["right.arcp", "loop.arcp", "value.arcp"] {
        check_file(&dir.join(main)).unwrap_or_else(|p| panic!("{main}: {p:?}"));
    }
    assert_eq!(wrong(&dir, "false.arcp"), ("AP0303", "false.arcp".into(), 6));
    assert_eq!(wrong(&dir, "through.arcp"), ("AP0101", "through.arcp".into(), 3));
    assert_eq!(wrong(&dir, "loop2.arcp"), ("AP0101", "loop2.arcp".into(), 2));
    assert_eq!(wrong(&dir, "body.arcp"), ("AP0205", "body.arcp".into(), 3));
    assert_eq!(first(&dir, "near.arcp").hint, "did you mean `twice`?");
    // Said once, also where the call is in the tree twice.
    for text in ["fn g(a: i64) -> (r: i64) = twice(a);", "fn g(a: i64) -> (r: bool) requires 0 <= twice(a) <= 4 { return true; }"] {
        fs::write(dir.join("once.arcp"), format!("use \"right.arcp\"; {text}")).unwrap();
        assert_eq!(every(&dir, "once.arcp").len(), 1, "{text}");
    }
    // A name of the library that only a contract calls is there: it has the wrong form, and is not unknown.
    let p = check("use math;\nfn f(a: i64) -> (r: i64)\n  requires max_i64(a, 1) == a\n{ return a; }").unwrap_err().remove(0);
    assert!(p.code == "AP0205" && p.pos.0 == 3, "{p:?}");
}

/// Everything here would be accepted if two files, a contract and the proof of what it calls were mixed up.
#[test]
fn nothing_false_is_proven_across_files() {
    let bad = "use \"value.arcp\"; fn f(a: i64) -> (r: i64) requires 0 <= a <= 9 ensures r == value(a) { return a + 2; }";
    let dir = folder("attacks", &[
        // The same name with another value, in every order.
        ("value.arcp", "fn value(a: i64) -> (r: i64) requires 0 <= a <= 9 = a + 1;"),
        ("other.arcp", "fn value(a: i64) -> (r: i64) requires 0 <= a <= 9 = a + 2;"),
        ("bad.arcp", bad),
        ("same1.arcp", "use \"value.arcp\"; use \"other.arcp\"; use \"bad.arcp\"; fn main() { }"),
        ("same2.arcp", "use \"other.arcp\"; use \"bad.arcp\"; fn main() { }"),
        ("same3.arcp", "use \"bad.arcp\"; fn value(a: i64) -> (r: i64) requires 0 <= a <= 9 = a + 2;"),
        ("unused.arcp", "use \"bad.arcp\"; fn main() { }"),
        // A value that needs itself.
        ("c1.arcp", "use \"c2.arcp\"; fn one(a: i64) -> (r: i64) = two(a);"),
        ("c2.arcp", "use \"c1.arcp\"; fn two(a: i64) -> (r: i64) = one(a);"),
        ("c3.arcp", "use \"c1.arcp\"; fn f(a: i64) -> (r: i64) ensures r == one(a) and r != one(a) { }"),
        // The contract of f calls g, and the value of g calls f.
        ("d1.arcp", "use \"d2.arcp\"; fn f(a: i64) -> (r: i64) ensures r == g(a) { return g(a); }"),
        ("d2.arcp", "use \"d1.arcp\"; fn g(a: i64) -> (r: i64) = f(a);"),
        ("d3.arcp", "use \"d4.arcp\"; fn f(a: i64) -> (r: i64) ensures r == g(a) = 1;"),
        ("d4.arcp", "use \"d3.arcp\"; fn g(a: i64) -> (r: i64) = f(a);"),
        ("d5.arcp", "use \"d6.arcp\"; fn f(a: i64) -> (r: i64) ensures r == g(a) + 1 = 1;"),
        ("d6.arcp", "use \"d5.arcp\"; fn g(a: i64) -> (r: i64) = f(a);"),
        // Only contracts call each other. That is no circle, because a value never needs a contract; but what is false stays false.
        ("e1.arcp", "use \"e2.arcp\"; fn f(a: i64) -> (r: i64) ensures r == g(a) = 1;"),
        ("e2.arcp", "use \"e1.arcp\"; fn g(a: i64) -> (r: i64) ensures r == f(a) = 2;"),
        ("e3.arcp", "use \"e4.arcp\"; fn f(a: i64) -> (r: i64) ensures r == g(a) = 1;"),
        ("e4.arcp", "use \"e3.arcp\"; fn g(a: i64) -> (r: i64) ensures r == f(a) = 1;"),
        ("e5.arcp", "use \"e6.arcp\"; fn f(a: i64) -> (r: i64) requires g(a) == 1 = 1;"),
        ("e6.arcp", "use \"e5.arcp\"; fn g(a: i64) -> (r: i64) requires f(a) == 2 = 2;"),
        // The value is what is false about the inputs that are not allowed: nothing follows from the `requires`.
        ("h1.arcp", "use \"value.arcp\"; fn f(a: i64) -> (r: bool) requires value(a) < 100 ensures a >= 0 { return true; }"),
        // Slips that are put right, and then the rest is right.
        ("s1.arcp", "use \"s2.arcp\"; fn main() { print(s()); }"),
        ("s2.arcp", "fn s() -> (r: i64) ensures r == 1 { return 1 }"),
        ("s3.arcp", "use \"value.arcp\"; use \"s4.arcp\"; fn main() { }"),
        ("s4.arcp", "fn t(a: bool) -> (r: bool) = a && a;"),
        ("s5.arcp", "import \"value.arcp\"; fn main() { print(value(1)); }"),
        ("s6.arcp", "use \"value.arcp\" fn main() { print(value(1)); }"),
        ("s7.arcp", "use \"s8.arcp\"; fn main() { }"),
        ("s8.arcp", "fn main() { print(1) }"),
        ("s9.arcp", "fn main() { } use \"value.arcp\";"),
    ]);
    for (main, codes) in [
        ("same1.arcp", vec!["AP0102"]), ("same2.arcp", vec!["AP0102"]), ("same3.arcp", vec!["AP0102"]), ("unused.arcp", vec!["AP0303"]),
        ("c1.arcp", vec!["AP0204"]), ("c2.arcp", vec!["AP0204"]), ("c3.arcp", vec!["AP0106", "AP0204"]), ("d1.arcp", vec!["AP0205"]), ("d3.arcp", vec![]), ("d5.arcp", vec!["AP0303"]),
        ("e1.arcp", vec!["AP0303", "AP0303"]), ("e3.arcp", vec![]), ("e5.arcp", vec!["AP0304", "AP0304"]), ("h1.arcp", vec!["AP0303"]),
        ("s1.arcp", vec!["AP0001"]), ("s3.arcp", vec!["AP0001"]), ("s5.arcp", vec!["AP0001"]), ("s6.arcp", vec!["AP0001"]), ("s7.arcp", vec!["AP0001"]), ("s9.arcp", vec!["AP0001"]),
    ] {
        let found: Vec<_> = check_file(&dir.join(main)).map_or_else(|p| p.iter().map(|p| p.code).collect(), |_| Vec::new());
        assert_eq!(found, codes, "{main}");
    }
}

#[test]
fn a_name_is_free_again_in_a_used_file_too() {
    let dir = folder("again", &[
        ("main.arcp", "use \"used.arcp\"; fn main() { let k = 1; print(sum(3), k); }"),
        ("used.arcp", "fn sum(n: u8) -> (r: i64) ensures r == n + 3 {\n  if n > 1 { let k: i64 = n as i64 + 3; return k; }\n  let k = n as i64 + 1;\n  return k + 2;\n}"),
        ("wrong.arcp", "use \"wrong2.arcp\"; fn main() { }"),
        ("wrong2.arcp", "fn f(n: u8) -> (r: u8) {\n  if n > 1 { let k = 1; }\n  return k;\n}"),
    ]);
    let program = check_file(&dir.join("main.arcp")).unwrap();
    let mut machine = interp::Machine::new(&program);
    let f = program.iter().find(|f| f.name == "sum").unwrap();
    machine.passes = 100;
    assert_eq!((machine.call(f, &[0]), machine.call(f, &[7])), (Ok(3), Ok(10)));
    assert_eq!(wrong(&dir, "wrong.arcp"), ("AP0101", "wrong2.arcp".into(), 3));
}

#[test]
fn names_mean_one_thing() {
    let dir = folder("names", &[
        ("one.arcp", ONE),
        ("two.arcp", &format!("// another\n{ONE}")),
        ("same.arcp", &format!("use \"one.arcp\";\n\n{ONE}")),
        ("cousins.arcp", "use \"one.arcp\"; use \"two.arcp\"; fn main() { }"),
        ("far.arcp", "use \"near.arcp\";\nfn main() { print(near());\n print(one()); }"),
        ("near.arcp", "use \"one.arcp\"; fn near() -> (r: i64) { return one(); }"),
        ("up.arcp", "use \"up2.arcp\"; fn mine() -> (r: i64) { return 1; }"),
        ("up2.arcp", "\nfn f() -> (r: i64) { return mine(); }"),
        // Also when the library function is not used, or used by another file only.
        ("lib.arcp", "use math;\nfn max_i64(a: i64, b: i64) -> (r: i64) { return a; }"),
        ("lib2.arcp", "use \"lib3.arcp\";\nfn main() { print(max_i64(1, 2)); }\nfn max_i64(a: i64, b: i64) -> (r: i64) { return a; }"),
        ("lib3.arcp", "use math; fn f() -> (r: i64) { return max_i64(1, 2); }"),
        ("lib4.arcp", "use \"lib.arcp\"; fn main() { }"),
        ("lib5.arcp", "use \"lib3.arcp\"; fn main() { print(max_i64(1, 2)); }"),
        ("needs.arcp", "fn small(a: i64) -> (r: bool) { return a < 5; }"),
        ("needs2.arcp", "use \"needs3.arcp\"; fn main(a: i64) requires small(a) { print(g()); }"),
        ("needs3.arcp", "use \"needs.arcp\"; fn g() -> (r: bool) { return small(1); }"),
        ("recursion.arcp", "use \"recursion2.arcp\"; fn f() -> (r: i64) { return g(); }"),
        ("recursion2.arcp", "use \"recursion.arcp\"; fn g() -> (r: i64) { return f(); }"),
    ]);
    assert_eq!(wrong(&dir, "same.arcp"), ("AP0102", "one.arcp".into(), 1));
    assert!(first(&dir, "same.arcp").text.contains("same.arcp on line 3"));
    assert_eq!(wrong(&dir, "cousins.arcp"), ("AP0102", "two.arcp".into(), 2));
    assert_eq!(wrong(&dir, "far.arcp"), ("AP0101", "far.arcp".into(), 3));
    assert_eq!(wrong(&dir, "up.arcp"), ("AP0101", "up2.arcp".into(), 2));
    assert_eq!(wrong(&dir, "lib.arcp"), ("AP0102", "lib.arcp".into(), 2));
    assert!(first(&dir, "lib.arcp").text.contains("in <math> on line"));
    assert_eq!(wrong(&dir, "lib2.arcp"), ("AP0102", "lib2.arcp".into(), 3));
    assert_eq!(wrong(&dir, "lib4.arcp"), ("AP0102", "lib.arcp".into(), 2));
    assert!(first(&dir, "lib5.arcp").hint.contains("`use math;`"));
    assert_eq!(wrong(&dir, "needs2.arcp"), ("AP0101", "needs2.arcp".into(), 1));
    assert_eq!(first(&dir, "recursion.arcp").code, "AP0204");
}

#[test]
fn paths_stay_in_the_folder() {
    let dir = folder("paths", &[
        ("secret.arcp", ONE), ("in/ok.arcp", ONE), ("in/sub/x.arcp", "use \"../../secret.arcp\";"), ("in/sub/y.arcp", "use \"../ok.arcp\";"),
        ("in/notes.txt", ONE), ("in/folder.arcp/x", ""), ("in/deep.arcp", "use \"sub/x.arcp\";"),
    ]);
    fs::write(dir.join("in/bytes.arcp"), [0xff, 0xfe]).unwrap();
    fs::write(dir.join("in/large.arcp"), " ".repeat((1 << 20) + 1)).unwrap();
    let main = dir.join("in/main.arcp");
    let secret = dir.join("secret.arcp").display().to_string();
    for (path, code) in [
        ("ok.arcp", ""), ("sub/y.arcp", ""), ("sub/../ok.arcp", ""), ("nowhere/../ok.arcp", ""),
        ("../secret.arcp", "AP0131"), ("sub/../../secret.arcp", "AP0131"), ("../in/ok.arcp", "AP0131"), ("deep.arcp", "AP0131"), (secret.as_str(), "AP0131"),
        ("/ok.arcp", "AP0131"), ("//ok.arcp", "AP0131"), ("./ok.arcp", "AP0131"), ("sub//y.arcp", "AP0131"), ("sub/./y.arcp", "AP0131"),
        ("sub\\\\y.arcp", "AP0131"), ("C:ok.arcp", "AP0131"), ("file:ok.arcp", "AP0131"), ("~/ok.arcp", "AP0131"), ("$HOME/ok.arcp", "AP0131"),
        ("ok\0.arcp", "AP0131"), ("ok\\n.arcp", "AP0131"), ("ok\u{202e}.arcp", "AP0131"), ("*.arcp", "AP0131"), ("..", "AP0131"),
        ("", "AP0131"), ("ok", "AP0131"), ("notes.txt", "AP0131"), ("ok.arcp/", "AP0131"), ("ok.arcp ", "AP0131"), ("math", "AP0131"),
        ("none.arcp", "AP0130"), ("folder.arcp", "AP0130"), ("bytes.arcp", "AP0130"), ("ok.arcp/x.arcp", "AP0130"), (&format!("{}.arcp", "a".repeat(5000)), "AP0130"),
        ("large.arcp", "AP0002"),
    ] {
        fs::write(&main, format!("use \"{path}\";\nfn main() {{ }}")).unwrap();
        let found = check_file(&main).map_or_else(|p| { assert!(!p[0].text.contains('\u{202e}')); p[0].code }, |_| "");
        assert_eq!(found, code, "{path:?}");
    }
    assert_eq!(first(&dir, "missing.arcp").code, "AP0130");
}

#[cfg(unix)]
#[test]
fn links_stay_in_the_folder() {
    use std::os::unix::fs::symlink;
    let dir = folder("links", &[("out/secret.arcp", ONE), ("in/real/one.arcp", ONE), ("in/notes.txt", ONE)]);
    let go = dir.join("in");
    symlink("../out/secret.arcp", go.join("file.arcp")).unwrap();
    symlink("../out", go.join("folder")).unwrap();
    symlink("notes.txt", go.join("notes.arcp")).unwrap();
    symlink("/dev/zero", go.join("zero.arcp")).unwrap();
    symlink("round.arcp", go.join("round.arcp")).unwrap();
    symlink("real", go.join("again")).unwrap();
    symlink("real/one.arcp", go.join("first.arcp")).unwrap();
    assert!(std::process::Command::new("mkfifo").arg(go.join("pipe.arcp")).status().unwrap().success());
    for (path, code) in [
        ("file.arcp", "AP0131"), ("folder/secret.arcp", "AP0131"), ("notes.arcp", "AP0131"), ("zero.arcp", "AP0131"), ("round.arcp", "AP0130"), ("pipe.arcp", "AP0130"),
    ] {
        fs::write(go.join("main.arcp"), format!("use \"{path}\"; fn main() {{ }}")).unwrap();
        assert_eq!(first(&go, "main.arcp").code, code, "{path}");
    }
    // One file by three ways is one file.
    fs::write(go.join("main.arcp"), "use \"again/one.arcp\"; use \"first.arcp\"; use \"real/one.arcp\"; fn main() { print(one()); }").unwrap();
    assert_eq!(check_file(&go.join("main.arcp")).unwrap().len(), 2);
    // And it uses the same files, whichever of them comes first.
    fs::write(go.join("two.arcp"), "fn two() -> (r: i64) ensures r == 666 { return 666; }").unwrap();
    fs::write(go.join("real/two.arcp"), "fn two() -> (r: i64) ensures r == 2 { return 2; }").unwrap();
    fs::write(go.join("real/three.arcp"), "use \"two.arcp\"; fn three() -> (r: i64) ensures r == 3 { return two() + 1; }").unwrap();
    symlink("real/three.arcp", go.join("three.arcp")).unwrap();
    for uses in ["use \"three.arcp\"; use \"real/three.arcp\";", "use \"real/three.arcp\"; use \"three.arcp\";", "use \"again/three.arcp\";"] {
        fs::write(go.join("main.arcp"), format!("{uses} fn main() {{ print(three()); }}")).unwrap();
        assert!(check_file(&go.join("main.arcp")).is_ok(), "{uses}");
    }
    // The folder of a program is where its path says, also when that is a link to a file elsewhere.
    symlink("../in/main.arcp", dir.join("out/linked.arcp")).unwrap();
    assert_eq!(first(&dir, "out/linked.arcp").code, "AP0130");
}

#[test]
fn a_use_has_one_form() {
    for (src, code) in [
        ("use math; fn main() { print(min_i8(1, 2)); }", ""), ("use math; use math; fn main() { }", ""), ("fn f(use: i64) -> (r: i64) { return use; }", ""),
        ("fn main() { } use math;", "AP0001"), ("use math fn main() { }", "AP0001"), ("use; fn main() { }", "AP0001"), ("use math, math; fn main() { }", "AP0001"),
        ("use math;", "AP0001"), ("use maths; fn main() { }", "AP0132"), ("use Math; fn main() { }", "AP0132"),
        // Only a text: there is no folder to look in.
        ("use \"a.arcp\"; fn main() { }", "AP0130"), ("use \"/etc/passwd\"; fn main() { }", "AP0131"),
        ("fn main() { print(min_i8(1, 2)); }", "AP0101"), ("fn main() { print(min(1, 2)); }", "AP0101"), ("use math; fn main() { print(min(1, 2)); }", "AP0101"),
        ("use math; fn f(a: i64) -> (r: i64) ensures r == abs_i64(a) { return a; }", "AP0205"),
        ("use math; fn f(a: i64) -> (r: i64) { return abs_i64(a); }", "AP0302"),
        ("use math; fn f(a: i64) -> (r: i64) requires a > 0 ensures r == a + 1 { return abs_i64(a); }", "AP0303"),
        // Only what the contract says is known, not what the function does.
        ("use math; fn f() -> (r: i64) ensures r == 8 { return power_i64(2, 3); }", "AP0303"),
        ("use math; fn f() -> (r: i64) ensures r == 9 { return power_i64(3, 2); }", ""),
    ] {
        assert_eq!(check(src).map_or_else(|p| p[0].code, |_| ""), code, "{src}");
    }
    // First guesses, and what has to be in the hint.
    for (src, hint) in [
        ("use math; fn main() { print(abs_u32(4)); }", "`abs_i32`"), ("fn main() { print(gcd_u8(4, 2)); }", "add `use math;`"),
        ("use math; fn main() { print(pow_i64(4, 2)); }", "`power_i64`"), ("use math; fn main() { print(sqrt(4)); }", "`root_u32`"),
        ("use math; fn main() { print(cube(4)); }", "`arcproof library math`"),
        ("use math; fn main() { print(math::max(1, 2)); }", "their own name"), ("use math::*; fn main() { }", "their own name"),
        ("import math; fn main() { }", "`use math;`"), ("fn main() { use math; }", "top of the file"), ("use 'shapes.arcp'; fn main() { }", "double quotes"),
        ("use math as m; fn main() { }", "only `use math;`"),
        ("use math; fn f() -> (r: i64) ensures r == 8 { return power_i64(2, 3); }", "cannot be changed"),
        ("use math; fn g() -> (r: i64) { return 1; } fn f() -> (r: i64) ensures r == 1 { return g(); }", "add an `ensures`"),
    ] {
        let p = check(src).unwrap_err().remove(0);
        assert!(p.hint.contains(hint), "{src}\n{p:?}");
    }
    assert!(check("fn f(use: i64) -> (r: i64) { let mut use2 = use; use2 = 1; return use2; } fn main() { let mut use = 1; use = 2; print(use); }").is_ok());
    let hint = check("fn main() { print(min(1, 2)); }").unwrap_err().remove(0).hint;
    assert!(hint.contains("`min_i64`") && hint.contains("`use math;`"), "{hint}");
    assert!(!check("use math; fn main() { print(min(1, 2)); }").unwrap_err().remove(0).hint.contains("use math"));
    assert!(check("use math; fn main() { print(math.min(1, 2)); }").unwrap_err().remove(0).hint.contains("their own name"));
    // What is not used is not there.
    let names: Vec<String> = check("use math; fn main() { print(min_i8(1, 2)); }").unwrap().into_iter().map(|f| f.name).collect();
    assert_eq!(names, ["main", "min_i8"]);
}

/// A file sees the constants of the files that it uses and no others, in a circle too. A name is one thing in the whole program.
#[test]
fn constants_of_other_files() {
    let size = "use \"more.arcp\";\nconst WIDTH = 5;\nconst HEIGHT = LINES + 1;\nconst CELLS = WIDTH * HEIGHT;\n";
    let dir = folder("constants", &[
        ("lib/size.arcp", size),
        ("lib/more.arcp", "use \"size.arcp\";\nconst LINES = 1;\nconst TWICE = 2 * CELLS;\nfn total(a: [u8; CELLS]) -> (r: u8) ensures r == a[CELLS - 1] { return a[LINES + 8]; }"),
        ("right.arcp", "use \"lib/size.arcp\"; use \"lib/more.arcp\";\nfn area(cells: [u8; CELLS]) -> (r: u32) ensures r == WIDTH * 2 { return cells.len; }\nfn main() { let c = [7; CELLS]; print(area(c), \" \", total(c), \" \", TWICE); }"),
        ("far.arcp", "use \"lib/size.arcp\";\nfn f() -> (r: i32) ensures r == 1 {\n let x = LINES; return x; }"),
        ("length.arcp", "use \"lib/size.arcp\";\nfn f(a: [u8; LINES]) -> (r: i32) { return 1; }"),
        ("twice.arcp", "use \"lib/size.arcp\";\n\nconst WIDTH = 6;"),
        ("function.arcp", "use \"lib/size.arcp\";\nfn HEIGHT() -> (r: i32) = 1;"),
        ("input.arcp", "use \"lib/size.arcp\";\nfn f(WIDTH: i32) -> (r: i32) { return 1; }"),
        ("inner.arcp", "use \"lib/size.arcp\";\nfn f(a: [u8]) -> (r: i32) requires forall WIDTH in 0..a.len: a[WIDTH] > 0 { return 1; }"),
        ("late.arcp", "const N = M + 1;\nconst M = 3;"),
    ]);
    let program = check_file(&dir.join("right.arcp")).unwrap_or_else(|p| panic!("{p:?}"));
    let mut m = interp::Machine::new(&program);
    m.call(m.functions["main"], &[]).unwrap();
    assert_eq!(m.printed, "10 7 20\n");
    // As with functions: the second one that is read gets the message, and it names the first.
    assert_eq!(wrong(&dir, "twice.arcp"), ("AP0102", "lib/size.arcp".into(), 2));
    for (main, line) in [("far.arcp", 3), ("length.arcp", 2), ("function.arcp", 2), ("input.arcp", 2), ("inner.arcp", 2), ("late.arcp", 1)] {
        println!("{:?} {}", wrong(&dir, main), first(&dir, main).text);
        assert_eq!((wrong(&dir, main).1.as_str(), wrong(&dir, main).2), (main, line));
    }
}

/// The whole library is proven, also what no program uses yet, and its contracts are as tight as the definition says.
#[test]
fn the_library_is_proven() {
    let program = check(files::library("math").unwrap()).unwrap();
    assert_eq!(program.len(), 56);
    for (name, promise) in promises(&program) {
        let (what, ty) = name.rsplit_once('_').unwrap();
        match what {
            "power" | "gcd" | "digit_sum" => assert!(matches!(promise, Promise::More { .. }), "{name}"),
            _ => assert_eq!(promise, Promise::One, "{name}"),
        }
        let f = program.iter().find(|f| f.name == name).unwrap();
        assert!(f.params.iter().all(|p| p.1.to_string() == ty) && f.result.as_ref().unwrap().1.to_string() == ty, "{name}");
    }
}

/// What a contract leaves open, and everything else, against the same thing written in Rust.
#[test]
fn the_library_gives_the_right_answers() {
    let program = check(files::library("math").unwrap()).unwrap();
    let mut seed = 7u64;
    let mut runs = 0;
    for f in &program {
        let mut machine = interp::Machine::new(&program);
        let (what, _) = f.name.rsplit_once('_').unwrap();
        let Ty::Num(signed, bits) = f.params[0].1 else { panic!() };
        let (lo, hi): (i128, i128) = if signed { (-(1 << (bits - 1)), (1 << (bits - 1)) - 1) } else { (0, (1 << bits) - 1) };
        let mut numbers: Vec<i128> = (-3..=12).chain([99, 100, 101, 1000]).chain([lo, lo + 1, lo / 2, hi / 2, hi - 1, hi]).collect();
        let root = hi.isqrt();
        numbers.extend([root * root - 1, root * root, root * root + 1]);
        for n in 1..=bits {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            numbers.push((seed >> (64 - n)) as i128);
        }
        numbers.retain(|n| (lo..=hi).contains(n));
        let count = f.params.len();
        for a in &numbers {
            for b in if count > 1 { &numbers[..] } else { &[0][..] } {
                for c in if count > 2 { &numbers[..] } else { &[0][..] } {
                    let args = &[*a, *b, *c][..count];
                    if !machine.allows(f, args) {
                        continue;
                    }
                    let (a, b, c) = (*a, *b, *c);
                    let want = match what {
                        "min" => a.min(b),
                        "max" => a.max(b),
                        "clamp" => a.clamp(b, c),
                        "abs" => a.abs(),
                        "sign" => a.signum(),
                        "divide_up" => (a + b - 1) / b,
                        "root" => a.isqrt(),
                        "power" => (0..b.min(200)).try_fold(1i128, |p, _| p.checked_mul(a).filter(|p| *p <= hi)).unwrap_or(hi),
                        "gcd" => { let (mut x, mut y) = (a, b); while y != 0 { (x, y) = (y, x % y); } x }
                        "digit_sum" => a.to_string().bytes().map(|d| (d - b'0') as i128).sum(),
                        "digit_count" => a.to_string().len() as i128,
                        _ => panic!("{what} has no test"),
                    };
                    machine.passes = 100_000;
                    let found = machine.call(f, args);
                    // The interpreter cannot hold base * base for the largest numbers. It says so, and only there.
                    if std::mem::take(&mut machine.too_big) {
                        assert!(what == "power" && a > 1 << 63, "{} {args:?}", f.name);
                        continue;
                    }
                    assert_eq!(found, Ok(want), "{} {args:?}", f.name);
                    runs += 1;
                }
            }
        }
    }
    assert!(runs > 100_000, "{runs}");
}

#[test]
fn the_example_stays_proven() {
    let program = check_file(&Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/files/parcel.arcp")).unwrap();
    assert!(promises(&program).iter().all(|p| p.1 == Promise::One));
}
