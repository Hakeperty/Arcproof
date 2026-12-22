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
    assert_eq!(wrong(&dir, "last.arcp"), ("AP0001", "last2.arcp".into(), 4));
    assert_eq!(wrong(&dir, "deep.arcp"), ("AP0130", "deep2.arcp".into(), 2));
    // The lines that an error offers have the place in their own file too.
    let p = first(&dir, "loop.arcp");
    assert!(p.file.ends_with("loop2.arcp"), "{p:?}");
    assert!(!p.add.is_empty() && p.add.iter().all(|a| a.0.0 == 5), "{p:?}");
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
