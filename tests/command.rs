//! The `arcproof` command: exit codes, what it writes, and what it leaves alone.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn folder(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn arcproof(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_arcproof")).args(args).current_dir(dir).env("ARCFLARE_HOME", dir.join("home")).output().unwrap()
}

fn code(dir: &Path, args: &[&str]) -> i32 {
    arcproof(dir, args).status.code().unwrap()
}

const WRONG: &str = "fn f(a: i32) -> (r: i32) { return a + 1; }\nfn main() { print(f(1)); }";
const INVALID: &str = "fn main() { print(x); }";

#[test]
fn exit_codes() {
    let dir = folder("codes");
    fs::write(dir.join("right.arcp"), "fn main() { }").unwrap();
    fs::write(dir.join("wrong.arcp"), WRONG).unwrap();
    fs::write(dir.join("invalid.arcp"), INVALID).unwrap();
    fs::write(dir.join("bytes.arcp"), [0xff, 0xfe, 0]).unwrap();
    fs::write(dir.join("nothing.arcp"), "fn f() -> (r: i32) { return 1; }").unwrap();
    assert_eq!(code(&dir, &["check", "right.arcp"]), 0);
    assert_eq!(code(&dir, &["check", "wrong.arcp"]), 1);
    assert_eq!(code(&dir, &["check", "invalid.arcp"]), 2);
    assert_eq!(code(&dir, &["check", "bytes.arcp"]), 2);
    assert_eq!(code(&dir, &["check", "missing.arcp"]), 2);
    assert_eq!(code(&dir, &["build", "nothing.arcp"]), 4);
    assert_eq!(code(&dir, &[]), 2);
    assert_eq!(code(&dir, &["check", "right.arcp", "-o", "x"]), 2);
}

#[test]
fn json_is_whole_whatever_the_text_is() {
    let dir = folder("json");
    fs::write(dir.join("a.arcp"), WRONG).unwrap();
    let out = arcproof(&dir, &["check", "a.arcp", "--json"]);
    assert_eq!(out.status.code(), Some(1));
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(text.starts_with("{\"file\":\"a.arcp\",\"proven\":false,\"problems\":[{\"code\":\"AP0301\",\"line\":1,\"column\":37,"), "{text}");
    assert!(text.contains("\"example\":{\"a\":\"2147483647\"}"), "{text}");
    fs::write(dir.join("b.arcp"), "\u{202e}\"\\").unwrap();
    let text = arcproof(&dir, &["check", "b.arcp", "--json"]).stdout;
    assert!(text.is_ascii() && text.iter().filter(|c| **c == b'\n').count() == 1);
    assert_eq!(code(&dir, &["explain", "AP0303"]), 0);
    assert_eq!(code(&dir, &["explain", "AP9999"]), 2);
}

#[test]
fn an_unproven_program_leaves_nothing_behind() {
    let dir = folder("unproven");
    fs::write(dir.join("wrong.arcp"), WRONG).unwrap();
    fs::write(dir.join("invalid.arcp"), INVALID).unwrap();
    for (file, want) in [("wrong.arcp", 1), ("invalid.arcp", 2)] {
        assert_eq!(code(&dir, &["build", file, "-o", "out"]), want);
        assert_eq!(code(&dir, &["run", file]), want);
    }
    assert!(!dir.join("out").exists() && !dir.join("home").exists());
}

#[test]
fn an_error_in_a_loop_shows_the_pass_and_offers_what_is_missing() {
    let dir = folder("loops");
    fs::write(dir.join("a.arcp"), "fn double(n: u8) -> (r: i32) ensures r == 2 * n {
  let mut k: u8 = 0;
  let mut s: i32 = 0;
  while k < n
    invariant s <= 2 * k
    decreases n - k
  { s = s + 2; k = k + 1; }
  return s;
}").unwrap();
    let out = arcproof(&dir, &["check", "a.arcp"]);
    assert_eq!(out.status.code(), Some(1));
    let text = String::from_utf8(out.stderr).unwrap();
    for part in ["AP0303", "the program may never have them", "Put this in front of `decreases` on line 6, and it is proven:\n        invariant k <= n\n        invariant s == 2 * k\n"] {
        assert!(text.contains(part), "{part}\n{text}");
    }
    assert!(!text.contains("pass starts"), "{text}");
    let text = String::from_utf8(arcproof(&dir, &["check", "a.arcp", "--json"]).stdout).unwrap();
    assert!(text.contains("\"certain\":false") && text.contains("\"add\":[{\"line\":6,\"column\":5,\"text\":\"invariant k <= n\"}"), "{text}");
    fs::write(dir.join("b.arcp"), "fn main() { let mut k = 0; while k < 5 invariant k <= 5 decreases 5 - k { k = k + 2; } }").unwrap();
    let text = String::from_utf8(arcproof(&dir, &["check", "b.arcp"]).stderr).unwrap();
    assert!(text.contains("AP0307") && text.contains("when a pass starts with k = 4\n    and ends with k = 6\n"), "{text}");
    let text = String::from_utf8(arcproof(&dir, &["check", "b.arcp", "--json"]).stdout).unwrap();
    assert!(text.contains("\"example\":{\"k\":\"4\"},\"after\":{\"k\":\"6\"},\"certain\":false"), "{text}");
}

/// Every problem says its file, in the text and for tools, and what was there before keeps its place.
#[test]
fn problems_say_their_file() {
    let dir = folder("files");
    fs::create_dir(dir.join("lib")).unwrap();
    fs::write(dir.join("a.arcp"), "use \"lib/b.arcp\";\nfn main() { print(f(1)); }").unwrap();
    fs::write(dir.join("lib/b.arcp"), "// b\nfn f(a: i32) -> (r: i32) { return a + 1; }").unwrap();
    let text = String::from_utf8(arcproof(&dir, &["check", "a.arcp"]).stderr).unwrap();
    assert!(text.starts_with("lib/b.arcp:2:37: AP0301 "), "{text}");
    let text = String::from_utf8(arcproof(&dir, &["check", "a.arcp", "--json"]).stdout).unwrap();
    assert!(text.starts_with("{\"file\":\"a.arcp\",\"proven\":false,\"problems\":[{\"code\":\"AP0301\",\"line\":2,\"column\":37,") && text.ends_with("\"file\":\"lib/b.arcp\"}]}\n"), "{text}");
    assert_eq!(code(&dir, &["build", "a.arcp", "-o", "out"]), 1);
    assert!(!dir.join("out").exists());
    let out = arcproof(&dir, &["check", "none.arcp", "--json"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(out.stdout.starts_with(b"{\"file\":\"none.arcp\",\"proven\":false,\"problems\":[{\"code\":\"AP0130\","));
    fs::write(dir.join("c.arcp"), "use \"none.arcp\";\nfn main() { }").unwrap();
    assert_eq!(code(&dir, &["check", "c.arcp"]), 2);
    let library = arcproof(&dir, &["library", "math"]).stdout;
    fs::write(dir.join("math.arcp"), library).unwrap();
    assert_eq!(code(&dir, &["check", "math.arcp"]), 0);
    assert_eq!(code(&dir, &["library", "maths"]), 2);
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod builds {
    use super::*;
    use std::os::unix::fs::symlink;

    #[test]
    fn a_text_comes_out_as_it_was_written() {
        let dir = folder("texts");
        let text = "%s %n $(touch hit) `touch hit` '; {} {0} é 🦀 \0 \u{1b}[31m";
        fs::write(dir.join("a.arcp"), format!("fn main() {{ print(\"{text}\\n\\t\\\"\\\\\"); print(-5, \" \", true); }}")).unwrap();
        let out = arcproof(&dir, &["run", "a.arcp"]);
        assert_eq!(out.status.code(), Some(0));
        assert_eq!(String::from_utf8(out.stdout).unwrap(), format!("{text}\n\t\"\\\n-5 true\n"));
        assert!(!dir.join("hit").exists());
    }

    /// A name that is made in a loop needs a place of its own: a call after it must not write over it.
    #[test]
    fn names_made_in_a_loop_survive_a_call() {
        let dir = folder("places");
        fs::write(dir.join("a.arcp"), "fn half(a: i32) -> (r: i32) requires a >= 0 ensures 0 <= r and r <= a { let b = a / 2; return b; }
            fn main() {
              let mut k = 0;
              while k < 3 invariant 0 <= k and k <= 3 decreases 3 - k {
                let a = k + 10;
                let b = half(k + 100);
                let mut j = 0;
                while j < 2 invariant 0 <= j decreases 2 - j { let c = j * 7; print(a, \" \", b, \" \", half(40), \" \", c); j = j + 1; }
                k = k + 1;
              }
            }").unwrap();
        let out = arcproof(&dir, &["run", "a.arcp"]);
        assert_eq!(out.status.code(), Some(0));
        assert_eq!(String::from_utf8(out.stdout).unwrap(), "10 50 20 0\n10 50 20 7\n11 50 20 0\n11 50 20 7\n12 51 20 0\n12 51 20 7\n");
    }

    /// What is compiled is what was proven, from every file, with the `main` of the file that was asked for.
    #[test]
    fn a_program_of_two_files_runs() {
        let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/files");
        let dir = folder("two");
        let run = |file: &str, inputs: &[&str]| {
            let out = arcproof(&dir, &[&["run", example.join(file).to_str().unwrap()], inputs].concat());
            (out.status.code(), String::from_utf8(out.stdout).unwrap())
        };
        assert_eq!(run("parcel.arcp", &["300", "201", "90"]), (Some(0), "label:   60300 square millimetres\npostage: 450 cents\n".into()));
        assert_eq!(run("parcel.arcp", &["2001", "1", "1"]).0, Some(64));
        assert_eq!(run("lib/shapes.arcp", &[]), (Some(0), "a page is 62370 square millimetres\n".into()));
    }

    #[test]
    fn a_strange_file_name_stays_in_the_build_folder() {
        let dir = folder("names");
        fs::write(dir.join("..; touch hit $(x).arcp"), "fn main() { }").unwrap();
        assert_eq!(code(&dir, &["build", "..; touch hit $(x).arcp"]), 0);
        assert_eq!(fs::read_dir(dir.join("home/arcproof/build")).unwrap().count(), 1);
        assert_eq!(fs::read_dir(&dir).unwrap().count(), 2);
    }

    #[test]
    fn only_own_programs_are_replaced() {
        let dir = folder("replace");
        fs::write(dir.join("a.arcp"), "fn main() { print(1); }").unwrap();
        let build = |out: &str| code(&dir, &["build", "a.arcp", "-o", out]);
        assert_eq!(build("own"), 0);
        assert_eq!(build("own"), 0);

        // Notes that only mention the mark are not a program.
        let notes = format!("my notes about {}", arcproof::x86::MARK);
        fs::write(dir.join("notes"), &notes).unwrap();
        assert_eq!(build("notes"), 4);
        assert_eq!(fs::read_to_string(dir.join("notes")).unwrap(), notes);
        fs::copy("/bin/true", dir.join("other")).unwrap();
        assert_eq!(build("other"), 4);
        // The compiler has the mark in it too, but did not make itself.
        fs::copy(env!("CARGO_BIN_EXE_arcproof"), dir.join("compiler")).unwrap();
        assert_eq!(build("compiler"), 4);

        // A link is not followed and not replaced, whatever it points to.
        symlink(dir.join("own"), dir.join("link")).unwrap();
        symlink(dir.join("nowhere"), dir.join("dead")).unwrap();
        assert_eq!(build("link"), 4);
        assert_eq!(build("dead"), 4);
        assert!(!dir.join("nowhere").exists());
        fs::create_dir(dir.join("folder")).unwrap();
        assert_eq!(build("folder"), 4);
        assert_eq!(build("missing/out"), 4);
        assert!(fs::read_dir(&dir).unwrap().all(|f| !f.unwrap().file_name().to_string_lossy().contains(".new-")));
    }

    /// Output that got lost is not a success, and a program that was stopped is not "not proven".
    #[test]
    fn lost_output_is_reported() {
        use std::process::Stdio;
        let dir = folder("lost");
        fs::write(dir.join("a.arcp"), "fn main() { print(\"hello\"); }").unwrap();
        assert_eq!(code(&dir, &["build", "a.arcp", "-o", "a"]), 0);
        let full = fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
        assert_eq!(Command::new(dir.join("a")).stdout(full).status().unwrap().code(), Some(74));

        let lines = "print(\"a line that takes some room in the pipe\");\n".repeat(5000);
        fs::write(dir.join("b.arcp"), format!("fn main() {{ {lines} }}")).unwrap();
        let mut run = Command::new(env!("CARGO_BIN_EXE_arcproof")).args(["run", "b.arcp"]).current_dir(&dir)
            .env("ARCFLARE_HOME", dir.join("home")).stdout(Stdio::piped()).stderr(Stdio::null()).spawn().unwrap();
        drop(run.stdout.take());
        assert_eq!(run.wait().unwrap().code(), Some(141));
    }

    /// What `main` gets is what was written, or the program ends before `main` does anything.
    #[test]
    fn inputs_are_checked() {
        let dir = folder("inputs");
        let texts = ["", "0", "-0", "1", "-1", "+1", "007", " 1", "1 ", "1_0", "0x1", "1.5", "a", "-", "--1", "/", ":", "127", "128", "-128", "-129", "255", "256", "32767",
            "32768", "-32768", "-32769", "65535", "65536", "2147483647", "2147483648", "-2147483648", "-2147483649", "4294967295", "4294967296",
            "9223372036854775807", "9223372036854775808", "-9223372036854775808", "-9223372036854775809", "18446744073709551615", "18446744073709551616",
            "-18446744073709551615", "-18446744073709551616", "18446744073709551620", "99999999999999999999", "184467440737095516150",
            "340282366920938463463374607431768211456", "true", "false", "True", "tru", "truee", "t", "fals", "falsee", "falze", "\u{661}"];
        for ty in ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "bool"] {
            let file = format!("{ty}.arcp");
            fs::write(dir.join(&file), format!("fn main(before: u8, a: {ty}, after: i64) {{ print(before, \" \", a, \" \", after); }}")).unwrap();
            assert_eq!(code(&dir, &["build", &file, "-o", ty]), 0);
            for t in texts {
                // Rust reads "+1" too; here a number has one way to be written, apart from zeros in front.
                let digits = t.strip_prefix('-').unwrap_or(t);
                let number = t.parse::<i128>().ok().filter(|_| !t.starts_with('+') && !digits.is_empty());
                let fits = |bits: u32, signed: bool| number.filter(|n| match signed {
                    true => (-(1i128 << (bits - 1))..1 << (bits - 1)).contains(n),
                    false => !t.starts_with('-') && (0..1 << bits).contains(n),
                }).map(|n| n.to_string());
                let want = match ty {
                    "bool" => Some(t.to_string()).filter(|t| t == "true" || t == "false"),
                    _ => fits(ty[1..].parse().unwrap(), ty.starts_with('i')),
                };
                let out = Command::new(dir.join(ty)).args(["7", t, "-9"]).output().unwrap();
                match want {
                    Some(v) => assert_eq!((out.status.code(), String::from_utf8(out.stdout).unwrap()), (Some(0), format!("7 {v} -9\n")), "{ty} {t:?}"),
                    None => assert!(out.status.code() == Some(64) && out.stdout.is_empty() && out.stderr.starts_with(b"this program needs: <before> <a> <after>\n"), "{ty} {t:?}"),
                }
            }
            for args in [&[][..], &["1"], &["1", "1"], &["1", "1", "1", "1"]] {
                assert_eq!(Command::new(dir.join(ty)).args(args).output().unwrap().status.code(), Some(64));
            }
        }
    }

    #[test]
    fn what_main_requires_is_checked() {
        let dir = folder("requires");
        fs::write(dir.join("a.arcp"), "fn small(n: u8) -> (r: bool) ensures r == (n < 50) { return n < 50; }
            fn main(a: u8, b: u8, on: bool)
              requires a <= 100 and b <= 100 requires a + b > 5 or on
              requires small(a) and 5 < 7 requires 1 + b != 1 requires a / b <= 9 and -1 < (if on { 0 } else { 2 - 1 })
            { print(\"ran \", 90 / b, on); }").unwrap();
        assert_eq!(code(&dir, &["build", "a.arcp", "-o", "a"]), 0);
        for a in [0u32, 1, 3, 9, 10, 49, 50, 100, 101, 255] {
            for b in [0u32, 1, 2, 4, 5, 100, 101, 255] {
                for on in [true, false] {
                    let right = a <= 100 && b <= 100 && (a + b > 5 || on) && a < 50 && b != 0 && a / b <= 9;
                    let out = Command::new(dir.join("a")).args([a.to_string(), b.to_string(), on.to_string()]).output().unwrap();
                    let want = if right { (Some(0), format!("ran {}{on}\n", 90 / b)) } else { (Some(64), String::new()) };
                    assert_eq!((out.status.code(), String::from_utf8(out.stdout).unwrap()), want, "{a} {b} {on}");
                }
            }
        }
        // `run` hands on everything after the file, also what looks like an option.
        let run = |args: &[&str]| code(&dir, &[&["run", "a.arcp"], args].concat());
        assert_eq!(run(&["9", "1", "true"]), 0);
        assert_eq!(run(&["9", "1", "--json"]), 64);
        assert_eq!(run(&[]), 64);
        // What is not text is a wrong input, not a crash.
        use std::os::unix::ffi::OsStrExt;
        let bytes = std::ffi::OsStr::from_bytes(b"\xff");
        let compiler = |args: &[&std::ffi::OsStr]| Command::new(env!("CARGO_BIN_EXE_arcproof")).args(args).current_dir(&dir).env("ARCFLARE_HOME", dir.join("home")).output().unwrap().status.code();
        assert_eq!(compiler(&["run".as_ref(), "a.arcp".as_ref(), bytes, "1".as_ref(), "true".as_ref()]), Some(64));
        assert_eq!(compiler(&["check".as_ref(), bytes]), Some(2));
        // A main without inputs does not look.
        fs::write(dir.join("b.arcp"), "fn main() { print(1); }").unwrap();
        assert_eq!(code(&dir, &["run", "b.arcp", "anything"]), 0);
    }
}
