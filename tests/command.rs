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
}
