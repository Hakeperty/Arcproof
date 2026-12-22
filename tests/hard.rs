//! The programs in tests/hard: real mistakes that people made in other languages, and work that is hard for provers.
//!
//! Each program says in a line `// expect: ...` what has to come out: `proven`, or `refused` with every code that is reported.
//! `// known gap: CODE, why` marks what should work and does not yet. When a gap closes, the test says so and still passes.
//! What must never happen, gap or not: that a program with a mistake in it is proven.
//!
//!   cargo test --release --test hard -- --nocapture                      everything but the gaps, in seconds
//!   cargo test --release --test hard -- --nocapture --include-ignored    the gaps too, about two minutes
//!
//! The table with all results and times is written to target/tmp/hard.txt and hard_gaps.txt.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;
use std::{fs, thread};

const THREADS: usize = 6;

struct Program {
    /// Such as `money/interest`.
    name: String,
    file: PathBuf,
    source: String,
    expect: String,
    gap: Option<String>,
}

fn folder() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/hard")
}

fn programs() -> Vec<Program> {
    let mut out = Vec::new();
    for topic in fs::read_dir(folder()).unwrap().map(|e| e.unwrap().path()).filter(|p| p.is_dir()) {
        for file in fs::read_dir(topic).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|x| x == "arcp")) {
            let name = file.strip_prefix(folder()).unwrap().with_extension("").to_string_lossy().into_owned();
            let source = fs::read_to_string(&file).unwrap();
            let line = |start: &str| source.lines().find_map(|l| l.strip_prefix(start)).map(str::to_string);
            let expect = line("// expect: ").unwrap_or_else(|| panic!("{name} does not say what to expect"));
            assert_eq!(expect != "proven", name.contains("_bug"), "{name}: programs with a mistake have `_bug` in their name, others do not");
            assert!(expect == "proven" || expect.starts_with("refused AP"), "{name}: {expect}");
            let gap = line("// known gap: ");
            out.push(Program { name, file, source, expect, gap });
        }
    }
    out.sort_by(|a, b| a.name.cmp(&b.name));
    out
}

fn result(source: &str) -> String {
    match arcproof::check(source) {
        Ok(_) => "proven".into(),
        Err(problems) => {
            let mut codes: Vec<&str> = problems.iter().map(|p| p.code).collect();
            codes.sort();
            codes.dedup();
            format!("refused {}", codes.join(" "))
        }
    }
}

/// Builds and starts a proven program, and compares what it prints with the numbers from tests/hard/expected.py.
fn prints_the_right_numbers(p: &Program) -> Result<(), String> {
    let program = Path::new(env!("CARGO_TARGET_TMPDIR")).join(p.name.replace('/', "-"));
    let built = Command::new(env!("CARGO_BIN_EXE_arcproof")).arg("build").arg(&p.file).arg("-o").arg(&program).output().unwrap();
    if !built.status.success() {
        return Err(format!("not built: {}", String::from_utf8_lossy(&built.stderr)));
    }
    let ran = Command::new(&program).output().unwrap();
    fs::remove_file(&program).unwrap();
    let (printed, wanted) = (String::from_utf8_lossy(&ran.stdout).into_owned(), fs::read_to_string(p.file.with_extension("out")).map_err(|e| format!("no .out file: {e}"))?);
    if ran.status.success() && printed == wanted { Ok(()) } else { Err(format!("printed\n{printed}wanted\n{wanted}")) }
}

fn run(all: Vec<Program>, table: &str) {
    let (next, rows, wrong) = (AtomicUsize::new(0), Mutex::new(Vec::new()), Mutex::new(Vec::new()));
    thread::scope(|s| {
        for _ in 0..THREADS {
            s.spawn(|| while let Some(p) = all.get(next.fetch_add(1, Ordering::Relaxed)) {
                let start = Instant::now();
                let found = result(&p.source);
                let seconds = start.elapsed().as_secs_f64();
                let unsettled = found.strip_prefix("refused ").is_some_and(|c| c.split(' ').all(|c| c == "AP0390" || c == "AP0392"));
                let mut verdict = match &p.gap {
                    _ if found == p.expect && p.gap.is_some() => "gap closed: remove the mark",
                    _ if found == p.expect => "as expected",
                    Some(_) if unsettled => "known gap",
                    _ if found == "proven" => "WRONG: PROVEN",
                    _ => "WRONG",
                };
                if found == "proven" && p.expect == "proven" && p.source.contains("fn main()") && cfg!(all(target_os = "linux", target_arch = "x86_64")) {
                    if let Err(e) = prints_the_right_numbers(p) {
                        verdict = "WRONG OUTPUT";
                        wrong.lock().unwrap().push(format!("{}: {e}", p.name));
                    }
                }
                if verdict == "WRONG" || verdict == "WRONG: PROVEN" {
                    wrong.lock().unwrap().push(format!("{}: {verdict}, expected {}, found {found}", p.name, p.expect));
                }
                rows.lock().unwrap().push(format!("{:<40} {:<16} {:<16} {seconds:>7.3} s  {verdict}", p.name, p.expect, found));
            });
        }
    });
    let mut rows = rows.into_inner().unwrap();
    rows.sort();
    let text = format!("{:<40} {:<16} {:<16} {:>9}\n{}\n", "program", "expected", "actual", "time", rows.join("\n"));
    fs::write(Path::new(env!("CARGO_TARGET_TMPDIR")).join(table), &text).unwrap();
    println!("{text}");
    let wrong = wrong.into_inner().unwrap();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A gap where a mistake is not named yet is in here too: it must never turn into "proven".
#[test]
fn hard_programs_come_out_as_expected() {
    let all: Vec<Program> = programs().into_iter().filter(|p| p.gap.is_none() || p.expect != "proven").collect();
    assert!(all.len() >= 200, "only {} programs", all.len());
    run(all, "hard.txt");
}

#[test]
#[ignore = "these wait for the time limit; run with --include-ignored to see which gaps are closed"]
fn known_gaps() {
    run(programs().into_iter().filter(|p| p.gap.is_some() && p.expect == "proven").collect(), "hard_gaps.txt");
}
