//! arcproof check | build | run

use arcproof::ast::{problem, Function, Pos, Problem};
use arcproof::explain::explain;
use arcproof::{check_files, exit_code, files, promises, remarks_in, x86, Promise};
use std::ffi::OsString;
use std::fs::OpenOptions;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::{env, fs};

const USAGE: &str = "usage: arcproof check <file.arcp> [--json]
       arcproof build <file.arcp> [-o <program>]
       arcproof run <file.arcp> [inputs of main]
       arcproof contract <file.arcp>    shows where a contract allows more than one answer
       arcproof library <name>          shows a library, as in `arcproof library math`
       arcproof explain <code>          explains an error, as in `arcproof explain AP0303`";

/// Text as JSON, for tools and models.
fn quoted(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' | '\\' => { out.push('\\'); out.push(c) }
            c if c.is_ascii_graphic() || c == ' ' => out.push(c),
            c => c.encode_utf16(&mut [0; 2]).iter().for_each(|u| out += &format!("\\u{u:04x}")),
        }
    }
    out + "\""
}

fn json(file: &str, problems: &[Problem], remarks: &[Problem]) -> String {
    let list = |all: &[Problem]| all.iter().map(|p| {
        let values = |all: &[(String, String)]| all.iter().map(|(n, v)| format!("{}:{}", quoted(n), quoted(v))).collect::<Vec<_>>().join(",");
        let add: Vec<String> = p.add.iter().map(|(at, t)| format!("{{\"line\":{},\"column\":{},\"text\":{}}}", at.0, at.1, quoted(t))).collect();
        format!("{{\"code\":{},\"line\":{},\"column\":{},\"text\":{},\"example\":{{{}}},\"after\":{{{}}},\"certain\":{},\"hint\":{},\"add\":[{}],\"file\":{},\"source\":{}}}",
            quoted(p.code), p.pos.0, p.pos.1, quoted(&p.text), values(&p.values), values(&p.after), !p.unsure, quoted(&p.hint), add.join(","), quoted(&p.file), quoted(&p.source.0))
    }).collect::<Vec<_>>().join(",");
    format!("{{\"file\":{},\"proven\":{},\"problems\":[{}],\"remarks\":[{}]}}", quoted(file), problems.is_empty(), list(problems), list(remarks))
}

fn contract(program: &[Function]) {
    for (name, promise) in promises(program) {
        match promise {
            Promise::One => println!("{name}: one answer for every input"),
            Promise::Unknown => println!("{name}: could not find out"),
            Promise::More { inputs, answers: [a, b] } => {
                let with: Vec<String> = inputs.iter().map(|(n, v)| format!("{n} = {v}")).collect();
                let with = if with.is_empty() { String::new() } else { format!(" for {}", with.join(", ")) };
                println!("{name}: the contract allows more than one answer{with}, such as {a} and {b}");
            }
        }
    }
}

fn show(p: &Problem, kind: &str) {
    eprintln!("{}:{}:{}: {kind}{} {}", p.file, p.pos.0, p.pos.1, p.code, p.text);
    if !p.source.0.is_empty() {
        eprintln!("{:>6} | {}\n       | {}", p.pos.0, p.source.0, p.source.1);
    }
    if !p.values.is_empty() {
        let list = |all: &[(String, String)]| all.iter().map(|(n, v)| format!("{n} = {v}")).collect::<Vec<_>>().join(", ");
        match p.after.is_empty() {
            true => eprintln!("    for example when {}", list(&p.values)),
            false => eprintln!("    for example when a pass starts with {}\n    and ends with {}", list(&p.values), list(&p.after)),
        }
        if p.unsure {
            eprintln!("    The invariants allow these values, but the program may never have them. If so, add an invariant that rules them out.");
        }
    }
    if !p.hint.is_empty() {
        eprintln!("    {}", p.hint);
    }
    for (i, (at, line)) in p.add.iter().enumerate() {
        if i == 0 || p.add[i - 1].0 != *at {
            eprintln!("    {} in front of `decreases` on line {}, and it is proven:", if i == 0 { "Put this" } else { "And this" }, at.0);
        }
        eprintln!("        {line}");
    }
}

fn folder() -> Result<PathBuf, String> {
    let home = env::var_os("ARCFLARE_HOME").map(PathBuf::from)
        .or_else(|| env::var_os(if cfg!(windows) { "USERPROFILE" } else { "HOME" }).map(|h| Path::new(&h).join(".arcflare")));
    let dir = home.ok_or("cannot find your home folder")?.join("arcproof").join("build");
    fs::create_dir_all(&dir).map_err(|e| format!("cannot make {}: {e}", dir.display()))?;
    Ok(dir)
}

/// May this path be written? Yes when nothing is there, or a program that ArcProof made.
fn ours(out: &Path) -> Result<(), String> {
    let Ok(there) = fs::symlink_metadata(out) else { return Ok(()) };
    let mark = x86::MARK.as_bytes();
    if there.is_file() && fs::read(out).is_ok_and(|b| b.starts_with(b"\x7fELF") && b.ends_with(mark)) {
        return Ok(());
    }
    Err(format!("{} is already there and was not made by ArcProof, so it is not replaced", out.display()))
}

fn build(file: &str, program: &[Function], out: Option<&str>) -> Result<PathBuf, String> {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        return Err("it is proven, but this version can only make programs for Linux on x86-64".into());
    }
    let code = x86::try_linux(program).map_err(|e| format!("it is proven, but cannot be built: {e}"))?;
    let out = match out {
        Some(o) => PathBuf::from(o),
        None => {
            let mut h = DefaultHasher::new();
            code.hash(&mut h);
            let stem: String = Path::new(file).file_stem().unwrap_or_default().to_string_lossy().chars().filter(|c| c.is_ascii_alphanumeric() || *c == '_').take(40).collect();
            folder()?.join(format!("{stem}-{:016x}", h.finish()))
        }
    };
    ours(&out)?;
    // Written beside its place and then moved there, so that a half-written program is never there.
    let mut near = out.clone().into_os_string();
    near.push(format!(".new-{}", std::process::id()));
    let near = PathBuf::from(near);
    let mut how = OpenOptions::new();
    how.write(true).create_new(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut how, 0o755);
    how.open(&near).map_err(|e| format!("cannot write {}: {e}", near.display()))
        .and_then(|mut f| f.write_all(&code).and_then(|_| f.sync_all()).and_then(|_| fs::rename(&near, &out)).map_err(|e| {
            let _ = fs::remove_file(&near);
            format!("cannot write {}: {e}", out.display())
        }))?;
    Ok(out)
}

#[cfg(unix)]
fn stopped_by(s: &std::process::ExitStatus) -> i32 {
    std::os::unix::process::ExitStatusExt::signal(s).unwrap_or(0)
}

#[cfg(not(unix))]
fn stopped_by(_: &std::process::ExitStatus) -> i32 {
    0
}

/// `given` is what follows the file of `run`: it is for the program, whatever it looks like.
fn compile(args: &[String], given: &[OsString]) -> i32 {
    // Everywhere else the option can stand in any place, but only `check` has it.
    let run = args.first().is_some_and(|c| c == "run");
    let as_json = !run && args.iter().any(|a| a == "--json");
    let args: Vec<String> = args.iter().filter(|a| run || *a != "--json").cloned().collect();
    let (command, file, out) = match &args[..] {
        [c, ..] if as_json && c != "check" => { eprintln!("{USAGE}"); return 2 }
        [c, code] if c == "explain" => match explain(code) {
            Some(text) => { print!("{text}"); return 0 }
            None => { eprintln!("there is no error with the code {code:?}"); return 2 }
        },
        [c, name] if c == "library" => match files::library(name) {
            Some(text) => { print!("{text}"); return 0 }
            None => { eprintln!("there is no library called {name:?}"); return 2 }
        },
        [c, f] if ["check", "build", "run", "contract"].contains(&c.as_str()) => (c.as_str(), f, None),
        [c, f, o, out] if c == "build" && o == "-o" => (c.as_str(), f, Some(out.as_str())),
        _ => {
            eprintln!("{USAGE}");
            return 2;
        }
    };
    let (program, files) = match check_files(Path::new(file)) {
        Ok(p) => p,
        Err(problems) if as_json => {
            println!("{}", json(file, &problems, &[]));
            return exit_code(&problems);
        }
        Err(problems) => {
            problems.iter().for_each(|p| show(p, ""));
            eprintln!("not proven. `arcproof explain {}` says more", problems[0].code);
            return exit_code(&problems);
        }
    };
    if as_json {
        println!("{}", json(file, &[], &remarks_in(&program, &files)));
        return 0;
    }
    if command == "contract" {
        contract(&program);
        return 0;
    }
    if command == "check" {
        println!("proven");
        remarks_in(&program, &files).iter().for_each(|p| show(p, "remark "));
        return 0;
    }
    if !program.iter().any(|f| f.name == "main") {
        show(&Problem { file: file.clone(), ..problem("AP0109", Pos(1, 1), "it is proven, but there is no `main` to start", "add `fn main() { ... }`. The `main` of a file that it uses does not count") }, "");
        return 4;
    }
    match build(file, &program, out) {
        Err(e) => { eprintln!("{e}"); 4 }
        Ok(path) if command == "build" => { println!("proven and built: {}", path.display()); 0 }
        Ok(path) => match Command::new(&path).args(given).status() {
            Ok(s) => s.code().unwrap_or_else(|| {
                // 1 would say "not proven". This is what a shell gives.
                eprintln!("the program was stopped: {s}");
                128 + stopped_by(&s)
            }),
            Err(e) => { eprintln!("cannot start {}: {e}", path.display()); 4 }
        },
    }
}

fn main() {
    let mut args: Vec<OsString> = env::args_os().skip(1).collect();
    let given = if args.first().is_some_and(|a| a == "run") && args.len() > 2 { args.split_off(2) } else { Vec::new() };
    let args: Result<Vec<String>, OsString> = args.into_iter().map(OsString::into_string).collect();
    std::process::exit(match args {
        Ok(args) => compile(&args, &given),
        Err(a) => { eprintln!("{} is not text", a.to_string_lossy()); 2 }
    });
}
