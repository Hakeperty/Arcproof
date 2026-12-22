//! The ArcProof compiler. SPEC.md says what the language means and which of these files are trusted.
#![forbid(unsafe_code)]

pub mod arrays;
pub mod ast;
pub mod bigint;
pub mod explain;
pub mod files;
pub mod forall;
pub mod help;
pub mod instances;
pub mod kernel;
pub mod lengths;
pub mod logic;
pub mod parser;
pub mod products;
pub mod prove;
pub mod remarks;
mod simplex;
pub mod suggest;
pub mod types;
pub mod vcgen;
pub mod x86;

use ast::{problem, Function, Pos, Problem};
use instances::{settle, Picture};
use products::Settled;
use prove::Effort;
use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::time::Duration;

/// What one condition may take, and a whole program. The time is far more than that work takes on a normal computer.
const ONE: (u64, Duration) = (1_500_000_000, Duration::from_secs(120));
const ALL: (u64, Duration) = (6 * ONE.0, Duration::from_secs(600));
/// So many errors about the text and the types of a program are shown. Seldom are more of them of any use.
const MOST: usize = 20;
/// Offered when something about a product cannot be settled. In a contract of a function it is known to whoever calls it.
const STEP: &str = "fn grows(a: u32, b: u32, c: u32) -> (ok: bool) requires a <= b ensures a * c <= b * c { return true; }";
/// To look for invariants that would help. Only a message depends on it, never whether a program is proven.
const LOOK: (u64, Duration) = (ONE.0 / 5, Duration::from_secs(60));

fn effort((work, time): (u64, Duration)) -> Effort {
    Effort::new(work, time)
}

/// The compiler follows the shape of the program and of the proof, so deep ones need a deep stack. See prove::DEEPEST.
fn deep<T: Send>(f: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|s| std::thread::Builder::new().stack_size(1 << 30).spawn_scoped(s, f).expect("cannot start a thread").join())
        .unwrap_or_else(|p| std::panic::resume_unwind(p))
}

/// The program, when all of it is proven. It can use the library, but no files.
pub fn check(src: &str) -> Result<Vec<Function>, Vec<Problem>> {
    deep(|| whole(files::of_text(src))).map(|p| p.0)
}

/// The same for a file and all the files it uses.
pub fn check_file(path: &Path) -> Result<Vec<Function>, Vec<Problem>> {
    check_files(path).map(|p| p.0)
}

/// Also gives the files, for `remarks_in`.
pub fn check_files(path: &Path) -> Result<(Vec<Function>, files::Files), Vec<Problem>> {
    deep(|| whole(files::of_file(path)))
}

fn whole((found, files): (files::Found, files::Files)) -> Result<(Vec<Function>, files::Files), Vec<Problem>> {
    match on_deep_stack(found, &files) {
        Ok(program) => Ok((program, files)),
        Err(mut all) => {
            files.locate(&mut all);
            Err(all)
        }
    }
}

/// What a contract says about the answer. This is information, not an error: a loose contract can be what you want.
#[derive(Debug, PartialEq)]
pub enum Promise {
    /// For every input there is only one answer that keeps the contract. It can still be another one than you meant.
    One,
    /// These inputs allow both of these answers.
    More { inputs: Vec<(String, String)>, answers: [String; 2] },
    Unknown,
}

/// How much does each contract say? Only for a program that is proven.
pub fn promises(program: &[Function]) -> Vec<(String, Promise)> {
    deep(|| {
        let functions: HashMap<&str, &Function> = program.iter().map(|f| (f.name.as_str(), f)).collect();
        let mut left = effort(ONE);
        program.iter().filter_map(|f| {
            let q = vcgen::only_answer(f, &functions)?;
            let promise = match left.part(effort((ONE.0 / 5, ONE.1)), |e| settle(&q, e)) {
                (Settled::Proven, _) => Promise::One,
                (Settled::Wrong(_), Some(p)) => {
                    let (inputs, answers) = q.names.split_at(q.names.len() - 2);
                    let answers = [0, 1].map(|i| match &shown(&answers[i..=i], &p)[..] {
                        [(n, v)] if *n == answers[i].0 => v.clone(),
                        all => all.iter().map(|(n, v)| format!("{n} = {v}")).collect::<Vec<_>>().join(", "),
                    });
                    Promise::More { inputs: shown(inputs, &p), answers }
                }
                _ => Promise::Unknown,
            };
            Some((f.name.clone(), promise))
        }).collect()
    })
}

/// What is allowed in a proven program, but probably not meant. It changes nothing about what is proven.
pub fn remarks(program: &[Function]) -> Vec<Problem> {
    remarks_in(program, &files::Files::default())
}

/// The same with the file and line of each, and nothing about the library, where the user can change nothing.
pub fn remarks_in(program: &[Function], files: &files::Files) -> Vec<Problem> {
    let mut all = deep(|| remarks::remarks(program, |f| !files.in_library(f.pos)));
    files.locate(&mut all);
    all
}

pub(crate) fn shown(names: &[(String, ast::Ty, vcgen::Val)], picture: &Picture) -> Vec<(String, String)> {
    names.iter().flat_map(|(n, _, v)| picture.show(n, v)).collect()
}

fn on_deep_stack(found: files::Found, files: &files::Files) -> Result<Vec<Function>, Vec<Problem>> {
    let files::Found { functions: mut program, problems: mut wrong, lost, hints } = found;
    // On a line that could not be read, nothing else is certain.
    let read: HashSet<u32> = wrong.iter().map(|p| p.pos.0).collect();
    wrong.extend(types::all(&mut program, &lost, &hints).into_iter().filter(|p| !read.contains(&p.pos.0)));
    if wrong.iter().any(|p| !p.code.is_empty()) {
        wrong.retain(|p| !p.code.is_empty());
        wrong.sort_by_key(|p| p.pos);
        if lost.is_empty() {
            remarks::who_gets_to_the_end(&mut wrong, &program);
        }
        wrong.truncate(MOST);
        return Err(wrong);
    }
    if !wrong.is_empty() || !lost.is_empty() {
        return Err(vec![problem("AP0103", Pos(1, 1), "something in this program is wrong, but the compiler cannot say what", "this is a mistake in ArcProof; please report it")]);
    }
    if program.is_empty() {
        return Err(vec![problem("AP0001", Pos(1, 1), "this file has no functions", "add `fn main() { ... }`. The `main` of a file that it uses does not count")]);
    }
    let functions: HashMap<&str, &Function> = program.iter().map(|f| (f.name.as_str(), f)).collect();
    let mut left = effort(ALL);
    let mut problems = Vec::new();
    for f in &program {
        let before = problems.len();
        vcgen::questions(f, &functions, &mut |q| {
            let mut p = q.problem.clone();
            if left.over() {
                problems.push(problem("AP0390", p.pos, "this program took too much work in all, so nothing is known from here on", "a program is proven as a whole. Check its files one by one to find the slow functions, and split those into smaller ones with contracts"));
                return false;
            }
            let (settled, picture) = left.part(effort(ONE), |e| settle(&q, e));
            match settled {
                Settled::Proven if !q.possible => {}
                Settled::Proven => {
                    // Everything about this function would follow from an impossible start.
                    problems.push(p);
                    return false;
                }
                Settled::Wrong(_) if q.possible => {}
                Settled::Wrong(_) => {
                    let picture = picture.expect("an example comes with its picture");
                    let calls = q.relies_on().iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", ");
                    if !calls.is_empty() {
                        let fixed = q.relies_on().iter().all(|n| files.in_library(functions[*n].pos));
                        let what = if fixed { "The library cannot be changed: test the result with an `if`, or write a function of your own with the `ensures` that you need" }
                            else { "If it never gives what the example says, add an `ensures` that tells so" };
                        let also = format!("Of {calls} only the `ensures` is known here. {what}");
                        p.hint = if p.hint.is_empty() { also } else { format!("{}. {also}", p.hint) };
                    }
                    (p.values, p.after) = (shown(&q.names, &picture), shown(&q.after, &picture));
                    if p.code == "AP0302" {
                        if let Some(which) = help::broken_rule(&p, f, &functions) {
                            p.hint = format!("{which}. {}", p.hint.replacen("check it", "Check it", 1));
                        }
                    }
                    problems.push(p);
                }
                Settled::Refused(why) => problems.push(problem("AP0391", p.pos, format!("the checker refused the prover's answer: {why}"), "this is a mistake in ArcProof; please report it")),
                Settled::GaveUp => problems.push(Problem { unsure: p.unsure, ..problem("AP0390", p.pos, format!("gave up at the limit. This is not known to be right or wrong: {}", p.text),
                    if p.code == "AP0301" { p.hint } else { "split the function into smaller ones with contracts".into() }) }),
                Settled::Unsettled if instances::about_forall(&q) => problems.push(Problem { unsure: p.unsure, ..problem("AP0393", p.pos, format!("could not settle this. It is not known to be right or wrong: {}", p.text),
                    "a `forall` in it could not be settled at every place. Say what is needed about the places that this line uses") }),
                Settled::Unsettled => problems.push(Problem { unsure: p.unsure, ..problem("AP0392", p.pos, format!("could not settle this. It is not known to be right or wrong: {}", p.text),
                    // For a product that may not fit there is advice already.
                    if p.code == "AP0301" { format!("it multiplies or divides two variables, which cannot always be proven. {}", p.hint) } else { format!("it multiplies or divides two variables, which cannot always be proven. Prove one step at a time in a function of its own, such as `{STEP}`, and call it before this line, as in `let step = grows(w1, w2, h);`. Then `w1 * h <= w2 * h` is known") }) }),
            }
            true
        });
        // What goes wrong before any loop, or without an input that is allowed, needs something else than an invariant.
        let loops = problems[before..].iter().all(|p| p.unsure);
        if let Some(first) = problems.get_mut(before).filter(|_| loops) {
            if let Some(found) = left.part(effort(LOOK), |e| suggest::invariants(f, &functions, e)) {
                first.add = found.into_iter().flat_map(|(at, all)| all.into_iter().map(move |e| (at, format!("invariant {}", e)))).collect();
            }
        }
        if left.over() && !problems.is_empty() {
            break;
        }
    }
    if problems.is_empty() { Ok(program) } else { Err(problems) }
}

/// SPEC.md, "Errors".
pub fn exit_code(problems: &[Problem]) -> i32 {
    match problems {
        [] => 0,
        _ if problems.iter().any(|p| p.code < "AP0300") => 2,
        _ if problems.iter().all(|p| ["AP0390", "AP0392", "AP0393"].contains(&p.code)) => 3,
        _ => 1,
    }
}
