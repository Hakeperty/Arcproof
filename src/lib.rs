//! The ArcProof compiler. SPEC.md says what the language means and which of these files are trusted.
#![forbid(unsafe_code)]

pub mod ast;
pub mod bigint;
pub mod explain;
pub mod files;
pub mod kernel;
pub mod logic;
pub mod parser;
pub mod products;
pub mod prove;
mod simplex;
pub mod suggest;
pub mod types;
pub mod vcgen;
pub mod x86;

use ast::{problem, Function, Pos, Problem};
use products::{settle, Settled};
use prove::Effort;
use std::collections::HashMap;
use std::path::Path;
use std::time::Duration;

/// What one condition may take, and a whole program. The time is far more than that work takes on a normal computer.
const ONE: (u64, Duration) = (1_500_000_000, Duration::from_secs(120));
const ALL: (u64, Duration) = (6 * ONE.0, Duration::from_secs(600));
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
    deep(|| whole(files::of_text(src)))
}

/// The same for a file and all the files it uses.
pub fn check_file(path: &Path) -> Result<Vec<Function>, Vec<Problem>> {
    deep(|| whole(files::of_file(path)))
}

fn whole((program, files): (Result<Vec<Function>, Problem>, files::Files)) -> Result<Vec<Function>, Vec<Problem>> {
    program.map_err(|p| vec![p]).and_then(|p| on_deep_stack(p, &files)).map_err(|mut all| {
        files.locate(&mut all);
        all
    })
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
            let promise = match left.part(effort((ONE.0 / 5, ONE.1)), |e| settle(&q.condition, &q.products, e)) {
                Settled::Proven => Promise::One,
                Settled::Wrong(m) => {
                    let mut all = shown(&q.names, &m);
                    let [b, a] = [all.pop().unwrap().1, all.pop().unwrap().1];
                    Promise::More { inputs: all, answers: [a, b] }
                }
                _ => Promise::Unknown,
            };
            Some((f.name.clone(), promise))
        }).collect()
    })
}

fn shown(names: &[(String, ast::Ty, vcgen::Val)], model: &[bigint::Int]) -> Vec<(String, String)> {
    names.iter().map(|(n, _, v)| (n.clone(), match v {
        vcgen::Val::Num(e) => e.eval(model).to_string(),
        vcgen::Val::Bool(b) => b.eval(model).to_string(),
    })).collect()
}

fn on_deep_stack(mut program: Vec<Function>, files: &files::Files) -> Result<Vec<Function>, Vec<Problem>> {
    types::check(&mut program).map_err(|p| vec![p])?;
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
            match left.part(effort(ONE), |e| settle(&q.condition, &q.products, e)) {
                Settled::Proven if !q.possible => {}
                Settled::Proven => {
                    // Everything about this function would follow from an impossible start.
                    problems.push(p);
                    return false;
                }
                Settled::Wrong(_) if q.possible => {}
                Settled::Wrong(model) => {
                    let calls = q.relies_on().iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", ");
                    if !calls.is_empty() {
                        let fixed = q.relies_on().iter().all(|n| files.in_library(functions[*n].pos));
                        let what = if fixed { "The library cannot be changed: test the result with an `if`, or write a function of your own with the `ensures` that you need" }
                            else { "If it never gives what the example says, add an `ensures` that tells so" };
                        let also = format!("Of {calls} only the `ensures` is known here. {what}");
                        p.hint = if p.hint.is_empty() { also } else { format!("{}. {also}", p.hint) };
                    }
                    (p.values, p.after) = (shown(&q.names, &model), shown(&q.after, &model));
                    problems.push(p);
                }
                Settled::Refused(why) => problems.push(problem("AP0391", p.pos, format!("the checker refused the prover's answer: {why}"), "this is a mistake in ArcProof; please report it")),
                Settled::GaveUp => problems.push(Problem { unsure: p.unsure, ..problem("AP0390", p.pos, format!("gave up at the limit. This is not known to be right or wrong: {}", p.text), "split the function into smaller ones with contracts") }),
                Settled::Unsettled => problems.push(Problem { unsure: p.unsure, ..problem("AP0392", p.pos, format!("could not settle this. It is not known to be right or wrong: {}", p.text),
                    "it multiplies or divides two variables, which cannot always be proven. Tighter limits in `requires` often help") }),
            }
            true
        });
        // What goes wrong before any loop, or without an input that is allowed, needs something else than an invariant.
        let loops = problems[before..].iter().all(|p| p.unsure);
        if let Some(first) = problems.get_mut(before).filter(|_| loops) {
            if let Some(found) = left.part(effort(LOOK), |e| suggest::invariants(f, &functions, e)) {
                first.add = found.into_iter().flat_map(|(at, all)| all.into_iter().map(move |e| (at, format!("invariant {}", suggest::text(&e))))).collect();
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
        _ if problems.iter().all(|p| ["AP0390", "AP0392"].contains(&p.code)) => 3,
        _ => 1,
    }
}
