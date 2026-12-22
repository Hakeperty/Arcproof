//! The files of a program: finds what each `use` names, and makes one list of functions of them.
//!
//! Every function in that list is proven and only that list is compiled, so a mistake here cannot get something false proven.
//! It could only take another file than you meant, or say a wrong place in an error.

use crate::ast::{problem, Function, Pos, Problem, Ty, Use};
use crate::parser::Constant;
use crate::{help, parser, types};
use std::collections::{HashMap, HashSet};
use std::fs::{self, File};
use std::io::Read;
use std::path::{Path, PathBuf};

/// Comes with the compiler. In an error its name is in `<` and `>`, because it is no file.
const LIBRARY: [(&str, &str); 1] = [("math", include_str!("../library/math.arcp"))];
/// All files of a program together, in bytes. One file can have as much as the parser takes.
const LARGEST: usize = 16 << 20;
const MOST: usize = 1000;
/// More than anybody is shown.
const HINTS: usize = 100;

/// What makes two files the same.
#[derive(PartialEq)]
enum Key {
    /// The program itself, when it has no place of its own.
    Text,
    /// Without links, so that two ways to one file are the same.
    File(PathBuf),
    Library(&'static str),
}

struct Part {
    key: Key,
    name: String,
    src: String,
    /// The folder it is in, seen from the folder of the main file.
    folder: Vec<String>,
    /// The lines in the parts before it. A `Pos` counts them too, so it also tells which part it is in.
    before: u32,
    uses: Vec<usize>,
    constants: Vec<Constant>,
    functions: Vec<Function>,
}

#[derive(Default)]
pub struct Files {
    parts: Vec<Part>,
    /// The folder of the main file: as it was written, and without links. None when the program is only a text.
    root: Option<(PathBuf, PathBuf)>,
}

/// What was found of a program. When there are problems, or something is lost, it is refused.
#[derive(Default)]
pub struct Found {
    pub functions: Vec<Function>,
    pub problems: Vec<Problem>,
    /// Functions and constants that are missing for a reason that is among the problems.
    pub lost: HashSet<String>,
    /// What to say at a call of a function, or at another name, that is nowhere.
    pub hints: HashMap<Pos, String>,
}

pub fn library(name: &str) -> Option<&'static str> {
    LIBRARY.iter().find(|l| l.0 == name).map(|l| l.1)
}

/// Where a path leads, seen from the folder of the main file. The path was written in a file that is in `folder`.
fn place(folder: &[String], path: &str) -> Result<Vec<String>, (String, String)> {
    let wrong = |why: &str, hint: String| Err((format!("{path:?} {why}"), hint));
    if path.contains('\\') {
        return wrong("has a `\\` in it", "write `/` between folders, on every system".into());
    }
    if path.starts_with('/') || path.contains(':') {
        return wrong("does not start at this file", "write how to get there from the folder of this file, as in `use \"lib/shapes.arcp\";`".into());
    }
    if let Some(c) = path.chars().find(|c| !c.is_alphanumeric() && !" ._-/".contains(*c)) {
        return wrong(&format!("has {c:?} in it"), "the name of a used file has only letters, digits, spaces, `.`, `_` and `-`".into());
    }
    if !path.ends_with(".arcp") {
        let hint = if library(path).is_some() { format!("the library is `use {path};`, and a file is `use \"{path}.arcp\";`") } else { format!("write `use \"{path}.arcp\";`") };
        return wrong("does not end in `.arcp`", hint);
    }
    let mut out = folder.to_vec();
    for part in path.split('/') {
        match part {
            "" | "." => return wrong("has a part that says nothing", "write it without `./` and `//`".into()),
            ".." if out.pop().is_none() => return wrong("leads out of the folder of the main file", "a program can only use files in the folder of its main file, or in folders in there".into()),
            ".." => {}
            name => out.push(name.into()),
        }
    }
    Ok(out)
}

impl Files {
    fn add(&mut self, key: Key, name: String, src: String, folder: Vec<String>) -> usize {
        let before = self.parts.last().map_or(0, |p| p.before + p.src.bytes().filter(|b| *b == b'\n').count() as u32 + 1);
        self.parts.push(Part { key, name, src, folder, before, uses: Vec::new(), constants: Vec::new(), functions: Vec::new() });
        self.parts.len() - 1
    }

    /// The number of the part that is used. It is read when nothing used it before.
    fn find(&mut self, from: usize, wanted: &Use) -> Result<usize, Problem> {
        let say = |code, text: String, hint: &str| Err(problem(code, wanted.pos, text, hint));
        let name = &wanted.name;
        if wanted.library {
            let Some((name, src)) = LIBRARY.iter().find(|l| l.0 == name) else {
                return say("AP0132", format!("there is no library called `{name}`"), &format!("there is `math`. A file of your own is `use \"{name}.arcp\";`"));
            };
            let key = Key::Library(name);
            return match self.parts.iter().position(|p| p.key == key) {
                Some(i) => Ok(i),
                None => Ok(self.add(key, format!("<{name}>"), src.to_string(), Vec::new())),
            };
        }
        let at = place(&self.parts[from].folder, name).map_err(|(text, hint)| problem("AP0131", wanted.pos, text, hint))?;
        let Some((written, root)) = &self.root else {
            return say("AP0130", format!("cannot read {name:?}: this program is only a text, and not in a folder"), "put it in a file");
        };
        let shown = at.iter().fold(written.clone(), |p, part| p.join(part)).display().to_string();
        let file = match fs::canonicalize(at.iter().fold(root.clone(), |p, part| p.join(part))) {
            Ok(f) => f,
            Err(e) => return say("AP0130", format!("cannot read {shown}: {e}"), "the path starts at the folder of the file that says `use`"),
        };
        if let Some(i) = self.parts.iter().position(|p| matches!(&p.key, Key::File(f) if *f == file)) {
            return Ok(i);
        }
        if !file.starts_with(root) || file.extension().is_none_or(|e| e != "arcp") {
            return say("AP0131", format!("{shown} is a link that leads out of the folder of the main file, or to something else than ArcProof"), "put the file itself there");
        }
        // Not only a check for folders: opening something else, such as a pipe, can wait forever.
        if !fs::metadata(&file).is_ok_and(|m| m.is_file()) {
            return say("AP0130", format!("cannot read {shown}: it is not a file"), "");
        }
        let mut bytes = Vec::new();
        if let Err(e) = File::open(&file).and_then(|f| f.take(parser::LARGEST as u64 + 1).read_to_end(&mut bytes)) {
            return say("AP0130", format!("cannot read {shown}: {e}"), "");
        }
        if bytes.len() > parser::LARGEST {
            return say("AP0002", format!("{shown} is larger than 1 MB"), "split it into smaller files");
        }
        if self.parts.iter().map(|p| p.src.len()).sum::<usize>() + bytes.len() > LARGEST || self.parts.len() == MOST {
            return say("AP0002", format!("this program has more than {MOST} files, or more than 16 MB in all of them"), "");
        }
        let Ok(src) = String::from_utf8(bytes) else { return say("AP0130", format!("cannot read {shown}: it is not a text file"), "") };
        // Its own paths start where the file really is. With the way it was named here, that would depend on who used it first.
        let folder = file.strip_prefix(root).ok().and_then(Path::parent).map(|p| p.iter().map(|x| x.to_string_lossy().into()).collect());
        Ok(self.add(Key::File(file.clone()), shown, src, folder.unwrap_or_default()))
    }

    /// Everything that could be read, with the main file first. A mistake in one file does not hide those in another.
    fn read(&mut self) -> Found {
        let mut found = Found::default();
        // The files in which more functions may be missing than those with a known name.
        let mut unclear = HashSet::new();
        // What reading each part gave: its problems, and the names it has lost.
        let mut said = Vec::new();
        let mut i = 0;
        while i < self.parts.len() {
            let uses = self.read_part(i, &[], &mut said);
            let slips: HashSet<u32> = said[i].0.iter().map(|p: &Problem| p.pos.0).collect();
            for u in &uses {
                match self.find(i, u) {
                    Ok(used) => self.parts[i].uses.push(used),
                    Err(p) => {
                        unclear.insert(i);
                        // One slip makes others on the same line look wrong.
                        found.problems.extend(Some(p).filter(|p| !slips.contains(&p.pos.0)));
                    }
                }
            }
            i += 1;
        }
        self.constants(&mut said);
        for (i, (problems, lost)) in said.into_iter().enumerate() {
            found.problems.extend(problems.into_iter().map(|p| self.about_constants(i, p)));
            if lost.contains("") {
                unclear.insert(i);
            }
            found.lost.extend(lost);
        }
        self.names(&mut found, &unclear);
        self.leave_out();
        found.functions = self.parts.iter_mut().flat_map(|p| std::mem::take(&mut p.functions)).collect();
        found
    }

    /// Reads the text of a part, which can see these constants of other files.
    fn read_part(&mut self, i: usize, known: &[Constant], said: &mut Vec<(Vec<Problem>, HashSet<String>)>) -> Vec<Use> {
        let part = &mut self.parts[i];
        let parser::Read { uses, mut functions, constants, problems, lost } = parser::read(&part.src, part.before, known);
        // A used file can be a program too, but this one starts at its own `main`.
        functions.retain(|f| i == 0 || f.name != "main");
        (part.functions, part.constants) = (functions, constants);
        match said.get_mut(i) { Some(s) => *s = (problems, lost), None => said.push((problems, lost)) }
        uses
    }

    /// Constants are fixed while a file is read, so a file that uses others with constants is read again, now that they are known.
    /// Files can use each other in a circle, so this goes on until no file sees a constant that it has not seen before.
    fn constants(&mut self, said: &mut Vec<(Vec<Problem>, HashSet<String>)>) {
        let mut been: Vec<HashSet<String>> = vec![HashSet::new(); self.parts.len()];
        loop {
            let mut more = false;
            // What is used is mostly further down in the list.
            for i in (0..self.parts.len()).rev() {
                let mut known: Vec<Constant> = Vec::new();
                for u in self.parts[i].uses.iter().filter(|u| **u != i) {
                    known.extend(self.parts[*u].constants.iter().cloned());
                }
                if known.iter().fold(false, |new, c| been[i].insert(c.name.clone()) || new) {
                    self.read_part(i, &known, said);
                    more = true;
                }
            }
            if !more {
                return;
            }
        }
    }

    /// Where the constant is that this problem of a part misses.
    fn about_constants(&self, i: usize, p: Problem) -> Problem {
        if !["AP0101", "AP0112", "AP0113"].contains(&p.code) {
            return p;
        }
        let missing = p.text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_').find_map(|w| self.constant_elsewhere(i, w, p.pos));
        Problem { hint: missing.unwrap_or(p.hint), ..p }
    }

    /// What to say when this part cannot see the constant with this name at this place, though there is one.
    fn constant_elsewhere(&self, i: usize, name: &str, pos: Pos) -> Option<String> {
        let (j, c) = self.parts.iter().enumerate().find_map(|(j, p)| Some((j, p.constants.iter().find(|c| c.name == name)?)))?;
        let part = &self.parts[j];
        if i == j {
            return (c.pos > pos).then(|| format!("`{name}` is made further down, on line {}. A constant stands above the place where it is used", c.pos.0 - part.before));
        }
        (!self.parts[i].uses.contains(&j)).then(|| format!("`{name}` is a constant in {}, which this file does not use: {}", part.name, self.add_use(j)))
    }

    fn add_use(&self, j: usize) -> String {
        match &self.parts[j].key {
            Key::Library(l) => format!("add `use {l};` at the top"),
            _ => "add a `use` for that file at the top".into(),
        }
    }

    /// Everything that has a name in the whole program: its part, the name, its place, and whether it is a constant.
    fn named(&self) -> impl Iterator<Item = (usize, &String, Pos, bool)> {
        self.parts.iter().enumerate().flat_map(|(i, p)| {
            p.constants.iter().map(move |c| (i, &c.name, c.pos, true)).chain(p.functions.iter().map(move |f| (i, &f.name, f.pos, false)))
        })
    }

    /// A name means one function or constant in the whole program, and a file sees only its own and those of the files it uses.
    fn names(&mut self, found: &mut Found, unclear: &HashSet<usize>) {
        let mut all: HashMap<&str, (usize, Pos, bool)> = HashMap::new();
        let mut twice = HashSet::new();
        for (i, name, at, constant) in self.named() {
            let Some((j, pos, old)) = all.insert(name, (i, at, constant)).filter(|o| o.0 != i) else { continue };
            // The user can only change the place that is not in the library.
            let ((other, there, constant), here) = if self.is_library(i) { ((i, at, constant), pos) } else { ((j, pos, old), at) };
            let what = &self.parts[other];
            let kind = if constant { "constant" } else { "function" };
            let hint = if self.is_library(other) { "a function of the library cannot be replaced: choose another name" } else { "a program has every name once, whatever file it is in: rename one of them" };
            found.problems.push(problem("AP0102", here, format!("there is already a {kind} called `{name}`, in {} on line {}", what.name, there.0 - what.before), hint));
            twice.insert(name.clone());
        }
        let mut missing = HashSet::new();
        for (i, f) in self.each() {
            let uses = &self.parts[i].uses;
            for (name, pos) in types::mentioned(f).into_iter().filter(|c| c.0 != "main" && !twice.contains(&c.0) && !found.lost.contains(&c.0)) {
                match all.get(name.as_str()) {
                    // The type checker says that it is no function.
                    Some((.., true)) => {}
                    Some((j, ..)) if *j == i || uses.contains(j) => {}
                    // It may be in what is missing here.
                    _ if unclear.contains(&i) || uses.iter().any(|u| unclear.contains(u)) => { missing.insert(name); }
                    Some((j, ..)) => {
                        found.problems.push(problem("AP0101", pos, format!("`{name}` is in {}, which this file does not use", self.parts[*j].name), self.add_use(*j)));
                    }
                    // It is reported with the types, which know more about this place. Looking for a hint takes time.
                    None if found.hints.len() < HINTS => { found.hints.insert(pos, self.not_there(i, &name)); }
                    None => {}
                }
            }
        }
        let any = self.parts.iter().any(|p| !p.constants.is_empty());
        for (i, f) in self.each().filter(|(i, _)| any || unclear.contains(i)) {
            let open = unclear.contains(&i) || self.parts[i].uses.iter().any(|u| unclear.contains(u));
            for (name, pos) in types::names(f) {
                if let Some(hint) = self.constant_elsewhere(i, &name, pos) {
                    found.hints.insert(pos, hint);
                } else if open && name.chars().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_') {
                    // It looks like a constant, and may be one in what is missing here.
                    missing.insert(name);
                }
            }
        }
        // Which of the two a call means is not known, so nothing more is said about them.
        self.parts.iter_mut().for_each(|p| p.functions.retain(|f| !twice.contains(&f.name)));
        found.lost.extend(twice.into_iter().chain(missing));
    }

    /// What to say in this part about a function that no part has.
    fn not_there(&self, i: usize, name: &str) -> String {
        let uses = &self.parts[i].uses;
        let has = |l| uses.iter().any(|u| self.parts[*u].key == Key::Library(l));
        if let Some((library, names)) = known(name) {
            return format!("the library has {names}{}", if has(library) { String::new() } else { format!(": add `use {library};` at the top") });
        }
        let seen = self.each().filter(|(j, _)| *j == i || uses.contains(j)).map(|(_, f)| f.name.as_str()).filter(|n| *n != "main");
        if let Some(near) = help::nearest(name, seen) {
            return format!("did you mean `{near}`?");
        }
        LIBRARY.iter().find(|l| has(l.0)).map_or(String::new(), |l| format!("write it yourself, or see what the library has with `arcproof library {}`", l.0))
    }

    fn each(&self) -> impl Iterator<Item = (usize, &Function)> {
        self.parts.iter().enumerate().flat_map(|(i, p)| p.functions.iter().map(move |f| (i, f)))
    }

    fn is_library(&self, i: usize) -> bool {
        matches!(self.parts[i].key, Key::Library(_))
    }

    /// Takes away what nothing calls in the library, not even a contract. The rest of it is proven like everything else.
    fn leave_out(&mut self) {
        let all: HashMap<&str, &Function> = self.each().map(|(_, f)| (f.name.as_str(), f)).collect();
        let mut left: Vec<&Function> = self.each().filter(|(i, _)| !self.is_library(*i)).map(|(_, f)| f).collect();
        let mut needed: HashSet<String> = HashSet::new();
        while let Some(f) = left.pop() {
            for (name, _) in types::mentioned(f) {
                if let Some(g) = all.get(name.as_str()) {
                    if needed.insert(name) {
                        left.push(g);
                    }
                }
            }
        }
        for p in self.parts.iter_mut().filter(|p| matches!(p.key, Key::Library(_))) {
            p.functions.retain(|f| needed.contains(&f.name));
        }
    }

    /// Is this place in the library, where the user can change nothing?
    pub fn in_library(&self, pos: Pos) -> bool {
        self.parts.iter().rposition(|x| x.before < pos.0).is_some_and(|i| self.is_library(i))
    }

    /// Say which file each problem is in, with the lines of that file, and show the line.
    pub fn locate(&self, problems: &mut [Problem]) {
        for p in problems {
            let Some(part) = self.parts.iter().rev().find(|x| x.before < p.pos.0) else { continue };
            p.file = part.name.clone();
            p.pos.0 -= part.before;
            p.source = help::shown(&part.src, p.pos).unwrap_or_default();
            p.add.iter_mut().for_each(|a| a.0.0 -= part.before);
        }
    }
}

/// For a name that is nowhere: which library has it, or has it for other types? With the names that it has.
fn known(name: &str) -> Option<(&'static str, String)> {
    let base = |n: &str| n.rsplit_once('_').filter(|n| Ty::named(n.1).is_some()).map_or(n.to_string(), |n| n.0.to_string());
    // What other languages call it.
    let wanted = match base(name).as_str() {
        "pow" => "power".into(),
        "sqrt" | "isqrt" => "root".into(),
        "minimum" => "min".into(),
        "maximum" => "max".into(),
        "absolute" => "abs".into(),
        "div_ceil" | "ceil_div" => "divide_up".into(),
        "signum" => "sign".into(),
        n => n.to_string(),
    };
    for (library, src) in LIBRARY {
        let has: Vec<String> = parser::parse(src).ok()?.into_iter().map(|f| f.name).filter(|n| base(n) == wanted)
            .map(|n| format!("`{n}`")).collect();
        if !has.is_empty() {
            return Some((library, has.join(", ")));
        }
    }
    None
}

/// A program that is only a text. It can use the library, but no files.
pub fn of_text(src: &str) -> (Found, Files) {
    let mut files = Files::default();
    files.add(Key::Text, String::new(), src.into(), Vec::new());
    (files.read(), files)
}

/// The program that starts with this file.
pub fn of_file(path: &Path) -> (Found, Files) {
    let mut files = Files::default();
    let name = path.display().to_string();
    let src = match fs::read(path).map(String::from_utf8) {
        Ok(Ok(s)) => Ok(s),
        Ok(Err(_)) => Err(format!("{name} is not a text file")),
        Err(e) => Err(format!("cannot read {name}: {e}")),
    };
    let folder = path.parent().unwrap_or(Path::new(""));
    let root = fs::canonicalize(if folder.as_os_str().is_empty() { Path::new(".") } else { folder });
    files.root = root.ok().map(|r| (folder.into(), r));
    let key = fs::canonicalize(path).map_or(Key::Text, Key::File);
    let (src, wrong) = match src { Ok(s) => (s, None), Err(e) => (String::new(), Some(e)) };
    files.add(key, name, src, Vec::new());
    match wrong {
        Some(e) => (Found { problems: vec![problem("AP0130", Pos(1, 1), e, "")], ..Found::default() }, files),
        None => (files.read(), files),
    }
}
