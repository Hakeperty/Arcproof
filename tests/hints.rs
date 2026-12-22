//! Does what a hint says, and then the program has to be proven. A hint that does not work is worse than none.

use arcproof::ast::Problem;
use arcproof::check;

const TYPES: [&str; 8] = ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64"];

/// What stands between backquotes.
fn quoted(s: &str) -> Vec<&str> {
    s.split('`').skip(1).step_by(2).collect()
}

/// The program with the change that the hint of this problem asks for.
fn done(src: &str, p: &Problem) -> Option<String> {
    let mut lines: Vec<String> = src.lines().map(String::from).collect();
    let at = p.pos.0 as usize - 1;
    let after = |word: &str| p.hint.split(word).nth(1).map(|s| quoted(s)[0].to_string());
    // Put a value in another type: `a as i64` in the place of `a`.
    let cast = |line: &str, to: &str| {
        let from = to.rsplit_once(" as ").unwrap().0;
        let from = from.strip_prefix('(').and_then(|f| f.strip_suffix(')')).filter(|f| !f.contains('(')).unwrap_or(from);
        // Not in `ab`, and not one that has its `as` already.
        let whole = |i: usize| !line[..i].ends_with(|c: char| c.is_alphanumeric()) && !line[i + from.len()..].starts_with(|c: char| c.is_alphanumeric()) && !line[i + from.len()..].starts_with(" as ");
        let i = line.match_indices(from).map(|m| m.0).filter(|i| whole(*i)).last().unwrap_or_else(|| panic!("{from} is not in {line}: {p:?}"));
        format!("{}{to}{}", &line[..i], &line[i + from.len()..])
    };
    if let Some(bad) = after("Check first: when ") {
        lines.insert(at, format!("if {bad} {{ return false; }}"));
    } else if let Some(all) = p.hint.split("It always fits when both sides are ").nth(1) {
        let (a, b) = quoted(&p.text)[0].split_once(" * ").unwrap();
        let test = |x: &str| match all.split_once(" to ") { Some((lo, hi)) => format!("{} <= {x} <= {hi}", lo.trim_start_matches("from ")), None => format!("{x} <= {}", all.trim_start_matches("at most ")) };
        lines.insert(at, format!("if not ({} and {}) {{ return false; }}", test(a), test(b)));
    } else if let Some(to) = after("rite ").filter(|_| ["AP0301", "AP0390", "AP0392"].contains(&p.code)) {
        // Also with "Check `a > 0` first, or write ...".
        let from = quoted(&p.text)[0];
        assert!(lines[at].contains(from), "{p:?}\n{src}");
        lines[at] = lines[at].replacen(from, &to, 1);
    } else if let Some(good) = after("Check ") {
        lines.insert(at, format!("if not ({good}) {{ return false; }}"));
    } else if p.hint.starts_with("remove `as ") {
        lines[at] = lines[at].replacen(&format!(" {}", quoted(&p.hint)[0]), "", 1);
    } else if p.code == "AP0103" {
        let all = quoted(&p.hint);
        let both = p.hint.contains("both always fit");
        // The right one first, so that the left one is not found in it.
        for to in all.iter().take(if both { 2 } else { 1 }).rev() {
            let line = lines[at].clone();
            lines[at] = if both && to == &all[0] {
                let from = to.rsplit_once(" as ").unwrap().0;
                line.replacen(from, to, 1)
            } else {
                cast(&line, to)
            };
        }
    } else {
        return None;
    }
    Some(lines.join("\n"))
}

/// Follow every hint until it is proven.
fn follow(first: &str) -> u32 {
    let mut src = first.to_string();
    for n in 0..8 {
        let p = match check(&src) {
            Ok(_) => return n,
            Err(p) => p,
        };
        src = done(&src, &p[0]).unwrap_or_else(|| panic!("nothing to do: {p:?}\n{src}"));
    }
    panic!("the hints lead nowhere\n{first}\n{src}\n{:?}", check(&src))
}

fn program(params: &str, lines: &str) -> String {
    format!("fn f({params}) -> (r: bool)\n{{\n{lines}\nreturn true;\n}}")
}

#[test]
fn a_calculation_that_does_not_fit_can_be_put_right() {
    let mut hints = 0;
    for ty in TYPES {
        let signed = ty.starts_with('i');
        let mut all = vec!["a + b", "a - b", "a * b", "a + 1", "1 + a", "a - 1", "a - 7", "a * 3", "3 * a", "(a + 1) * b", "a - b - c", "a + b + c", "a * (b - 1)", "-a", "a * 2 + 1", "a + b * 2", "a / 3 + b", "a - (b + c)"];
        if signed {
            all.extend(["a + -5", "a - -5", "a * -1", "a * -3", "a / -1", "a % -1", "-(a + b)", "-a - b"]);
        }
        for e in all {
            // There is nothing to write for this one but another type.
            if e == "-a" && ty == "u64" {
                continue;
            }
            let src = program(&format!("a: {ty}, b: {ty}, c: {ty}"), &format!("let x = {e};"));
            hints += follow(&src);
        }
        if signed {
            hints += follow(&program(&format!("a: {ty}, b: {ty}"), "if b == 0 { return false; }\nlet x = a / b;"));
            hints += follow(&program(&format!("a: {ty}, b: {ty}"), "if b == 0 { return false; }\nlet x = a % b;"));
        }
    }
    assert!(hints > 200, "{hints}");
}

#[test]
fn numbers_of_two_types_can_be_put_together() {
    for x in TYPES {
        for y in TYPES {
            if x == y {
                continue;
            }
            for lines in ["let x = a < b;", "let x = a == b;", "let x = a - a + b;", "let mut c = a;\nc = b;", &format!("let c: {x} = b;"), &format!("let c = b as {x};"), &format!("let mut c = a;\nc = c as {y};"), "let x = if a > 3 { a } else { b };"] {
                follow(&program(&format!("a: {x}, b: {y}"), lines));
            }
        }
    }
}

/// Everything between backquotes in the hint for the wrong program is in the right one, and that is proven.
#[test]
fn what_stands_between_backquotes_can_be_written() {
    for (wrong, right) in [
        ("fn f(n: u32) -> (r: u32) { return n - 1; }", "fn f(n: u32) -> (r: i64) { if n > 0 { return 1; } return n as i64 - 1; }"),
        ("fn f(a: i32) -> (r: i32) { let res = a; let res = a / 2; return res; }", "fn f(a: i32) -> (r: i32) { let mut res = a; res = a / 2; return res; }"),
        ("fn f(a: i32) -> (r: i32) { let mut res = a; let res = a / 2; return res; }", "fn f(a: i32) -> (r: i32) { let mut res = a; res = a / 2; return res; }"),
        ("fn f(a: i32) -> (r: i32) { let res = a; res = a / 2; return res; }", "fn f(a: i32) -> (r: i32) { let mut res = a; res = a / 2; return res; }"),
        ("fn f(a: i32) -> (r: i32) { b = a; return a; }", "fn f(a: i32) -> (r: i32) { let mut b = a; return a; }"),
        ("fn f(a: i32) -> (r: i32) ensures r == a { r = a; return r; }", "fn f(a: i32) -> (r: i32) ensures r == a { if a == 0 { return 0; } let mut r = 0; r = a; return r; }"),
        ("fn f(a: bool) -> (r: i32) { return a; }", "fn f(a: bool) -> (r: i32) { return if a { 1 } else { 0 }; }"),
        ("fn f(a: i32) -> (r: bool) { return a; }", "fn f(a: i32) -> (r: bool) { return a != 0; }"),
        ("fn f(a: bool, b: bool) -> (r: bool) { return a implies b; }", "fn f(a: bool, b: bool) -> (r: bool) { return not a or b; }"),
        ("fn f(n: u8) -> (r: u8) { let mut k = 0u8; while k < n { k += 1; } return k; }", "fn f(n: u8) -> (r: u8) { let mut k = 0u8; while k < n decreases n - k { k += 1; } return k; }"),
        ("fn f(a: i32) -> (r: i32) { let mut x = a / 2; x++; return x; }", "fn f(a: i32) -> (r: i32) { let mut x = a / 2; x += 1; return x; }"),
        ("fn f(a: i32) -> (r: i32) { let mut x = a / 2; x--; return x; }", "fn f(a: i32) -> (r: i32) { let mut x = a / 2; x -= 1; return x; }"),
        ("fn main() { 3 + 4; }", "fn main() { print(3 + 4); }"),
    ] {
        let p = check(wrong).expect_err(wrong);
        let mut all: Vec<String> = quoted(&p[0].hint).iter().map(|s| s.replace("...", "0")).collect();
        // Not the names of things.
        all.retain(|q| q.len() > 1);
        assert!(!all.is_empty(), "{p:?}");
        for q in &all {
            assert!(right.contains(q.as_str()), "{q}: {p:?}\n{right}");
        }
        check(right).unwrap_or_else(|p| panic!("{p:?}\n{right}"));
    }
}

/// The function that is offered for products really helps.
#[test]
fn one_step_at_a_time_settles_a_product() {
    let fits = |with: &str, calls: &str| format!("{with} fn fits(w1: u32, w2: u32, a: u32) -> (ok: bool) requires 0 < w1 <= w2 ensures ok {{ let h = a / w2; {calls} return h <= a / w1; }}");
    let p = check(&fits("", "")).unwrap_err();
    assert_eq!(p[0].code, "AP0392");
    let all = quoted(&p[0].hint);
    check(&fits(all[0], all[1])).unwrap();
}

/// Text that a message shows is read back as the same tree: with fewer parentheses it would be another calculation.
#[test]
fn an_expression_is_shown_as_it_can_be_read() {
    let (mut n, mut tried) = (7u64, 0);
    let mut roll = move |to: u64| {
        n = n.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (n >> 33) % to
    };
    fn write(depth: u32, roll: &mut impl FnMut(u64) -> u64) -> String {
        if depth == 0 {
            return ["a", "7", "-7", "true", "f(a, 1)", "f()"][roll(6) as usize].into();
        }
        let mut part = || write(depth - 1, roll);
        let (a, b, c) = (part(), part(), part());
        match roll(9) {
            0 => format!("-({a})"),
            1 => format!("(not ({a}))"),
            2 => format!("(({a}) as u8)"),
            3 => format!("if {a} {{ {b} }} else {{ {c} }}"),
            _ => format!("({a}) {} ({b})", ["+", "-", "*", "/", "%", "==", "<", ">=", "and", "or", "implies"][roll(11) as usize]),
        }
    }
    /// Without places, and without the types that are only filled in later.
    fn shape(e: &arcproof::ast::Expr) -> String {
        let s = format!("{e:?}");
        let mut out = String::new();
        let mut rest = s.as_str();
        while let Some(i) = rest.find("pos: Pos(") {
            out += &rest[..i];
            rest = &rest[i..];
            rest = &rest[rest.find(')').unwrap() + 1..];
        }
        out + rest
    }
    for _ in 0..20_000 {
        let text = write(1 + roll(4) as u32, &mut roll);
        let read = |t: &str| {
            let p = arcproof::parser::parse(&format!("fn g(a: i32) -> (r: i32) ensures {t} {{ return 1; }}")).unwrap_or_else(|p| panic!("{p:?}\n{t}"));
            p[0].ensures[0].clone()
        };
        let e = read(&text);
        let shown = e.to_string();
        assert_eq!(shape(&read(&shown)), shape(&e), "{text}\n{shown}");
        // Every pair of parentheses is needed: without it the tree is another one, or there is none.
        for (i, _) in shown.match_indices('(').filter(|(i, _)| !shown[..*i].ends_with('f')) {
            let mut open = 0;
            let end = i + shown[i..].find(|c| { open += (c == '(') as i32 - (c == ')') as i32; open == 0 }).unwrap();
            let less = format!("{}{}{}", &shown[..i], &shown[i + 1..end], &shown[end + 1..]);
            if let Ok(p) = arcproof::parser::parse(&format!("fn g(a: i32) -> (r: i32) ensures {less} {{ return 1; }}")) {
                assert_ne!(shape(&p[0].ensures[0]), shape(&e), "{shown} does not need all of its parentheses");
            }
        }
        tried += 1;
    }
    assert_eq!(tried, 20_000);
}
