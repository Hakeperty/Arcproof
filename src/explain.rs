//! `arcproof explain AP0303`: what an error means, with a program that has it and the same program put right.

pub struct Page {
    pub code: &'static str,
    pub text: &'static str,
    pub wrong: &'static str,
    pub right: &'static str,
}

const fn page(code: &'static str, text: &'static str, wrong: &'static str, right: &'static str) -> Page {
    Page { code, text, wrong, right }
}

/// Codes without an example here are in OTHER.
pub const PAGES: &[Page] = &[
    page("AP0001", "The text does not follow the grammar of ArcProof. The message says what was expected at that place.",
        "fn f(a: i32) -> (r: i32) { return a }", "fn f(a: i32) -> (r: i32) { return a; }"),
    page("AP0101", "This name was never made, or only inside a block that has ended. The name of the result can be used in `ensures`, but not in the body. A function of another file or of the library needs a `use` at the top of this file.",
        "fn f(a: i32) -> (r: i32) { return b; }", "fn f(a: i32) -> (r: i32) { return a; }"),
    page("AP0102", "A name that can be seen here cannot be made again, and inputs count too, so that a name never means two things. After the block it was made in has ended, a name is free again. To change a value, make it with `let mut`. Functions have one name in the whole program, whatever file or library they are in.",
        "fn f(a: i32) -> (r: i32) { let b = 1; let b = 2; return b; }", "fn f(a: i32) -> (r: i32) { let mut b = 1; b = 2; return b; }"),
    page("AP0103", "A value has another type than its place needs. Types never change by themselves; `as` changes them, and has to be proven to keep the value.",
        "fn f(a: u8) -> (r: i32) { return a; }", "fn f(a: u8) -> (r: i32) { return a as i32; }"),
    page("AP0104", "Only a name made with `let mut` can be changed. Inputs cannot, so that a contract always talks about what was given.",
        "fn f(a: i32) -> (r: i32) { a = 1; return a; }", "fn f(a: i32) -> (r: i32) { let mut b = a; b = 1; return b; }"),
    page("AP0105", "A number written in the program is outside the range of its type.",
        "fn f() -> (r: u8) { return 256; }", "fn f() -> (r: u16) { return 256; }"),
    page("AP0106", "There is a way to the end of the function without a `return`. The example shows inputs that go there.",
        "fn f(a: i32) -> (r: i32) { if a > 0 { return 1; } }", "fn f(a: i32) -> (r: i32) { if a > 0 { return 1; } return 0; }"),
    page("AP0107", "Every way to this line has already returned, so it never runs. It is often a sign of a mistake above it.",
        "fn f() -> (r: i32) { return 1; return 2; }", "fn f() -> (r: i32) { return 1; }"),
    page("AP0108", "A call gives more or fewer inputs than the function takes.",
        "fn g(a: i32) -> (r: i32) { return a; } fn f() -> (r: i32) { return g(); }",
        "fn g(a: i32) -> (r: i32) { return a; } fn f() -> (r: i32) { return g(1); }"),
    page("AP0109", "A program starts at `main`. It can take inputs and require something of them, but it returns nothing, so it prints its results. Every other function returns something.",
        "fn main(a: i32) -> (r: i32) { return a; }", "fn main(a: i32) { print(a); }"),
    page("AP0110", "Only `main` can print, so that a function does nothing but calculate its result.",
        "fn f() -> (r: i32) { print(1); return 1; }", "fn f() -> (r: i32) { return 1; } fn main() { print(f()); }"),
    page("AP0111", "A loop needs `decreases`: a number that gets smaller in every pass and never goes below 0. That proves that the loop ends.",
        "fn f(n: u8) -> (r: u8) ensures r == n { let mut k: u8 = 0; while k < n invariant k <= n { k = k + 1; } return k; }",
        "fn f(n: u8) -> (r: u8) ensures r == n { let mut k: u8 = 0; while k < n invariant k <= n decreases n - k { k = k + 1; } return k; }"),
    page("AP0130", "A file that a `use` names cannot be read: it is not there, is not a text, or may not be opened. The path starts at the folder of the file that says `use`. The same error is there when the main file cannot be read.",
        "use \"no_such_file.arcp\"; fn main() { print(1); }", "use math; fn main() { print(max_i64(1, 2)); }"),
    page("AP0131", "The path in a `use` has another form than it needs. It ends in `.arcp`, has `/` between folders, starts at the folder of the file that says it, and stays in the folder of the main file. A link that leads out of there is refused too.",
        "use \"../../secret.arcp\"; fn main() { print(1); }", "use math; fn main() { print(max_i64(1, 2)); }"),
    page("AP0132", "The compiler has no library with this name. `use math;` without quotes is for what comes with ArcProof, and `use \"math.arcp\";` with quotes is for a file of your own.",
        "use maths; fn main() { print(max_i64(1, 2)); }", "use math; fn main() { print(max_i64(1, 2)); }"),
    page("AP0112", "An array has 1 to 1073741824 elements, which are numbers or `bool`. `[i32]`, without a length, is only for inputs: everything else says how long it is, as in `[i32; a.len]`.",
        "fn f(a: [i32]) -> (r: [i32]) { return a; }", "fn f(a: [i32]) -> (r: [i32; a.len]) { return a; }"),
    page("AP0113", "A constant is made of numbers and of constants above it, so that it is known before the program runs.",
        "const N = 1 / 0; fn f() -> (r: i32) { return N; }", "const M = 4; const N = M + 1; fn f() -> (r: i32) { return N; }"),
    page("AP0202", "A contract cannot divide by a variable, because there is no place in it to prove that it is not zero. Say it with a multiplication.",
        "fn f(a: i32, b: i32) -> (r: i32) requires b > 0 and a >= 0 ensures r == a / b { return a / b; }",
        "fn f(a: i32, b: i32) -> (r: i32) requires b > 0 and a >= 0 ensures r * b <= a and a < r * b + b { return a / b; }"),
    page("AP0203", "This divides by a number that is always zero.",
        "fn f(a: i32) -> (r: i32) { return a / 0; }", "fn f(a: i32) -> (r: i32) { return a / 2; }"),
    page("AP0204", "This version has no recursion. A function cannot call itself, also not through another function.",
        "fn f(a: i32) -> (r: i32) { return f(a); }", "fn g(a: i32) -> (r: i32) { return a; } fn f(a: i32) -> (r: i32) { return g(a); }"),
    page("AP0205", "Something that is only for contracts stands in the body, or the other way round. Contracts have `implies` and no `as`. They can call only one-line functions, because of those the contract says everything: `fn f(a: i32) -> (r: i32) = a / 2;`.",
        "fn f(a: i32, b: i64) -> (r: i32) ensures r == a as i64 { return a; }", "fn f(a: i32, b: i64) -> (r: i32) ensures r == a { return a; }"),
    page("AP0206", "In a `forall` its names can be compared, added, subtracted, multiplied or divided by a fixed number, and used as an index. One index has at most one of them in it. There is no `forall` in a `forall`: use two names.",
        "fn f(a: [i32; 9]) -> (r: i32) requires forall i in 0..9: forall j in i..9: a[i] <= a[j] ensures r <= a[8] { return a[0]; }",
        "fn f(a: [i32; 9]) -> (r: i32) requires forall i in 0..9, j in i..9: a[i] <= a[j] ensures r <= a[8] { return a[0]; }"),
    page("AP0301", "There is an input for which this calculation does not fit its type. Many languages would go on with a wrong number here.",
        "fn f(a: i32) -> (r: i32) { return a + 1; }", "fn f(a: i32) -> (r: i32) requires a < 1000 { return a + 1; }"),
    page("AP0302", "The function that is called wants something of its inputs that is not certain here.",
        "fn g(a: i32) -> (r: i32) requires a > 0 { return a; } fn f(a: i32) -> (r: i32) { return g(a); }",
        "fn g(a: i32) -> (r: i32) requires a > 0 { return a; } fn f(a: i32) -> (r: i32) { if a > 0 { return g(a); } return 0; }"),
    page("AP0303", "There is an input for which the function does not keep its promise. Either the code is wrong or the promise is: look at the values and decide which.",
        "fn f(a: i32, b: i32) -> (r: i32) ensures r >= a and r >= b { return a; }",
        "fn f(a: i32, b: i32) -> (r: i32) ensures r >= a and r >= b { if a > b { return a; } return b; }"),
    page("AP0304", "No input can meet all the `requires`, so everything about this function would be true and mean nothing.",
        "fn f(a: i32) -> (r: i32) requires a > 5 and a < 3 { return a; }", "fn f(a: i32) -> (r: i32) requires a > 3 and a < 5 { return a; }"),
    page("AP0305", "`as` changes the type and has to keep the value. There is an input whose value does not fit the new type.",
        "fn f(a: i32) -> (r: u8) { return a as u8; }", "fn f(a: i32) -> (r: u8) requires 0 <= a and a <= 255 { return a as u8; }"),
    page("AP0306", "There is an input for which this divides by zero.",
        "fn f(a: u32, b: u32) -> (r: u32) { return a / b; }", "fn f(a: u32, b: u32) -> (r: u32) { if b == 0 { return 0; } return a / b; }"),
    page("AP0307", "`invariant` is what stays true after every pass. Here one pass can make it false. Either the body is wrong, or the invariant is.",
        "fn f(n: u8) -> (r: u8) ensures r == n { let mut k: u8 = 0; while k < n invariant k <= n decreases n - k { if k < 200 { k = k + 2; } else { k = k + 1; } } return k; }",
        "fn f(n: u8) -> (r: u8) ensures r == n { let mut k: u8 = 0; while k < n invariant k <= n decreases n - k { k = k + 1; } return k; }"),
    page("AP0308", "`decreases` counts down to the end of the loop, so it has to be 0 or more while the loop still runs.",
        "fn f(n: u8) -> (r: u8) ensures r == n { let mut k: u8 = 0; while k < n invariant k <= n decreases 5 - k { k = k + 1; } return k; }",
        "fn f(n: u8) -> (r: u8) ensures r == n { let mut k: u8 = 0; while k < n invariant k <= n decreases n - k { k = k + 1; } return k; }"),
    page("AP0309", "`decreases` has to get smaller in every pass. Otherwise the loop may never end.",
        "fn f(n: u8) -> (r: u8) ensures r == n { let mut k: u8 = 0; while k < n invariant k <= n decreases n { k = k + 1; } return k; }",
        "fn f(n: u8) -> (r: u8) ensures r == n { let mut k: u8 = 0; while k < n invariant k <= n decreases n - k { k = k + 1; } return k; }"),
    page("AP0310", "`invariant` also has to be true before the first pass. Here it may not be.",
        "fn f(n: u8) -> (r: u8) ensures r == n { let mut k: u8 = 0; while k < n invariant 1 <= k and k <= n decreases n - k { k = k + 1; } return k; }",
        "fn f(n: u8) -> (r: u8) ensures r == n { let mut k: u8 = 0; while k < n invariant k <= n decreases n - k { k = k + 1; } return k; }"),
    page("AP0311", "There is an input for which this index is below 0 or not below the length. The last element of `a` is `a[a.len - 1]`, and an array of any length can also have none. In a contract the places have to be inside too.",
        "fn f(a: [i32]) -> (r: i32) { return a[0]; }", "fn f(a: [i32]) -> (r: i32) requires a.len > 0 { return a[0]; }"),
    page("AP0392", "This multiplies or divides two variables, and neither a proof nor a real example was found. It is often enough to prove one step at a time in a function of its own: what its `ensures` says is known after the call, whatever the function gives back. Tighter limits in `requires` help too, and so does an `if` that treats a hard case apart.",
        "fn fewer(total: u8, few: u8, more: u8) -> (ok: bool) requires 0 < few and few <= more ensures ok { let part = total / more; return part <= total / few; }",
        "fn grows(a: u8, b: u8, c: u8) -> (ok: bool) requires a <= b ensures a * c <= b * c { return true; } fn fewer(total: u8, few: u8, more: u8) -> (ok: bool) requires 0 < few and few <= more ensures ok { let part = total / more; let step = grows(few, more, part); return part <= total / few; }"),
];

/// Remarks on programs that are proven: both programs are, and only the first gets the remark.
pub const REMARKS: &[Page] = &[
    page("AP0401", "This is a remark, not an error. The condition in front of `implies` is never true, so this `ensures` says nothing. Often the condition is wrong.",
        "fn f(a: i32) -> (r: i32) requires a > 0 ensures a < 0 implies r == 0 ensures r <= a { return 0; }",
        "fn f(a: i32) -> (r: i32) requires a >= 0 ensures a == 0 implies r == 0 ensures r <= a { return 0; }"),
    page("AP0402", "This is a remark, not an error. The condition always comes out the same here, so one side never runs. Often the condition is wrong.",
        "fn f(a: u8) -> (r: u8) ensures r <= a { if a > 255 { return 255; } return a; }",
        "fn f(a: u8) -> (r: u8) ensures r <= a { if a > 254 { return 254; } return a; }"),
    page("AP0403", "This is a remark, not an error. A caller knows only what the `ensures` says, and it says nothing about this result. So it is also not proven that the function does what you want.",
        "fn half(a: i32) -> (r: i32) { return a / 2; }", "fn half(a: i32) -> (r: i32) = a / 2;"),
    page("AP0404", "This is a remark, not an error. A function that starts with `let mut r = a;` and returns `r` can change the array in its place, so that `x = f(x)` copies nothing. That is not possible when `a` is used after that line, because then both arrays are needed. In a loop, and with a large array, the copies can take most of the time.",
        "fn f(a: [i32]) -> (r: [i32; a.len]) requires a.len > 1 ensures r[1] == a[0] { let mut r = a; r[1] = a[0]; return r; }",
        "fn f(a: [i32]) -> (r: [i32; a.len]) requires a.len > 1 ensures r[1] == a[0] { let mut r = a; r[1] = r[0]; return r; }"),
];

pub const OTHER: &[(&str, &str)] = &[
    ("AP0002", "The file is larger than 1 MB, or has more than 100 parts inside each other. Give parts a name with `let`, or make more functions. It is also said of a contract that calls one-line functions which call others, more than 1000 in all: write one of them with a body between `{` and `}`."),
    ("AP0390", "The proof took more work than the limit allows, so nothing is known. Split the function, and give each part a contract: a caller only looks at the contract, which makes every proof small."),
    ("AP0393", "This depends on a `forall`, and neither a proof nor a real example was found. It can help to say what matters about one certain place, as in `a[k] == 0`, next to the `forall`, or to put a part of the function in one of its own. That an array is in order is best said for every pair, `forall i in 0..a.len, j in i..a.len: a[i] <= a[j]`, and not only for neighbours."),
    ("AP0391", "The checker refused what the prover found. That is a mistake in ArcProof, not in your program. Please report it with the file."),
];

pub fn explain(code: &str) -> Option<String> {
    if let Some((c, text)) = OTHER.iter().find(|p| p.0.eq_ignore_ascii_case(code)) {
        return Some(format!("{c}\n\n{text}\n"));
    }
    let p = PAGES.iter().chain(REMARKS).find(|p| p.code.eq_ignore_ascii_case(code))?;
    Some(format!("{}\n\n{}\n\nWrong:\n\n  {}\n\nRight:\n\n  {}\n", p.code, p.text, p.wrong.replace("} fn", "}\n  fn").replace("; fn", ";\n  fn"), p.right.replace("} fn", "}\n  fn").replace("; fn", ";\n  fn")))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_examples_do_what_the_page_says() {
        for p in PAGES {
            assert_eq!(crate::check(p.wrong).err().map(|e| e[0].code), Some(p.code), "{}", p.wrong);
            assert!(crate::check(p.right).is_ok(), "{}", p.right);
        }
        for p in REMARKS {
            let codes = |src: &str| crate::remarks(&crate::check(src).unwrap()).iter().map(|r| r.code).collect::<Vec<_>>();
            assert_eq!(codes(p.wrong), [p.code], "{}", p.wrong);
            assert!(codes(p.right).is_empty(), "{}", p.right);
        }
    }

    #[test]
    fn every_code_in_the_definition_has_a_page() {
        for line in include_str!("../SPEC.md").lines().filter(|l| l.starts_with("| AP")) {
            assert!(explain(&line[2..8]).is_some(), "{line}");
        }
    }
}
