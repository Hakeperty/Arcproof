//! Multiplying and dividing two variables, on ranges small enough to try every input.

#[path = "support/interp.rs"]
#[allow(dead_code)]
mod interp;

use arcproof::check;
use interp::Machine;

fn code(src: &str) -> Option<&'static str> {
    check(src).err().map(|p| p[0].code)
}

#[test]
fn known_answers() {
    let f = |requires: &str, ensures: &str, value: &str| format!("fn f(a: i64, b: i64) -> (r: i64) requires {requires} ensures {ensures} {{ return {value}; }}");
    let small = "0 <= a and a <= 1000 and 0 <= b and b <= 1000";
    for (want, src) in [
        (None, f(small, "r == a * b", "a * b")),
        (None, f(small, "r == b * a and r >= 0 and r <= 1000000", "a * b")),
        (Some("AP0303"), f(small, "r < 1000000", "a * b")),
        (Some("AP0303"), f(small, "r >= a", "a * b")),
        (None, f("1 <= a and a <= 1000 and 1 <= b and b <= 1000", "r >= a and r >= b", "a * b")),
        (None, f("a <= 3000000000 and a >= -3000000000", "r >= 0", "a * a")),
        (Some("AP0301"), f("a <= 3100000000 and a >= 0", "r >= 0", "a * a")),
        (Some("AP0301"), f("true", "true", "a * b")),
        (Some("AP0306"), f("true", "true", "a / b")),
        (Some("AP0306"), f("true", "true", "a % b")),
        (Some("AP0301"), f("b != 0", "true", "a / b")),
        (Some("AP0301"), f("b != 0", "true", "a % b")),
        (None, f("b > 0", "true", "a / b")),
        (None, f("b > 0", "-b < r and r < b", "a % b")),
        (None, f("b > 0 and a >= 0", "r * b <= a", "a / b")),
        // Equal factors, and factors in the same order.
        (None, f("a == b and 0 <= a and a <= 1000000", "r == b * b", "a * a")),
        (None, f("a == b and -1000000 <= a and a <= 1000000", "r == b * b", "a * a")),
        (None, f("0 <= a and a <= b and b <= 1000000", "r <= b * b", "a * a")),
        (Some("AP0303"), f("-1000 <= a and a <= b and b <= 1000", "r <= b * b", "a * a")),
        (None, f("0 <= a and a <= b and 0 < b and b <= 1000000", "0 <= r and r <= 100", "a * 100 / b")),
        (Some("AP0303"), f("0 <= a and a <= b and 0 < b and b <= 1000000", "0 <= r and r < 100", "a * 100 / b")),
    ] {
        let start = std::time::Instant::now();
        assert_eq!(code(&src), want, "{src}");
        println!("{:>6} ms  {src}", start.elapsed().as_millis());
    }
}

/// Every contract here is compared with all inputs, so both a wrong "proven" and a wrong "refused" are found.
#[test]
fn every_input_agrees() {
    let (mut proven, mut wrong, mut unsettled) = (0, 0, 0);
    for value in ["a * b", "a / b", "a % b", "a * b + a", "a * a - b", "(a + b) * (a - b)", "a * b / 3", "a * b % b", "a / b * b", "(a + 1) / b"] {
        for limits in ["-6 <= a and a <= 7 and -5 <= b and b <= 5", "0 <= a and a <= 9 and 1 <= b and b <= 6", "a <= -1 and a >= -8 and b >= 2 and b <= 4"] {
            for says in ["r >= 0", "r <= 20", "r <= a", "r != 5", "r * r >= r", "r >= a * b", "r == a * b", "r - a <= b * b"] {
                let src = format!("fn f(a: i32, b: i32) -> (r: i32) requires {limits} ensures {says} {{ return {value}; }}");
                let mut program = arcproof::parser::parse(&src).unwrap();
                arcproof::types::check(&mut program).unwrap();
                let mut m = Machine::new(&program);
                let mut first = None;
                for a in -10..=10 {
                    for b in -10..=10 {
                        if m.allows(&program[0], &[a, b]) {
                            first = first.or(m.call(&program[0], &[a, b]).err());
                        }
                    }
                }
                match check(&src) {
                    Ok(_) => { proven += 1; assert_eq!(first, None, "{src}") }
                    Err(p) if ["AP0390", "AP0392"].contains(&p[0].code) => { unsettled += 1; println!("not settled: {src}") }
                    Err(p) => {
                        wrong += 1;
                        let get = |n: &str| p[0].values.iter().find(|v| v.0 == n).unwrap().1.parse().unwrap();
                        let inputs = [get("a"), get("b")];
                        assert!(m.allows(&program[0], &inputs), "{src}");
                        assert_eq!(m.call(&program[0], &inputs).err(), Some((p[0].code, p[0].pos)), "{src} {inputs:?}");
                    }
                }
            }
        }
    }
    println!("{proven} proven, {wrong} wrong, {unsettled} not settled");
    assert!(proven > 50 && wrong > 50);
}
