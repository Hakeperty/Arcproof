//! Programs people would really write. The ones in `everyday` stay proven in every later version. The ones in `refused` each
//! hold one realistic mistake and stay refused with the same code.

use std::fs;
use std::path::Path;

#[test]
fn everyday_programs_stay_proven() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/everyday");
    let mut count = 0;
    for file in fs::read_dir(dir).unwrap() {
        let file = file.unwrap().path();
        let found = arcproof::check(&fs::read_to_string(&file).unwrap());
        assert!(found.is_ok(), "{}: {:?}", file.display(), found.err().map(|p| (p[0].code, p[0].text.clone())));
        count += 1;
    }
    assert!(count >= 11);
}

#[test]
fn mistakes_stay_refused() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/refused");
    for (name, code) in [
        ("leap_bug", "AP0303"), ("middle_bug", "AP0301"), ("split_bug", "AP0303"), ("withdraw_bug", "AP0303"),
    ] {
        let found = arcproof::check(&fs::read_to_string(dir.join(name).with_extension("arcp")).unwrap());
        assert_eq!(found.err().map(|p| p[0].code), Some(code), "{name}");
    }
}

#[test]
fn a_loose_contract_is_shown() {
    use arcproof::{check, promises, Promise};
    // The contract forgets to say that the answer is one of the two.
    let loose = check("fn larger(a: i32, b: i32) -> (r: i32) ensures r >= a and r >= b { return 2147483647; }").unwrap();
    let [(_, Promise::More { inputs, answers })] = &promises(&loose)[..] else { panic!("the contract is loose") };
    let [a, b, x, y] = [&inputs[0].1, &inputs[1].1, &answers[0], &answers[1]].map(|n| n.parse::<i64>().unwrap());
    assert!(x != y && [x, y].iter().all(|r| *r >= a && *r >= b));

    let tight = check("fn larger(a: i32, b: i32) -> (r: i32) ensures r >= a and r >= b and (r == a or r == b) { if a > b { return a; } return b; }").unwrap();
    assert_eq!(promises(&tight), [("larger".to_string(), Promise::One)]);
}
