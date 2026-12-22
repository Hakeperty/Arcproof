// thinking that only the quotient can go wrong.
pub fn rest(a: i64, b: i64) -> i64 {
    assert!(b != 0);
    a % b
}
