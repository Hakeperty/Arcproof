// a contract that is "proven" because it is empty. Another proof language accepted this without a word.
pub fn answer(x: u32) -> u32 {
    assert!(100 <= x);
    assert!(x < 100);
    0
}
