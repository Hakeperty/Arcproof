// a character before '0', such as a space.
pub fn digit(code: u8) -> u8 {
    let v = code - b'0';
    if v > 9 { 10 } else { v }
}
