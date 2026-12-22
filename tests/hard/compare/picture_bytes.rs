// a limit that is one step too generous. 32768 times 32768 times 4 is exactly 2^32.
pub fn bytes(width: u32, height: u32) -> u32 {
    if width > 32768 || height > 32768 { return 0; }
    width * height * 4
}
