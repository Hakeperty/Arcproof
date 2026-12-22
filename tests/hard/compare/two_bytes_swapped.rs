// taking them in the wrong order. Everything fits, so only the contract can notice.
pub fn joined(high: u8, low: u8) -> u16 { u16::from(low) * 256 + u16::from(high) }
