// -1 passes the check and becomes 4294967295.
pub fn to_copy(wanted: i32, room: i32) -> u32 {
    if wanted > room { return room as u32; }
    wanted as u32
}
