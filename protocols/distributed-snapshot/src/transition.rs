pub fn in_window(expected: u32, sequence: u16) -> bool {
    let sequence = sequence as u32;
    expected > 0 && sequence >= expected && sequence - expected <= 8
}

pub fn records_crossing(recording: bool, closed: bool) -> bool {
    recording && !closed
}
