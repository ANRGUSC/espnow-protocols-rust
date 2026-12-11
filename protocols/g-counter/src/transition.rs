pub const fn merge_word(current: u32, offered: u32) -> u32 {
    if offered > current {
        offered
    } else {
        current
    }
}
