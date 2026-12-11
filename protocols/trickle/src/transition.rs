pub const fn permits(c: u16, k: u16) -> bool {
    if k == 0 {
        true
    } else {
        c < k
    }
}
