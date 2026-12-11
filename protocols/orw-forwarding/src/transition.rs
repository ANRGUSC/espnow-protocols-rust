/// Frozen ranks strictly decrease along each transfer admitted for forwarding.
pub fn forward_eligible(previous_rank: u16, rank: u16) -> bool {
    rank < previous_rank
}
