pub const MAX_RANK: u16 = 60_000;

pub fn decreasing(sender: u16, receiver: u16) -> bool {
    receiver < sender && sender <= MAX_RANK
}
