//! Selection over already validated and fresh neighbor ranks.

pub const MAX_RANK: u16 = 60_000;
pub const NODES: usize = 26;

pub fn path_rank(advertised: u16, link: u16) -> Option<u16> {
    let total = advertised as u32 + link as u32;
    if link == 0 || total > MAX_RANK as u32 {
        None
    } else {
        Some(total as u16)
    }
}

pub fn decreasing(sender: u16, receiver: u16) -> bool {
    receiver < sender && sender <= MAX_RANK
}

pub fn select(costs: &[Option<u16>; NODES], incumbent: Option<u8>, margin: u16) -> Option<u8> {
    let mut best = None;
    let mut minimum = u16::MAX;
    let mut index = 0;
    while index < NODES {
        if let Some(cost) = costs[index] {
            if best.is_none() || cost < minimum {
                best = Some(index as u8);
                minimum = cost;
            }
        }
        index += 1;
    }
    if let Some(current) = incumbent {
        if (current as usize) < NODES {
            if let Some(cost) = costs[current as usize] {
                if (cost as u32) < minimum as u32 + margin as u32 {
                    return Some(current);
                }
            }
        }
    }
    best
}
