//! Deterministic common-rate selection used by the forwarding transition.

pub const NODES: usize = 26;

pub fn link_score(local: u8, advertised: u8, penalty: u8, etx: u16, rate: u8) -> i64 {
    (100 * (local as i64 - advertised as i64) - penalty as i64 * etx as i64) * rate as i64
}

pub fn improves(highest: i64, challenger: i64) -> bool {
    challenger > highest
}

pub fn maximum_positive(scores: &[Option<i64>; NODES]) -> Option<u8> {
    let mut best = None;
    let mut highest = 0;
    let mut index = 0;
    while index < NODES {
        if let Some(score) = scores[index] {
            if improves(highest, score) {
                best = Some(index as u8);
                highest = score;
            }
        }
        index += 1;
    }
    best
}
