const VOTE: u8 = 1;

#[derive(Clone, Copy)]
pub struct Ballot {
    pub origin: u8,
    pub yes: bool,
}

// Keep range checks in the extracted scalar transition.
#[allow(clippy::manual_range_contains)]
pub fn decode(bytes: &[u8]) -> Option<Ballot> {
    if bytes.len() != 3 || bytes[0] != VOTE {
        return None;
    }
    let origin = bytes[1];
    let value = bytes[2];
    if origin < b'A' || origin > b'Z' || value > 1 {
        return None;
    }
    Some(Ballot {
        origin,
        yes: value == 1,
    })
}

pub fn encode(ballot: Ballot) -> [u8; 3] {
    [VOTE, ballot.origin, if ballot.yes { 1 } else { 0 }]
}

pub fn accepts(already: bool) -> bool {
    !already
}

pub fn majority(ones: usize, total: usize) -> bool {
    ones > total / 2
}
