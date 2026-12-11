const CANDIDATE: u8 = 1;

#[derive(Clone, Copy)]
pub struct Candidate {
    pub origin: u8,
    pub priority: u8,
}

// Keep range checks in the extracted scalar transition.
#[allow(clippy::manual_range_contains)]
pub fn decode(bytes: &[u8]) -> Option<Candidate> {
    if bytes.len() != 3 || bytes[0] != CANDIDATE {
        return None;
    }
    let origin = bytes[1];
    let priority = bytes[2];
    if origin < b'A' || origin > b'Z' || priority < 1 || priority > 100 {
        return None;
    }
    Some(Candidate { origin, priority })
}

pub fn encode(candidate: Candidate) -> [u8; 3] {
    [CANDIDATE, candidate.origin, candidate.priority]
}

pub fn promotes(best: Candidate, incoming: Candidate) -> bool {
    incoming.priority > best.priority
        || (incoming.priority == best.priority && incoming.origin > best.origin)
}

pub fn decide(seen: bool, best: Candidate, incoming: Candidate) -> Option<bool> {
    if seen {
        None
    } else {
        Some(promotes(best, incoming))
    }
}
