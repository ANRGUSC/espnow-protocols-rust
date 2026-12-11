const RREQ: u8 = 1;
const RREP: u8 = 2;
const MAX_HOPS: u8 = 25;
pub const SEEN_CAPACITY: usize = 32;

#[derive(Clone, Copy)]
pub struct RequestKey {
    pub origin: u8,
    pub dest: u8,
    pub seq: u16,
    pub id: u16,
}

#[derive(Clone, Copy)]
pub struct Request {
    pub key: RequestKey,
    pub hops: u8,
}

#[derive(Clone, Copy)]
pub struct Reply {
    pub dest: u8,
    pub seq: u16,
    pub origin: u8,
    pub hops: u8,
}

#[derive(Clone, Copy)]
pub struct Rank {
    pub seq: u16,
    pub hops: u8,
}

// Keep range checks in the extracted scalar transition.
#[allow(clippy::manual_range_contains)]
fn valid_id(id: u8) -> bool {
    id >= b'A' && id <= b'Z'
}

pub fn decode_request(bytes: &[u8]) -> Option<Request> {
    if bytes.len() != 8 || bytes[0] != RREQ {
        return None;
    }
    let origin = bytes[1];
    let dest = bytes[2];
    if !valid_id(origin) || !valid_id(dest) {
        return None;
    }
    Some(Request {
        key: RequestKey {
            origin,
            dest,
            seq: u16::from_le_bytes([bytes[3], bytes[4]]),
            id: u16::from_le_bytes([bytes[5], bytes[6]]),
        },
        hops: bytes[7],
    })
}

pub fn encode_request(request: Request) -> [u8; 8] {
    let [seq_lo, seq_hi] = request.key.seq.to_le_bytes();
    let [id_lo, id_hi] = request.key.id.to_le_bytes();
    [
        RREQ,
        request.key.origin,
        request.key.dest,
        seq_lo,
        seq_hi,
        id_lo,
        id_hi,
        request.hops,
    ]
}

pub fn decode_reply(bytes: &[u8]) -> Option<Reply> {
    if bytes.len() != 6 || bytes[0] != RREP {
        return None;
    }
    let dest = bytes[1];
    let origin = bytes[4];
    if !valid_id(dest) || !valid_id(origin) {
        return None;
    }
    Some(Reply {
        dest,
        seq: u16::from_le_bytes([bytes[2], bytes[3]]),
        origin,
        hops: bytes[5],
    })
}

pub fn encode_reply(reply: Reply) -> [u8; 6] {
    let [seq_lo, seq_hi] = reply.seq.to_le_bytes();
    [RREP, reply.dest, seq_lo, seq_hi, reply.origin, reply.hops]
}

pub fn same_request(left: RequestKey, right: RequestKey) -> bool {
    left.origin == right.origin
        && left.dest == right.dest
        && left.seq == right.seq
        && left.id == right.id
}

pub fn next_seen_slot(index: usize) -> usize {
    if index < SEEN_CAPACITY - 1 {
        index + 1
    } else {
        0
    }
}

pub fn next_request_id(id: u16) -> Option<u16> {
    if id < u16::MAX {
        Some(id + 1)
    } else {
        None
    }
}

pub fn permits_route(node: u8, dest: u8, old: Option<Rank>, offered: Rank) -> bool {
    if node == dest {
        return false;
    }
    match old {
        Some(old) => offered.seq > old.seq || (offered.seq == old.seq && offered.hops < old.hops),
        None => true,
    }
}

pub fn can_forward(hops: u8) -> bool {
    hops < MAX_HOPS
}

pub fn request_hops(node: u8, origin: u8, dest: u8, hops: u8) -> Option<u8> {
    if origin == node || origin == dest || !can_forward(hops) {
        return None;
    }
    Some(hops + 1)
}

pub fn reply_hops(node: u8, origin: u8, dest: u8, hops: u8) -> Option<u8> {
    if dest == node || dest == origin || !can_forward(hops) {
        return None;
    }
    Some(hops + 1)
}
