pub const UPDATE: u8 = 2;
pub const HEADER: usize = 6;
pub const MAX_VALUE_LEN: usize = 32;
pub const MAX_FRAME_LEN: usize = 38;

pub struct Snapshot<'a> {
    pub origin: u8,
    pub version: u32,
    pub value: &'a [u8],
}

/// The complete decision for an accepted update. Dropping a frame leaves the
/// current snapshot and outgoing requests unchanged.
pub struct Accepted<'a> {
    pub snapshot: Snapshot<'a>,
    pub broadcast: &'a [u8],
}

pub fn header(origin: u8, version: u32) -> [u8; HEADER] {
    let [a, b, c, d] = version.to_le_bytes();
    [UPDATE, origin, a, b, c, d]
}

#[allow(clippy::manual_range_contains, reason = "Keep the checks explicit for Aeneas extraction")]
pub fn decode(bytes: &[u8]) -> Option<Snapshot<'_>> {
    if bytes.len() < HEADER || bytes.len() > MAX_FRAME_LEN {
        return None;
    }
    let origin = bytes[1];
    if bytes[0] != UPDATE || origin < b'A' || origin > b'Z' {
        return None;
    }
    Some(Snapshot {
        origin,
        version: u32::from_le_bytes([bytes[2], bytes[3], bytes[4], bytes[5]]),
        value: &bytes[HEADER..],
    })
}

pub fn is_newer(current: Option<u32>, incoming: u32) -> bool {
    match current {
        Some(version) => version < incoming,
        None => true,
    }
}

/// Decide the next snapshot and the single broadcast request directly from
/// the bytes received by the runtime. The accepted frame is already canonical.
#[allow(clippy::question_mark, reason = "Keep the option match explicit for Aeneas extraction")]
pub fn handle_frame(current: Option<u32>, bytes: &[u8]) -> Option<Accepted<'_>> {
    let Some(snapshot) = decode(bytes) else {
        return None;
    };
    if is_newer(current, snapshot.version) {
        Some(Accepted {
            snapshot,
            broadcast: bytes,
        })
    } else {
        None
    }
}
