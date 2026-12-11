pub const ROOT: u8 = b'A';
pub const START: u8 = 0;
const EXPLORE: u8 = 1;
const ECHO: u8 = 2;
const REJECT: u8 = 3;

pub enum Reception {
    Ignore,
    Join,
    Reject,
    AcceptEcho,
    AcceptReject,
}

/// Classify a frame using the receiver's current state for its immediate sender.
pub fn receive(
    id: u8,
    joined: bool,
    from_parent: bool,
    configured: bool,
    awaiting: bool,
    from: u8,
    bytes: &[u8],
) -> Reception {
    if !configured || bytes.len() != 2 {
        return Reception::Ignore;
    }
    let kind = bytes[0];
    let value = bytes[1];
    if kind == EXPLORE && value == 0 {
        if !joined && id != ROOT {
            return Reception::Join;
        }
        if from_parent {
            return Reception::Ignore;
        }
        return Reception::Reject;
    }
    if awaiting && value == from {
        if kind == ECHO {
            return Reception::AcceptEcho;
        }
        if kind == REJECT {
            return Reception::AcceptReject;
        }
    }
    Reception::Ignore
}

pub fn starts(id: u8, joined: bool, timer: u8) -> bool {
    id == ROOT && !joined && timer == START
}

pub fn finishes(awaiting_empty: bool, complete: bool) -> bool {
    awaiting_empty && !complete
}

pub fn explore_frame() -> [u8; 2] {
    [EXPLORE, 0]
}

pub fn echo_frame(id: u8) -> [u8; 2] {
    [ECHO, id]
}

pub fn reject_frame(id: u8) -> [u8; 2] {
    [REJECT, id]
}
