//! Arithmetic shared by the estimator and its verification entry point.

pub const WINDOW: u16 = 20;
pub const SCALE: u32 = 100;
const MASK: u32 = (1 << WINDOW) - 1;

pub fn in_window(offset: u16) -> bool {
    offset < 20
}

pub fn expected(end: u16) -> u8 {
    if end < WINDOW {
        end as u8 + 1
    } else {
        WINDOW as u8
    }
}

pub fn window_after(high: u16, bits: u32, sequence: u16) -> (u16, u32) {
    if sequence > high {
        let shift = sequence - high;
        let next = if in_window(shift) {
            ((bits << shift) | 1) & MASK
        } else {
            1
        };
        (sequence, next)
    } else {
        let offset = high - sequence;
        (
            high,
            if in_window(offset) {
                bits | (1 << offset)
            } else {
                bits
            },
        )
    }
}

// Keep the scalar rounding operation visible to extraction.
#[allow(clippy::manual_div_ceil)]
pub fn directional_cost(received: u8, sent: u8) -> Option<u16> {
    if received == 0 || sent < received || sent > WINDOW as u8 {
        return None;
    }
    let numerator = SCALE * sent as u32;
    let denominator = received as u32;
    Some(((numerator + denominator - 1) / denominator) as u16)
}

#[allow(clippy::manual_div_ceil)]
pub fn acknowledged_cost(
    incoming: u8,
    incoming_sent: u8,
    outgoing: u8,
    outgoing_sent: u8,
) -> Option<u16> {
    if incoming == 0
        || incoming_sent < incoming
        || incoming_sent > WINDOW as u8
        || outgoing == 0
        || outgoing_sent < outgoing
        || outgoing_sent > WINDOW as u8
    {
        return None;
    }
    let numerator = SCALE * incoming_sent as u32 * outgoing_sent as u32;
    let denominator = incoming as u32 * outgoing as u32;
    Some(((numerator + denominator - 1) / denominator) as u16)
}
