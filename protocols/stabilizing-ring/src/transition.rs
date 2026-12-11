// Keep primitive comparisons in the Aeneas extraction input.
#![allow(clippy::manual_range_contains)]

pub fn next_register(bottom: bool, value: u16, read: u16, modulus: u16) -> Option<u16> {
    if modulus < 2 || modulus > 256 || value >= modulus || read >= modulus {
        None
    } else if bottom && read == value {
        Some(if value + 1 == modulus { 0 } else { value + 1 })
    } else if !bottom && read != value {
        Some(read)
    } else {
        None
    }
}
