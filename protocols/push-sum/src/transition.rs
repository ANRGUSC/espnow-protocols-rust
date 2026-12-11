pub const MAX_MASS: u32 = i32::MAX as u32;

pub fn split(value: u32) -> (u32, u32) {
    let carry = value / 2;
    (value - carry, carry)
}

pub fn accepts(mass: u32, weight: u32, incoming_mass: u32, incoming_weight: u32) -> bool {
    mass <= MAX_MASS
        && weight <= MAX_MASS
        && incoming_weight > 0
        && incoming_mass <= MAX_MASS - mass
        && incoming_weight <= MAX_MASS - weight
}
