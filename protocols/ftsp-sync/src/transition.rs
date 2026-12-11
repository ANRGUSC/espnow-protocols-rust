// Keep primitive comparisons in the Aeneas extraction input.
#![allow(clippy::manual_range_contains)]

pub const MAX_TICK: i64 = 100_000;

pub fn accepts_spacing(previous_local: i64, previous_root: i64, local: i64, root: i64) -> bool {
    previous_local >= 0
        && previous_local <= MAX_TICK
        && previous_root >= 0
        && previous_root <= MAX_TICK
        && local >= 0
        && local <= MAX_TICK
        && root >= 0
        && root <= MAX_TICK
        && local - previous_local >= 10
        && root > previous_root
}

pub fn holdover_fresh(local: i64, last: i64, holdover: i64) -> bool {
    local >= 0
        && local <= MAX_TICK
        && last >= 0
        && last <= local
        && holdover >= 0
        && local - last <= holdover
}

pub fn slope_supported(slope: i64, denominator: i64) -> bool {
    const MAX_TERM: i64 = 16 * MAX_TICK * MAX_TICK;
    slope >= 0
        && slope <= MAX_TERM
        && denominator > 0
        && denominator <= MAX_TERM
        && 9 * denominator <= 10 * slope
        && 10 * slope <= 11 * denominator
}
