pub fn first_effect(seen: bool, room: bool) -> bool {
    if seen {
        false
    } else {
        room
    }
}
