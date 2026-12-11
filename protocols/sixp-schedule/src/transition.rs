pub fn valid_cell(slot: u8, channel: u8) -> bool {
    slot < 32 && channel < 16
}

pub fn matching_confirm(offer_slot: u8, offer_channel: u8, slot: u8, channel: u8) -> bool {
    offer_slot == slot && offer_channel == channel
}
