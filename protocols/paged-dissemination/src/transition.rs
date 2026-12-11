pub fn crc_byte(mut crc: u16, byte: u8) -> u16 {
    crc ^= (byte as u16) << 8;
    for _ in 0..8 {
        let polynomial = if crc & 0x8000 != 0 { 0x1021 } else { 0 };
        crc = (crc << 1) ^ polynomial;
    }
    crc
}

pub fn page_crc(bytes: &[u8]) -> u16 {
    let mut crc = 0xffff;
    for &byte in bytes {
        crc = crc_byte(crc, byte);
    }
    crc
}

pub fn page_ready(present: u8, length: u8, actual_crc: u16, expected_crc: u16) -> bool {
    contains_every_index(present, length) && actual_crc == expected_crc
}

pub fn all_pages_ready(validated: u8, pages: u8) -> bool {
    contains_every_index(validated, pages)
}

fn contains_every_index(mask: u8, count: u8) -> bool {
    if count == 1 {
        mask == 1
    } else if count == 2 {
        mask == 3
    } else if count == 3 {
        mask == 7
    } else if count == 4 {
        mask == 15
    } else {
        false
    }
}
