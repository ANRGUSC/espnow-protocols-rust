const BROADCASTER: u8 = b'A';
const HELLO: u8 = 1;
pub const SEND: u8 = 0;

pub fn start_delay(id: u8) -> Option<u32> {
    if id == BROADCASTER {
        Some(1000)
    } else {
        None
    }
}

pub fn repeat_delay(id: u8, token: u8) -> Option<u32> {
    if id == BROADCASTER && token == SEND {
        Some(2000)
    } else {
        None
    }
}

pub fn packet() -> [u8; 17] {
    [HELLO, b'h', b'i', 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
}

pub fn payload(bytes: &[u8]) -> Option<&[u8]> {
    if bytes.len() != 17 || bytes[0] != HELLO {
        return None;
    }
    Some(&bytes[1..])
}

pub fn terminator(byte: u8) -> bool {
    byte == 0
}
