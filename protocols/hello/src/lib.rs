#![no_std]

use protocol_api::{Action, Event, NodeId, Protocol};

const HELLO: u8 = 1;
const SEND: u8 = 0;
const PACKET: [u8; 17] = [HELLO, b'h', b'i', 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];

pub struct Hello(pub NodeId);

impl Protocol for Hello {
    fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        match event {
            Event::Start if self.0 == NodeId::A => {
                emit(Action::SetTimer {
                    after_ms: 1000,
                    id: SEND,
                });
            }
            Event::Timer(SEND) if self.0 == NodeId::A => {
                emit(Action::Broadcast(&PACKET));
                emit(Action::Report(format_args!("broadcast hi")));
                emit(Action::SetTimer {
                    after_ms: 2000,
                    id: SEND,
                });
            }
            Event::Receive {
                from,
                bytes: [HELLO, text @ ..],
            } if text.len() == 16 => {
                let end = text
                    .iter()
                    .position(|&byte| byte == 0)
                    .unwrap_or(text.len());
                if let Ok(message) = core::str::from_utf8(&text[..end]) {
                    emit(Action::Report(format_args!("got '{message}' from {from}")));
                }
            }
            _ => {}
        }
    }
}
