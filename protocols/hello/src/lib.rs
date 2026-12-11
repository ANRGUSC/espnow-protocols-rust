#![no_std]

use protocol_api::{Action, Event, NodeId, Protocol};

mod transition;

pub struct Hello(pub NodeId);

impl Protocol for Hello {
    fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
        match event {
            Event::Start => {
                if let Some(after_ms) = transition::start_delay(self.0.byte()) {
                    emit(Action::SetTimer {
                        after_ms,
                        id: transition::SEND,
                    });
                }
            }
            Event::Timer(token) => {
                if let Some(after_ms) = transition::repeat_delay(self.0.byte(), token) {
                    emit(Action::Broadcast(&transition::packet()));
                    emit(Action::Report(format_args!("broadcast hi")));
                    emit(Action::SetTimer {
                        after_ms,
                        id: transition::SEND,
                    });
                }
            }
            Event::Receive { from, bytes } => {
                let Some(text) = transition::payload(bytes) else {
                    return;
                };
                let end = text
                    .iter()
                    .position(|&byte| transition::terminator(byte))
                    .unwrap_or(text.len());
                if let Ok(message) = core::str::from_utf8(&text[..end]) {
                    emit(Action::Report(format_args!("got '{message}' from {from}")));
                }
            }
            _ => {}
        }
    }
}
