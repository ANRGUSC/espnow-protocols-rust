use protocol_api::{Action, Event, NodeId, Protocol};
use push_sum::Demo;

#[test]
fn duplicate_wire_share_changes_the_receiver_only_once() {
    let mut sender = Demo::for_demo(NodeId::A);
    let mut receiver = Demo::for_demo(NodeId::letter(b'B'));
    let mut bytes = Vec::new();
    sender.on_event(Event::Timer(0), &mut |action| {
        if let Action::Unicast { to, bytes: frame } = action {
            assert_eq!(to, NodeId::letter(b'B'));
            bytes.extend(frame);
        }
    });
    for _ in 0..2 {
        receiver.on_event(
            Event::Receive {
                from: NodeId::A,
                bytes: &bytes,
            },
            &mut |_| {},
        );
    }
    receiver.on_event(
        Event::Receive {
            from: NodeId::A,
            bytes: &bytes[..8],
        },
        &mut |_| {},
    );
    assert_eq!((sender.sum, sender.weight), (256, 128));
    assert_eq!((receiver.sum, receiver.weight), (1280, 384));
}
