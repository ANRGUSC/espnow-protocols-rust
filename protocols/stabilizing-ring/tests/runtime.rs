use protocol_api::{Action, Event, NodeId, Protocol};
use stabilizing_ring::Demo;

#[test]
fn only_predecessor_register_can_enable_wireless_move() {
    let mut sender = Demo::for_demo(NodeId::A);
    let mut receiver = Demo::for_demo(NodeId::letter(b'B'));
    let mut bytes = Vec::new();
    sender.on_event(Event::Timer(0), &mut |action| {
        if let Action::Broadcast(frame) = action {
            bytes.extend(frame);
        }
    });
    receiver.on_event(
        Event::Receive {
            from: NodeId::letter(b'C'),
            bytes: &bytes,
        },
        &mut |_| {},
    );
    receiver.on_event(Event::Timer(0), &mut |_| {});
    assert_eq!(receiver.value, 1);
    receiver.on_event(
        Event::Receive {
            from: NodeId::A,
            bytes: &bytes,
        },
        &mut |_| {},
    );
    receiver.on_event(Event::Timer(0), &mut |_| {});
    assert_eq!(receiver.value, 0);
}
