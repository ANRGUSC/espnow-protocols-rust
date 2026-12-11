use ftsp_sync::Demo;
use protocol_api::{Action, Event, NodeId, Protocol};

#[test]
fn runtime_uses_simulator_time_for_transmit_and_receive_samples() {
    let mut root = Demo::for_demo(NodeId::A);
    let mut follower = Demo::for_demo(NodeId::letter(b'B'));
    for at in [1000, 2000] {
        let mut bytes = Vec::new();
        root.on_timed_event(at, Event::Timer(0), &mut |action| {
            if let Action::Broadcast(frame) = action {
                bytes.extend(frame);
            }
        });
        follower.on_timed_event(
            at + 1,
            Event::Receive {
                from: NodeId::A,
                bytes: &bytes,
            },
            &mut |_| {},
        );
    }
    assert_eq!(follower.samples(), &[(1016, 1000), (2026, 2000)]);
    assert_eq!(follower.estimate(follower.local_at(2501)), Some(2500));
    assert!(follower.estimate(4026).is_some());
    assert_eq!(follower.estimate(4027), None);
    assert_eq!(follower.estimate(follower.local_at(5001)), None);
}
