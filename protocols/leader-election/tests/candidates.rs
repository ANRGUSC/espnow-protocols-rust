use leader_election::Election;
use protocol_api::{Action, Event, NodeId, Protocol};

#[test]
fn leader_uses_highest_origin_on_equal_priority() {
    let a = NodeId::A;
    let b = NodeId::letter(b'B');
    let relay = NodeId::letter(b'C');
    let mut election = Election::new(a, 9);
    let frame = [1, b'B', 10];
    let mut forwards = 0;
    election.on_event(
        Event::Receive {
            from: relay,
            bytes: &frame,
        },
        &mut |action| match action {
            Action::Broadcast(bytes) => {
                assert_eq!(bytes, frame);
                forwards += 1;
            }
            _ => panic!("unexpected candidate action"),
        },
    );
    assert_eq!(election.leader(), (b, 10));
    assert_eq!(forwards, 1);

    for bytes in [[1, b'B', 100], [1, b'D', 0], [1, b'D', 101], [1, b'!', 100]] {
        election.on_event(
            Event::Receive {
                from: relay,
                bytes: &bytes,
            },
            &mut |_| panic!("duplicate or invalid candidate emitted an action"),
        );
    }
    assert_eq!(election.leader(), (b, 10));
}
