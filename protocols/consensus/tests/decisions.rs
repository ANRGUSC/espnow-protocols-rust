use consensus::Consensus;
use protocol_api::{Action, Event, NodeId, Protocol};

#[test]
fn flood_and_majority_breaks_a_tie_to_false_and_latches_it() {
    let mut node = Consensus::new(NodeId::A, false);
    let peer = NodeId::letter(b'B');
    let mut forwarded = 0;
    node.on_event(
        Event::Receive {
            from: peer,
            bytes: &[1, b'B', 1],
        },
        &mut |action| {
            if let Action::Broadcast(_) = action {
                forwarded += 1;
            }
        },
    );
    assert_eq!(forwarded, 1);
    node.on_event(
        Event::Receive {
            from: peer,
            bytes: &[1, b'B', 0],
        },
        &mut |_| panic!("duplicate vote was forwarded"),
    );
    node.on_event(Event::Timer(1), &mut |_| {});
    assert_eq!(node.decision(), Some(false));

    node.on_event(
        Event::Receive {
            from: peer,
            bytes: &[1, b'C', 1],
        },
        &mut |_| {},
    );
    node.on_event(Event::Timer(1), &mut |_| panic!("decision was repeated"));
    assert_eq!(node.decision(), Some(false));
}
