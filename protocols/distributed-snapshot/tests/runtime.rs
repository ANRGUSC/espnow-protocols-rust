use distributed_snapshot::{Demo, Status};
use protocol_api::{Action, Event, NodeId, Protocol};

fn packet(node: &mut Demo, event: Event<'_>) -> Vec<u8> {
    let mut output = Vec::new();
    node.on_event(event, &mut |action| {
        if let Action::Unicast { bytes, .. } = action {
            output.extend(bytes);
        }
    });
    output
}

#[test]
fn wire_marker_cannot_overtake_an_earlier_data_frame() {
    let b_id = NodeId::letter(b'B');
    let mut a = Demo::for_demo(NodeId::A);
    let mut b = Demo::for_demo(b_id);
    let data = packet(&mut a, Event::Timer(0));
    let b_marker = packet(&mut b, Event::Timer(1));
    let a_marker = packet(
        &mut a,
        Event::Receive {
            from: b_id,
            bytes: &b_marker,
        },
    );
    packet(
        &mut b,
        Event::Receive {
            from: NodeId::A,
            bytes: &a_marker,
        },
    );
    assert!(b.status == Status::Recording);
    packet(
        &mut b,
        Event::Receive {
            from: NodeId::A,
            bytes: &data,
        },
    );
    assert!(b.status == Status::Complete);
    assert_eq!(b.channels().next(), Some((NodeId::A, &[65][..], true)));
}
