use paged_dissemination::Demo;
use protocol_api::{Action, Event, NodeId, Protocol};

fn packets(node: &mut Demo, event: Event<'_>) -> Vec<Vec<u8>> {
    let mut packets = Vec::new();
    node.on_event(event, &mut |action| {
        if let Action::Unicast { bytes, .. } | Action::Broadcast(bytes) = action {
            packets.push(bytes.to_vec());
        }
    });
    packets
}

#[test]
fn firmware_actions_encode_a_complete_two_page_exchange() {
    let target = NodeId::letter(b'B');
    let mut sender = Demo::for_demo(NodeId::A);
    let mut receiver = Demo::for_demo(target);
    let announcement = packets(&mut sender, Event::Timer(0)).pop().unwrap();
    packets(
        &mut receiver,
        Event::Receive {
            from: NodeId::A,
            bytes: &announcement,
        },
    );
    for _ in 0..2 {
        let request = packets(&mut receiver, Event::Timer(0)).pop().unwrap();
        let chunks = packets(
            &mut sender,
            Event::Receive {
                from: target,
                bytes: &request,
            },
        );
        assert_eq!(chunks.len(), 4);
        for chunk in chunks {
            packets(
                &mut receiver,
                Event::Receive {
                    from: NodeId::A,
                    bytes: &chunk,
                },
            );
        }
    }
    assert!(receiver.staged());
}
