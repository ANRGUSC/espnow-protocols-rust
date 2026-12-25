use aodv::{Aodv, Route};
use protocol_api::{Action, Event, NodeId, Protocol};

#[test]
fn aodv_prefers_fresh_routes_then_the_shorter_hop_count() {
    let a = NodeId::A;
    let b = NodeId::letter(b'B');
    let c = NodeId::letter(b'C');
    let dest = NodeId::letter(b'E');
    let mut node = Aodv::new(a, dest);

    for (from, seq, hops) in [
        (b, 0x0100_u16, 1),
        (b, 0x0102, 5),
        (b, 0x0101, 0),
        (c, 0x0102, 2),
    ] {
        let [lo, hi] = seq.to_le_bytes();
        node.on_event(
            Event::Receive {
                from,
                bytes: &[2, dest.byte(), lo, hi, a.byte(), hops],
            },
            &mut |_| {},
        );
    }
    assert_eq!(
        node.route(dest),
        Some(Route {
            next: c,
            seq: 0x0102,
            hops: 3,
        }),
    );
}

#[test]
fn aodv_cache_suppresses_the_full_key_until_eviction() {
    let relay = NodeId::letter(b'C');
    let from = NodeId::letter(b'B');
    let dest = NodeId::letter(b'E');
    let mut node = Aodv::new(relay, dest);
    let mut inject = |sequence: u16, id: u16, hops: u8| {
        let mut broadcasts = 0;
        let [seq_lo, seq_hi] = sequence.to_le_bytes();
        let [id_lo, id_hi] = id.to_le_bytes();
        node.on_event(
            Event::Receive {
                from,
                bytes: &[1, b'A', b'E', seq_lo, seq_hi, id_lo, id_hi, hops],
            },
            &mut |action| {
                if let Action::Broadcast(_) = action {
                    broadcasts += 1;
                }
            },
        );
        broadcasts
    };

    assert_eq!(inject(0x0102, 0, 0), 1);
    assert_eq!(inject(0x0102, 0, 1), 0);
    assert_eq!(inject(0x0103, 0, 0), 1);
    for id in 1..32 {
        assert_eq!(inject(0x0102, id, 0), 1);
    }
    assert_eq!(inject(0x0102, 0, 1), 1);
    assert_eq!(inject(0x0102, 32, 253), 1);
    assert_eq!(inject(0x0102, 34, 254), 0);
    assert_eq!(inject(0x0102, 33, 255), 0);
}
