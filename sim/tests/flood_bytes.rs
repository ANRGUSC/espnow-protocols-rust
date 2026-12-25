use espnow_sim::{Link, Simulator, Trace};
use flooding::{ByteFlood, ByteUpdate, Flood, Update, MAX_VALUE_LEN};
use protocol_api::{Action, Event, NodeId, Protocol};

#[test]
fn every_origin_round_trips_and_legacy_validation_is_unchanged() {
    for origin in 0..=u8::MAX {
        for value in [&[][..], &[origin; MAX_VALUE_LEN]] {
            let mut frame = vec![];
            ByteFlood::new(origin).publish(u32::MAX, value, &mut |action| {
                if let Action::Broadcast(bytes) = action {
                    frame.extend_from_slice(bytes);
                }
            });
            assert_eq!(&frame[..6], &[2, origin, 255, 255, 255, 255]);
            assert_eq!(
                ByteUpdate::decode(&frame),
                Some(ByteUpdate {
                    origin,
                    version: u32::MAX,
                    value
                })
            );
            assert_eq!(
                Update::decode(&frame).is_some(),
                origin.is_ascii_uppercase()
            );
            let mut legacy = Flood::new(NodeId::A);
            legacy.on_event(
                Event::Receive {
                    from: NodeId::A,
                    bytes: &frame,
                },
                &mut |_| {},
            );
            assert_eq!(legacy.current().is_some(), origin.is_ascii_uppercase());
            let mut relay = ByteFlood::new(origin.wrapping_add(1));
            let mut broadcasts = 0;
            for _ in 0..2 {
                relay.on_event(
                    Event::Receive {
                        from: origin,
                        bytes: &frame,
                    },
                    &mut |action| {
                        if let Action::Broadcast(bytes) = action {
                            assert_eq!(bytes, frame);
                            broadcasts += 1;
                        }
                    },
                );
            }
            assert_eq!(broadcasts, 1);
            assert_eq!(relay.current(), Some((u32::MAX, value)));
        }
    }
}

#[test]
fn malformed_frames_and_oversize_publications_are_inert() {
    let mut node = ByteFlood::new(255);
    for bytes in [&[2, 255, 0, 0, 0][..], &[1, 255, 0, 0, 0, 0], &[2; 39]] {
        assert!(ByteUpdate::decode(bytes).is_none());
        node.on_event(Event::Receive { from: 0, bytes }, &mut |_| panic!());
    }
    node.publish(1, &[0; MAX_VALUE_LEN + 1], &mut |_| panic!());
    assert_eq!(node.current(), None);
}

#[test]
fn duplicate_rings_converge_once_per_version_and_respect_cuts() {
    for last in [3u8, 15, 63, 255] {
        let mut sim = Simulator::new(7);
        for id in 0..=last {
            sim.add_node(id, ByteFlood::new(id));
        }
        let link = Some(Link {
            delay_ms: 1,
            duplicate_per_mille: 1000,
            ..Link::default()
        });
        for id in 0..last {
            sim.set_link(id, id + 1, link);
        }
        sim.set_link(last, 0, link);
        sim.set_link(last, 0, None);
        sim.local_at(0, last, vec![2, 0, 0, 0, 42]);
        sim.run_until(10);
        assert_eq!(sim.node(0).unwrap().current(), None);
        sim.set_link(last, 0, link);
        sim.local_at(11, last, vec![3, 0, 0, 0, 43]);
        // The automatic version 1 publication at 1000 ms is now stale.
        sim.run_until(1500);
        let mut counts = [0; 256];
        for event in sim.trace() {
            if let Trace::Broadcast { from, bytes, .. } = event {
                let update = ByteUpdate::decode(bytes).unwrap();
                assert_eq!(update.origin, last);
                counts[*from as usize] += 1;
            }
        }
        for id in 0..=last {
            assert_eq!(sim.node(id).unwrap().current(), Some((3, &[43][..])));
            assert_eq!(counts[id as usize], if id == last { 2 } else { 1 });
        }
    }
}
#[test]
fn demo_starts_at_zero_and_reaches_255() {
    let mut sim = Simulator::<ByteFlood, u8>::new(7);
    for id in 0..=255 {
        sim.add_node(id, ByteFlood::new(id));
    }
    for id in 0..255 {
        sim.set_link(id, id + 1, Some(Link::default()));
    }
    sim.run_until(1500);
    assert_eq!(sim.node(255).unwrap().current().unwrap().0, 1);
}
