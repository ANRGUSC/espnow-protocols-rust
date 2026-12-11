use hello::Hello;
use protocol_api::{Action, Event, NodeId, Protocol};

#[test]
fn only_a_broadcasts_on_the_send_timer() {
    let mut a = Hello(NodeId::A);
    let mut broadcasts = 0;
    a.on_event(Event::Timer(0), &mut |action| {
        if let Action::Broadcast(bytes) = action {
            assert_eq!(bytes.len(), 17);
            assert_eq!(&bytes[..3], &[1, b'h', b'i']);
            assert!(bytes[3..].iter().all(|&byte| byte == 0));
            broadcasts += 1;
        }
    });
    assert_eq!(broadcasts, 1);
    a.on_event(Event::Timer(1), &mut |_| panic!("wrong timer"));
    let mut b = Hello(NodeId::letter(b'B'));
    b.on_event(Event::Timer(0), &mut |_| panic!("unexpected timer effect"));
}

#[test]
fn hello_checks_frame_shape_and_validates_only_the_visible_text() {
    let mut receiver = Hello(NodeId::letter(b'B'));
    let mut packet = [0; 17];
    packet[..4].copy_from_slice(&[1, b'h', 0, 0xff]);
    let mut reports = 0;
    receiver.on_event(
        Event::Receive {
            from: NodeId::A,
            bytes: &packet,
        },
        &mut |action| match action {
            Action::Report(message) => {
                assert_eq!(message.to_string(), "got 'h' from A");
                reports += 1;
            }
            _ => panic!("unexpected receive effect"),
        },
    );
    assert_eq!(reports, 1);

    let mut invalid_utf8 = packet;
    invalid_utf8[1] = 0xff;
    let mut wrong_tag = packet;
    wrong_tag[0] = 2;
    for bytes in [&packet[..16], invalid_utf8.as_slice(), wrong_tag.as_slice()] {
        receiver.on_event(
            Event::Receive {
                from: NodeId::A,
                bytes,
            },
            &mut |_| panic!("invalid Hello frame produced an action"),
        );
    }
}
