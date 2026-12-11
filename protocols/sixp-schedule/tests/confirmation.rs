use protocol_api::NodeId;
use sixp_schedule::{Demo, Frame, Input, Output};

#[test]
fn confirm_with_wrong_channel_is_ignored() {
    let peer = NodeId::A;
    let mut node = Demo::for_demo(NodeId::letter(b'B'));
    let requested = Frame::decode(&[0xd8, 0, 0, 0, 0]).unwrap();
    node.step(0, Input::Receive(peer, requested), |_| {});

    let wrong = Frame::decode(&[0xda, 0, 0, 3, 1]).unwrap();
    let mut count = 0;
    node.step(20, Input::Receive(peer, wrong), |_| count += 1);
    assert_eq!(count, 0);

    let correct = Frame::decode(&[0xda, 0, 0, 3, 2]).unwrap();
    node.step(30, Input::Receive(peer, correct), |action| match action {
        Output::Installed(false, cell) => {
            assert_eq!((cell.slot, cell.channel), (3, 2));
            count += 1;
        }
        _ => panic!("responder must install the offered cell"),
    });
    assert_eq!(count, 1);
}
