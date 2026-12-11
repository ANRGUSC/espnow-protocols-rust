use cohort_test::{check, json, Value};
use protocol_api::NodeId;
use spray_and_wait::{Carrier, Data, Frame};

fn id(value: &Value) -> Option<NodeId> {
    let [byte] = value.as_str()?.as_bytes() else {
        return None;
    };
    NodeId::from_byte(*byte)
}

fn word(value: &Value) -> Option<u16> {
    u16::try_from(value.as_u64()?).ok()
}

fn init(config: &Value) -> Carrier {
    Carrier::new(
        id(&config["id"]).unwrap(),
        id(&config["source"]).unwrap(),
        id(&config["destination"]).unwrap(),
        word(&config["budget"]).unwrap() as u8,
        word(&config["message"]).unwrap(),
        word(&config["value"]),
    )
    .unwrap()
}

fn decode(frame: &Value) -> Option<Frame> {
    let len = frame.as_object()?.len();
    let data = match frame["type"].as_str()? {
        "grant" if len == 4 => Data::Grant {
            count: u8::try_from(frame["count"].as_u64()?).ok()?,
            value: word(&frame["value"])?,
        },
        "deliver" if len == 4 && frame["count"] == 1 => Data::Deliver {
            value: word(&frame["value"])?,
        },
        "ack" if len == 3 => Data::Ack {
            direct: match frame["transfer"].as_str()? {
                "grant" => false,
                "deliver" => true,
                _ => return None,
            },
        },
        _ => return None,
    };
    Some(Frame {
        message: word(&frame["message"])?,
        data,
    })
}

fn send(to: NodeId, frame: Frame) -> Value {
    let m = frame.message;
    let value = match frame.data {
        Data::Grant { count, value } => {
            json!({"type":"grant","message":m,"count":count,"value":value})
        }
        Data::Deliver { value } => json!({"type":"deliver","message":m,"count":1,"value":value}),
        Data::Ack { direct } => {
            json!({"type":"ack","message":m,"transfer":if direct {"deliver"} else {"grant"}})
        }
    };
    json!({"kind":"send","to":to.to_string(),"frame":value})
}

fn step(state: &mut Carrier, event: &Value) -> Value {
    let mut output = Vec::new();
    match event["kind"].as_str().unwrap() {
        "contact" => {
            if let Some(peer) = id(&event["peer"]) {
                output.extend(
                    state
                        .contact(peer, event["peer_has_copy"].as_bool().unwrap_or(false))
                        .map(|frame| send(peer, frame)),
                );
            }
        }
        "receive" => {
            if let (Some(from), Some(frame)) = (id(&event["from"]), decode(&event["frame"])) {
                let receipt = state.receive(from, frame);
                output.extend(
                    receipt
                        .value
                        .map(|value| json!({"kind":"delivered","value":value})),
                );
                output.extend(receipt.ack.map(|frame| send(from, frame)));
            }
        }
        _ => {}
    }
    json!(output)
}

fn observe(state: &Carrier) -> Value {
    let mut pending = json!({});
    let mut accepted = json!({});
    for peer in (b'A'..=b'Z').map(NodeId::letter) {
        if let Some(value) = state.pending(peer) {
            pending[peer.to_string()] = json!(value);
        }
        if let Some(value) = state.accepted(peer) {
            accepted[peer.to_string()] = json!(value);
        }
    }
    json!({"held":state.held(),"delivered":state.delivered(),"pending":pending,"accepted":accepted})
}

#[test]
fn pinned_pywi_sim_fixtures() {
    check(
        include_str!("../../../fixtures/cohort/spray-and-wait.json"),
        init,
        step,
        observe,
    );
}

#[test]
fn wrapper_wait_phase_drops_ineligible_contact_and_delivers_direct() {
    use protocol_api::{Action, Event, Protocol};
    use spray_and_wait::Demo;

    let ids = (*b"ABDE").map(NodeId::letter);
    let mut nodes = ids.map(Demo::for_demo);
    for (sender, receiver) in [(0, 1), (1, 2), (2, 3)] {
        let peer = ids[receiver].byte();
        let mut packet = Vec::new();
        if sender == 2 {
            nodes[sender].on_event(Event::Local(b"C\x00"), &mut |_| {
                panic!("single permission sprayed")
            });
        }
        nodes[sender].on_event(Event::Local(&[peer, 0]), &mut |action| {
            if let Action::Unicast { to, bytes } = action {
                assert_eq!(to, ids[receiver]);
                packet.extend_from_slice(bytes);
            }
        });
        assert!(!packet.is_empty());
        let mut reports = Vec::new();
        nodes[receiver].on_event(
            Event::Receive {
                from: ids[sender],
                bytes: &packet,
            },
            &mut |action| {
                if let Action::Report(report) = action {
                    reports.push(report.to_string());
                }
            },
        );
        if receiver == 3 {
            assert_eq!(reports, ["delivered value=125"]);
        }
    }
}
