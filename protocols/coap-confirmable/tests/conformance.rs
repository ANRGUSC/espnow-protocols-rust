use coap_confirmable::{Exchange, Frame, Input, Output};
use cohort_test::{check, json, Value};
use protocol_api::NodeId;

fn id(value: &Value) -> Option<NodeId> {
    let [letter] = value.as_str()?.as_bytes() else {
        return None;
    };
    NodeId::from_byte(*letter)
}

fn word(value: &Value) -> Option<u16> {
    u16::try_from(value.as_u64()?).ok()
}

fn init(config: &Value) -> Exchange {
    Exchange::new(
        id(&config["id"]).unwrap(),
        config["lifetime_ms"].as_u64().unwrap_or(247000) as u32,
        config["initial_timeout_ms"].as_u64().unwrap_or(2000) as u32,
        config["max_retries"].as_u64().unwrap_or(4) as u8,
        config["capacity"].as_u64().unwrap_or(8) as usize,
    )
    .unwrap()
}

fn decode(value: &Value) -> Option<Frame> {
    let mid = word(&value["mid"])?;
    let len = value.as_object()?.len();
    match value["type"].as_str()? {
        "con" if len == 3 => Some(Frame::Con {
            mid,
            value: word(&value["value"])?,
        }),
        "ack" if len == 2 => Some(Frame::Ack { mid }),
        _ => None,
    }
}

fn event_input(event: &Value) -> Option<Input> {
    match event["kind"].as_str()? {
        "request" => Some(Input::Request {
            peer: id(&event["peer"])?,
            mid: word(&event["mid"])?,
            value: word(&event["value"])?,
        }),
        "receive" => Some(Input::Receive {
            from: id(&event["from"])?,
            frame: decode(&event["frame"])?,
        }),
        "timer" => Some(Input::Timer(u32::try_from(event["token"].as_u64()?).ok()?)),
        _ => None,
    }
}

fn send(peer: NodeId, frame: Frame) -> Value {
    let payload = match frame {
        Frame::Con { mid, value } => json!({"type":"con","mid":mid,"value":value}),
        Frame::Ack { mid } => json!({"type":"ack","mid":mid}),
    };
    json!({"kind":"send","to":peer.to_string(),"frame":payload})
}

fn step(state: &mut Exchange, event: &Value) -> Value {
    let plan = state.step(
        event["at"].as_u64().unwrap(),
        event_input(event).unwrap_or(Input::Ignore),
    );
    let mut actions = Vec::new();
    if let Some(mid) = plan.expired {
        actions.push(json!({"kind":"failed","mid":mid}));
    }
    match plan.output {
        Output::Quiet => {}
        Output::Busy(mid) => actions.push(json!({"kind":"busy","mid":mid})),
        Output::Failed(mid) => actions.push(json!({"kind":"failed","mid":mid})),
        Output::Completed { mid, attempts } => {
            actions.push(json!({"kind":"completed","mid":mid,"attempts":attempts}))
        }
        Output::Sending { peer, frame, wake } => {
            actions.push(send(peer, frame));
            actions.push(
                json!({"kind":"timer","at":wake.at,"event":{"kind":"timer","token":wake.token}}),
            );
        }
        Output::Acknowledge { peer, mid, effect } => {
            if let Some(value) = effect {
                actions
                    .push(json!({"kind":"effect","from":peer.to_string(),"mid":mid,"value":value}));
            }
            actions.push(send(peer, Frame::Ack { mid }));
        }
    }
    json!(actions)
}

#[test]
fn pinned_pywi_sim_fixtures() {
    check(
        include_str!("../../../fixtures/cohort/coap-confirmable.json"),
        init,
        step,
        |state| {
            json!({"pending":state.pending(),"effects":state.effects,"completed":state.completed,
               "failed":state.failed,"cached":state.cached()})
        },
    );
}

#[test]
fn wrapper_retries_after_lost_ack_without_a_second_effect() {
    use coap_confirmable::Demo;
    use protocol_api::{Action, Event, Protocol};

    let a_id = NodeId::A;
    let b_id = NodeId::letter(b'B');
    let mut a = Demo::for_demo(a_id);
    let mut b = Demo::for_demo(b_id);
    let mut sent = Vec::new();
    let mut wake_id = None;
    a.on_timed_event(0, Event::Start, &mut |action| match action {
        Action::Unicast { to, bytes } => {
            assert_eq!(to, b_id);
            sent.extend_from_slice(bytes);
        }
        Action::SetTimer { after_ms: 2000, id } => wake_id = Some(id),
        _ => panic!("unexpected action"),
    });
    let mut ack = Vec::new();
    let mut effects = 0;
    for time in [1, 2001] {
        b.on_timed_event(
            time,
            Event::Receive {
                from: a_id,
                bytes: &sent,
            },
            &mut |action| match action {
                Action::Report(_) => effects += 1,
                Action::Unicast { to, bytes } => {
                    assert_eq!(to, a_id);
                    ack = bytes.to_vec();
                }
                _ => panic!("unexpected action"),
            },
        );
        if time == 1 {
            let mut retry = Vec::new();
            a.on_timed_event(2000, Event::Timer(wake_id.unwrap()), &mut |action| {
                if let Action::Unicast { bytes, .. } = action {
                    retry.extend_from_slice(bytes);
                }
            });
            assert_eq!(retry, sent);
        }
    }
    let mut complete = false;
    a.on_timed_event(
        2002,
        Event::Receive {
            from: b_id,
            bytes: &ack,
        },
        &mut |action| {
            if let Action::Report(message) = action {
                complete = message.to_string().contains("attempts=2");
            }
        },
    );
    assert_eq!(effects, 1);
    assert!(complete);
}
