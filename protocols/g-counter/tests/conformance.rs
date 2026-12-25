use cohort_test::{check, json, Value};
use g_counter::{Counter, Summary, TimerPlan, WIRE_CAPACITY};
use protocol_api::NodeId;

fn id(value: &Value) -> Option<NodeId> {
    let [byte] = value.as_str()?.as_bytes() else {
        return None;
    };
    NodeId::from_byte(*byte)
}

fn words(value: &Value) -> Option<Vec<u32>> {
    value
        .as_array()?
        .iter()
        .map(|v| u32::try_from(v.as_u64()?).ok())
        .collect()
}

fn init(config: &Value) -> Counter {
    let own = id(&config["id"]).unwrap();
    let roster: Vec<_> = config["replicas"]
        .as_array()
        .unwrap()
        .iter()
        .map(|p| id(p).unwrap())
        .collect();
    let initial = words(&config["initial"]).unwrap_or_else(|| vec![0; roster.len()]);
    Counter::new(
        own,
        &roster,
        config["group"].as_u64().unwrap_or(0) as u16,
        config["period_ms"].as_u64().unwrap_or(1000) as u32,
        &initial,
    )
    .unwrap()
}

fn timer(plan: TimerPlan) -> Value {
    match plan {
        TimerPlan::Wake(wake) => {
            json!({"kind":"timer","at":wake.at,"event":{"kind":"timer","token":wake.token}})
        }
        TimerPlan::Exhausted => json!({"kind":"generation_exhausted"}),
    }
}

fn decode(frame: &Value) -> Option<Summary> {
    if frame["type"] != "summary" || frame.as_object()?.len() != 3 {
        return None;
    }
    Summary::new(
        u16::try_from(frame["group"].as_u64()?).ok()?,
        &words(&frame["components"])?,
    )
}

fn step(state: &mut Counter, event: &Value) -> Value {
    let now = event["at"].as_u64().unwrap();
    match event["kind"].as_str().unwrap() {
        "start" => {
            if let Some(plan) = state.start(now) {
                return json!([timer(plan)]);
            }
        }
        "increment" => {
            let amount = event["amount"].as_u64().unwrap_or(1);
            if let Ok(amount) = u32::try_from(amount) {
                if amount > 0 && !state.increment(amount) {
                    return json!([{"kind":"overflow"}]);
                }
            }
        }
        "receive" => {
            if let (Some(from), Some(frame)) = (id(&event["from"]), decode(&event["frame"])) {
                state.receive(from, frame);
            }
        }
        "timer" => {
            if let Some((frame, plan)) = state.timer(now, event["token"].as_u64().unwrap() as u32) {
                return json!([{"kind":"broadcast","frame":{"type":"summary","group":frame.group,
                              "components":frame.components()}}, timer(plan)]);
            }
        }
        _ => {}
    }
    json!([])
}

#[test]
fn pinned_pywi_sim_fixtures() {
    check(
        include_str!("../../../fixtures/cohort/g-counter.json"),
        init,
        step,
        |state| json!({"components":state.summary().components(),"value":state.value()}),
    );
}

#[test]
fn c_compatible_wire_at_full_capacity() {
    let summary = Summary::new(4660, &[0, 16909060, u32::MAX]).unwrap();
    let mut buffer = [0; WIRE_CAPACITY];
    let frame = summary.encode(&mut buffer);
    assert_eq!(
        frame,
        &[0xfd, 0x34, 0x12, 3, 0, 0, 0, 0, 4, 3, 2, 1, 255, 255, 255, 255]
    );
    assert_eq!(Summary::decode(frame), Some(summary));
    assert_eq!(Summary::decode(&frame[..frame.len() - 1]), None);
    let full = Summary::new(65535, &[u32::MAX; 26]).unwrap();
    assert_eq!(full.encode(&mut buffer).len(), 108);
    assert_eq!(Summary::decode(&buffer[..108]), Some(full));
}

#[test]
fn wrapper_merges_a_live_periodic_summary() {
    use g_counter::Demo;
    use protocol_api::{Action, Event, Protocol};

    let mut a = Demo::for_demo(NodeId::A);
    let mut b = Demo::for_demo(NodeId::letter(b'B'));
    let mut token = None;
    a.on_timed_event(0, Event::Start, &mut |action| {
        if let Action::SetTimer { after_ms: 1000, id } = action {
            token = Some(id);
        }
    });
    b.on_timed_event(0, Event::Start, &mut |_| {});
    let mut packet = Vec::new();
    a.on_timed_event(1000, Event::Timer(token.unwrap()), &mut |action| {
        if let Action::Broadcast(bytes) = action {
            packet.extend_from_slice(bytes);
        }
    });
    let mut value = Vec::new();
    b.on_timed_event(
        1001,
        Event::Receive {
            from: NodeId::A,
            bytes: &packet,
        },
        &mut |action| {
            if let Action::Report(report) = action {
                value.push(report.to_string());
            }
        },
    );
    assert_eq!(value, ["counter value=3"]);
}
