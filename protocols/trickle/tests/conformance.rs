use cohort_test::{check, json, Value};
use trickle::{Plan, State, Timer, Wake};

fn uint(value: &Value) -> Option<u32> {
    u32::try_from(value.as_u64()?).ok()
}
fn version(value: &Value) -> Option<u16> {
    u16::try_from(value.as_u64()?).ok()
}

fn init(config: &Value) -> State {
    State::new(
        uint(&config["imin"]).unwrap(),
        uint(&config["imax"]).unwrap(),
        version(&config["k"]).unwrap(),
    )
    .unwrap()
}

fn wake(wake: Wake) -> Value {
    let timer = match wake.timer {
        Timer::Transmit => "tx",
        Timer::Interval => "interval",
    };
    json!({"kind":"timer","at":wake.at,"event":{"kind":"timer","timer":timer,"generation":wake.generation}})
}

fn step(state: &mut State, event: &Value) -> Value {
    let now = event["at"].as_u64().unwrap();
    let draw = uint(&event["draw"]);
    let plan = match event["kind"].as_str().unwrap() {
        "start" => state.start(now, uint(&event["interval"]), draw),
        "receive" => {
            let frame = &event["frame"];
            if frame["type"] == "advertisement"
                && frame.as_object().is_some_and(|map| map.len() == 2)
            {
                version(&frame["version"]).map_or(Plan::Quiet, |v| state.receive(now, v, draw))
            } else {
                Plan::Quiet
            }
        }
        "update" => version(&event["version"]).map_or(Plan::Quiet, |v| state.update(now, v, draw)),
        "reset" => state.reset(now, draw),
        "timer" => {
            let kind = match event["timer"].as_str().unwrap() {
                "interval" => Timer::Interval,
                "tx" => Timer::Transmit,
                _ => return json!([]),
            };
            state.timer(now, kind, uint(&event["generation"]).unwrap(), draw)
        }
        _ => Plan::Quiet,
    };
    match plan {
        Plan::Quiet => json!([]),
        Plan::Schedule(tx, end) => json!([wake(tx), wake(end)]),
        Plan::Broadcast(v) => {
            json!([{"kind":"broadcast","frame":{"type":"advertisement","version":v}}])
        }
        Plan::Exhausted => json!([{"kind":"generation_exhausted"}]),
    }
}

#[test]
fn pinned_pywi_sim_fixtures() {
    check(
        include_str!("../../../fixtures/cohort/trickle.json"),
        init,
        step,
        |state| {
            json!({"version":state.version,"generation":state.generation,"interval":state.interval,
               "consistency":state.consistency,"decided":state.decided,"announcements":state.announcements})
        },
    );
}

#[test]
fn wrapper_broadcasts_once_at_the_requested_decision_timer() {
    use protocol_api::{Action, Event, NodeId, Protocol};
    use trickle::Demo;

    let mut node = Demo::for_demo(NodeId::A);
    let mut timers = Vec::new();
    node.on_timed_event(0, Event::Start, &mut |action| {
        if let Action::SetTimer { after_ms, id } = action {
            timers.push((u64::from(after_ms), id));
        }
    });
    assert_eq!(timers.len(), 2);
    assert!((50..100).contains(&timers[0].0));
    assert_eq!(timers[1].0, 100);
    let mut sends = 0;
    for _ in 0..2 {
        node.on_timed_event(timers[0].0, Event::Timer(timers[0].1), &mut |action| {
            if let Action::Broadcast(bytes) = action {
                assert_eq!(bytes, &[0xd2, 0, 0]);
                sends += 1;
            }
        });
    }
    assert_eq!(sends, 1);
}
