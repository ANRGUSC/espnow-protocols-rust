pub const COORDINATOR: u8 = b'C';
pub const P: u8 = b'P';
pub const Q: u8 = b'Q';
pub const R: u8 = b'R';
pub const START: u8 = 0;
const PREPARE: u8 = 1;
const VOTE: u8 = 2;
const DECISION: u8 = 3;

#[derive(Clone, Copy)]
pub struct State {
    pub started: bool,
    pub p: Option<bool>,
    pub q: Option<bool>,
    pub r: Option<bool>,
    pub decision: Option<bool>,
}

impl State {
    pub fn fresh() -> Self {
        Self {
            started: false,
            p: None,
            q: None,
            r: None,
            decision: None,
        }
    }
}

pub enum Plan {
    Idle,
    Prepare,
    Vote(bool),
    Decide(bool),
    Report(bool),
}

pub enum Frame {
    Prepare,
    Vote(bool),
    Decision(bool),
}

pub fn decode(bytes: &[u8]) -> Option<Frame> {
    if bytes.len() != 2 {
        return None;
    }
    let tag = bytes[0];
    let value = bytes[1];
    if value > 1 {
        return None;
    }
    if tag == PREPARE && value == 0 {
        return Some(Frame::Prepare);
    }
    if tag == VOTE {
        return Some(Frame::Vote(value == 1));
    }
    if tag == DECISION {
        return Some(Frame::Decision(value == 1));
    }
    None
}

fn finish(mut state: State) -> (State, Plan) {
    if let (Some(p), Some(q), Some(r)) = (state.p, state.q, state.r) {
        let commit = p && q && r;
        state.decision = Some(commit);
        (state, Plan::Decide(commit))
    } else {
        (state, Plan::Idle)
    }
}

pub fn record_vote(mut state: State, from: u8, yes: bool) -> (State, Plan) {
    if !state.started || state.decision.is_some() {
        return (state, Plan::Idle);
    }
    if from == P && state.p.is_none() {
        state.p = Some(yes);
    } else if from == Q && state.q.is_none() {
        state.q = Some(yes);
    } else if from == R && state.r.is_none() {
        state.r = Some(yes);
    } else {
        return (state, Plan::Idle);
    }
    finish(state)
}

pub fn receive(
    id: u8,
    willing: bool,
    mut state: State,
    from: u8,
    frame: Option<Frame>,
) -> (State, Plan) {
    if id == COORDINATOR {
        if let Some(Frame::Vote(yes)) = frame {
            return record_vote(state, from, yes);
        }
    } else if (id == P || id == Q || id == R) && from == COORDINATOR && state.decision.is_none() {
        if let Some(Frame::Prepare) = frame {
            state.started = true;
            return (state, Plan::Vote(willing));
        }
        if let Some(Frame::Decision(commit)) = frame {
            if state.started && (!commit || willing) {
                state.decision = Some(commit);
                return (state, Plan::Report(commit));
            }
        }
    }
    (state, Plan::Idle)
}

pub fn on_frame(id: u8, willing: bool, state: State, from: u8, bytes: &[u8]) -> (State, Plan) {
    receive(id, willing, state, from, decode(bytes))
}

pub fn on_timer(id: u8, mut state: State, token: u8) -> (State, Plan) {
    if id == COORDINATOR && !state.started && token == START {
        state.started = true;
        (state, Plan::Prepare)
    } else {
        (state, Plan::Idle)
    }
}

pub fn prepare_frame() -> [u8; 2] {
    [PREPARE, 0]
}

pub fn vote_frame(yes: bool) -> [u8; 2] {
    [VOTE, if yes { 1 } else { 0 }]
}

pub fn decision_frame(commit: bool) -> [u8; 2] {
    [DECISION, if commit { 1 } else { 0 }]
}
