import Init

namespace TwoPhaseCommit

structure State where
  started : Bool
  p : Option Bool
  q : Option Bool
  r : Option Bool
  decision : Option Bool
  deriving DecidableEq, Repr

def fresh : State := ⟨false, none, none, none, none⟩

inductive Frame where
  | prepare
  | vote (yes : Bool)
  | decision (yes : Bool)
  deriving DecidableEq, Repr

inductive Plan where
  | idle
  | prepare
  | vote (yes : Bool)
  | decide (yes : Bool)
  | report (yes : Bool)
  deriving DecidableEq, Repr

def participant (id : Nat) : Prop := id = 80 ∨ id = 81 ∨ id = 82

instance (id : Nat) : Decidable (participant id) :=
  inferInstanceAs (Decidable (id = 80 ∨ id = 81 ∨ id = 82))

def decode : List Nat → Option Frame
  | [tag, value] =>
    if tag = 1 ∧ value = 0 then some .prepare
    else if tag = 2 ∧ value ≤ 1 then some (.vote (decide (value = 1)))
    else if tag = 3 ∧ value ≤ 1 then some (.decision (decide (value = 1)))
    else none
  | _ => none

def finish (s : State) : State × Plan :=
  match s.p, s.q, s.r with
  | some p, some q, some r =>
    let yes := p && q && r
    ({ s with decision := some yes }, .decide yes)
  | _, _, _ => (s, .idle)

def recordVote (s : State) (sender : Nat) (yes : Bool) : State × Plan :=
  if s.started = true ∧ s.decision = none then
    if sender = 80 ∧ s.p = none then finish { s with p := some yes }
    else if sender = 81 ∧ s.q = none then finish { s with q := some yes }
    else if sender = 82 ∧ s.r = none then finish { s with r := some yes }
    else (s, .idle)
  else (s, .idle)

def receive (id : Nat) (willing : Bool) (s : State) (sender : Nat)
    (frame : Option Frame) : State × Plan :=
  match frame with
  | some (.vote yes) => if id = 67 then recordVote s sender yes else (s, .idle)
  | some .prepare =>
    if sender = 67 ∧ participant id ∧ s.decision = none
    then ({ s with started := true }, .vote willing)
    else (s, .idle)
  | some (.decision yes) =>
    if sender = 67 ∧ participant id ∧ s.started = true ∧ s.decision = none ∧ (yes = false ∨ willing = true)
    then ({ s with decision := some yes }, .report yes)
    else (s, .idle)
  | none => (s, .idle)

def onFrame (id : Nat) (willing : Bool) (s : State) (sender : Nat)
    (bytes : List Nat) : State × Plan :=
  receive id willing s sender (decode bytes)

def onTimer (id : Nat) (s : State) (token : Nat) : State × Plan :=
  if id = 67 ∧ token = 0 ∧ s.started = false
  then ({ s with started := true }, .prepare)
  else (s, .idle)

def voteAt (s : State) (id : Nat) : Option Bool :=
  if id = 80 then s.p else if id = 81 then s.q else if id = 82 then s.r else none

def collected (s : State) (outcome : Bool) : Prop :=
  ∃ p q r, s.p = some p ∧ s.q = some q ∧ s.r = some r ∧ outcome = (p && q && r)

theorem finish_slots (s : State) :
    (finish s).1.p = s.p ∧ (finish s).1.q = s.q ∧ (finish s).1.r = s.r := by
  unfold finish
  split <;> simp

theorem finish_started (s : State) : (finish s).1.started = s.started := by
  unfold finish
  split <;> rfl

theorem finish_spec (s : State) (openVote : s.decision = none) :
    (finish s).1.decision = none ∧ (finish s).2 = .idle ∨
      ∃ outcome, (finish s).1.decision = some outcome ∧ (finish s).2 = .decide outcome ∧
        collected (finish s).1 outcome := by
  unfold finish
  split
  · rename_i p q r hp hq hr
    exact .inr ⟨_, rfl, rfl, _, _, _, hp, hq, hr, rfl⟩
  · exact .inl ⟨openVote, rfl⟩

theorem record_vote_latched (s : State) (sender : Nat) (yes : Bool)
    (decided : s.decision = some outcome) : recordVote s sender yes = (s, .idle) := by
  simp [recordVote, decided]

theorem record_vote_slots (s : State) (sender : Nat) (yes : Bool) (owner : Nat) :
    voteAt (recordVote s sender yes).1 owner =
      if owner = sender ∧ participant owner ∧ s.started = true ∧ s.decision = none ∧ voteAt s owner = none
      then some yes else voteAt s owner := by
  unfold recordVote
  split
  · rename_i ready
    split
    · rename_i hp
      have slots := finish_slots { s with p := some yes }
      have senderEq := hp.1
      subst sender
      by_cases ownerP : owner = 80
      · subst owner
        simpa [participant, voteAt, ready.1, ready.2, hp.2] using slots.1
      · simp [voteAt, participant, ownerP, slots.2.1, slots.2.2]
    · rename_i notP
      split
      · rename_i hq
        have slots := finish_slots { s with q := some yes }
        have senderEq := hq.1
        subst sender
        by_cases ownerQ : owner = 81
        · subst owner
          simpa [participant, voteAt, ready.1, ready.2, hq.2] using slots.2.1
        · simp [voteAt, participant, ownerQ, slots.1, slots.2.2]
      · rename_i notQ
        split
        · rename_i hr
          have slots := finish_slots { s with r := some yes }
          have senderEq := hr.1
          subst sender
          by_cases ownerR : owner = 82
          · subst owner
            simpa [participant, voteAt, ready.1, ready.2, hr.2] using slots.2.2
          · simp [voteAt, participant, ownerR, slots.1, slots.2.1]
        · rename_i notR
          by_cases newVote : owner = sender ∧ participant owner ∧ s.started = true ∧
              s.decision = none ∧ voteAt s owner = none
          · obtain ⟨rfl, h, _, _, empty⟩ := newVote
            rcases h with rfl | rfl | rfl
            · exact (notP ⟨rfl, by simpa [voteAt] using empty⟩).elim
            · exact (notQ ⟨rfl, by simpa [voteAt] using empty⟩).elim
            · exact (notR ⟨rfl, by simpa [voteAt] using empty⟩).elim
          · simp [newVote]
  · rename_i notReady
    have blocked : ¬ (owner = sender ∧ participant owner ∧ s.started = true ∧
        s.decision = none ∧ voteAt s owner = none) :=
      fun h => notReady ⟨h.2.2.1, h.2.2.2.1⟩
    simp [blocked]

theorem record_vote_spec (s : State) (sender : Nat) (yes : Bool) :
    (recordVote s sender yes).1.decision = s.decision ∧ (recordVote s sender yes).2 = .idle ∨
      ∃ outcome, (recordVote s sender yes).1.decision = some outcome ∧
        (recordVote s sender yes).2 = .decide outcome ∧
        collected (recordVote s sender yes).1 outcome := by
  unfold recordVote
  split
  · rename_i ready
    split
    · simpa [ready.2] using (finish_spec { s with p := some yes } ready.2)
    · split
      · simpa [ready.2] using (finish_spec { s with q := some yes } ready.2)
      · split
        · simpa [ready.2] using (finish_spec { s with r := some yes } ready.2)
        · exact .inl ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩

theorem receive_decision_latched (id : Nat) (willing : Bool) (s : State)
    (sender : Nat) (frame : Option Frame) (decided : s.decision = some outcome) :
    receive id willing s sender frame = (s, .idle) := by
  cases frame with
  | none => rfl
  | some frame =>
    cases frame <;> simp [receive, decided, record_vote_latched s sender _ decided]

theorem invalid_frame_ignored (id : Nat) (willing : Bool) (s : State)
    (sender : Nat) (bytes : List Nat) (bad : decode bytes = none) :
    onFrame id willing s sender bytes = (s, .idle) := by
  simp [onFrame, bad, receive]

theorem duplicate_vote_ignored (s : State) (sender : Nat) (yes seen : Bool)
    (recorded : voteAt s sender = some seen) : recordVote s sender yes = (s, .idle) := by
  by_cases p : sender = 80
  · subst sender
    have taken : s.p = some seen := by simpa [voteAt] using recorded
    simp [recordVote, taken]
  · by_cases q : sender = 81
    · subst sender
      have taken : s.q = some seen := by simpa [voteAt] using recorded
      simp [recordVote, taken]
    · by_cases r : sender = 82
      · subst sender
        have taken : s.r = some seen := by simpa [voteAt] using recorded
        simp [recordVote, taken]
      · simp [recordVote, p, q, r]

theorem coordinator_receive (willing : Bool) (s : State) (sender : Nat) (frame : Option Frame) :
    receive 67 willing s sender frame =
      match frame with
      | some (.vote yes) => recordVote s sender yes
      | _ => (s, .idle) := by
  cases frame with
  | none => rfl
  | some frame => cases frame <;> simp [receive, participant]

theorem record_vote_preserves_decision (s : State) (sender : Nat) (yes outcome : Bool)
    (decided : s.decision = some outcome) :
    (recordVote s sender yes).1.decision = some outcome := by
  simp [record_vote_latched s sender yes decided, decided]

theorem receive_preserves_decision (id : Nat) (willing : Bool) (s : State) (sender : Nat)
    (frame : Option Frame) (outcome : Bool) (decided : s.decision = some outcome) :
    (receive id willing s sender frame).1.decision = some outcome := by
  simp [receive_decision_latched id willing s sender frame decided, decided]

theorem timer_preserves_state (id : Nat) (s : State) (token : Nat) :
    (onTimer id s token).1.p = s.p ∧ (onTimer id s token).1.q = s.q ∧
      (onTimer id s token).1.r = s.r ∧ (onTimer id s token).1.decision = s.decision := by
  unfold onTimer
  split <;> simp

theorem receive_vote_origin (id : Nat) (willing : Bool) (s : State) (sender : Nat)
    (frame : Option Frame) (yes : Bool) (sent : (receive id willing s sender frame).2 = .vote yes) :
    participant id ∧ yes = willing ∧ (receive id willing s sender frame).1.started = true := by
  cases frame with
  | none => simp [receive] at sent
  | some frame =>
    cases frame with
    | prepare =>
      simp only [receive] at sent ⊢
      split at sent
      · rename_i guard
        obtain rfl : willing = yes := by simpa using sent
        simp [guard]
      · simp at sent
    | vote ballot =>
      simp only [receive] at sent
      split at sent
      · rcases record_vote_spec s sender ballot with ⟨_, idle⟩ | ⟨v, _, decided, _⟩
        · simp [idle] at sent
        · simp [decided] at sent
      · simp at sent
    | decision outcome =>
      simp only [receive] at sent
      split at sent <;> simp at sent

theorem receive_decide_origin (id : Nat) (willing : Bool) (s : State) (sender : Nat)
    (frame : Option Frame) (yes : Bool) (sent : (receive id willing s sender frame).2 = .decide yes) :
    id = 67 ∧ (receive id willing s sender frame).1.decision = some yes := by
  cases frame with
  | none => simp [receive] at sent
  | some frame =>
    cases frame with
    | prepare =>
      simp only [receive] at sent
      split at sent <;> simp at sent
    | vote ballot =>
      simp only [receive] at sent ⊢
      split at sent
      · rename_i coord
        simp only [coord, if_true]
        rcases record_vote_spec s sender ballot with ⟨_, idle⟩ | ⟨v, decided, plan, _⟩
        · simp [idle] at sent
        · have eq : v = yes := by simpa [plan] using sent
          exact ⟨True.intro, decided.trans (congrArg some eq)⟩
      · simp at sent
    | decision outcome =>
      simp only [receive] at sent
      split at sent <;> simp at sent

theorem participant_decision_origin (id : Nat) (willing : Bool) (s : State) (sender : Nat)
    (frame : Option Frame) (outcome : Bool) (nonCoord : id ≠ 67)
    (decided : (receive id willing s sender frame).1.decision = some outcome) :
    s.decision = some outcome ∨
      sender = 67 ∧ frame = some (.decision outcome) ∧ participant id ∧ s.started = true := by
  cases frame with
  | none => exact .inl decided
  | some frame =>
    cases frame with
    | prepare =>
      simp only [receive] at decided
      split at decided <;> exact .inl decided
    | vote ballot =>
      simp [receive, nonCoord] at decided
      exact .inl decided
    | decision received =>
      simp only [receive] at decided
      split at decided
      · rename_i guard
        have same : received = outcome := by simpa using decided
        subst received
        exact .inr ⟨guard.1, rfl, guard.2.1, guard.2.2.1⟩
      · exact .inl decided

theorem receive_started_mono (id : Nat) (willing : Bool) (s : State) (sender : Nat)
    (frame : Option Frame) (started : s.started = true) :
    (receive id willing s sender frame).1.started = true := by
  cases frame with
  | none => exact started
  | some frame =>
    cases frame with
    | prepare =>
      simp only [receive]
      split <;> simp [started]
    | vote ballot =>
      simp only [receive]
      split
      · unfold recordVote
        split
        · split
          · simpa [finish_started] using started
          · split
            · simpa [finish_started] using started
            · split <;> simp [finish_started, started]
        · exact started
      · exact started
    | decision outcome =>
      simp only [receive]
      split <;> simp [started]

theorem timer_started_mono (id : Nat) (s : State) (token : Nat) (started : s.started = true) :
    (onTimer id s token).1.started = true := by
  simp [onTimer, started]

def encode : Frame → List Nat
  | .prepare => [1, 0]
  | .vote yes => [2, yes.toNat]
  | .decision yes => [3, yes.toNat]

theorem decode_encode (frame : Frame) : decode (encode frame) = some frame := by
  cases frame with
  | prepare => rfl
  | vote yes | decision yes => cases yes <;> rfl

def completeVotes (s : State) : Prop := s.p.isSome = true ∧ s.q.isSome = true ∧ s.r.isSome = true

theorem finish_complete (s : State) (available : completeVotes (finish s).1) :
    ∃ yes, (finish s).1.decision = some yes := by
  unfold finish at available ⊢
  split
  · exact ⟨_, rfl⟩
  · next noTriple =>
    rcases available with ⟨hp, hq, hr⟩
    cases p : s.p <;> cases q : s.q <;> cases r : s.r <;> simp_all

theorem record_vote_complete (s : State) (sender : Nat) (yes : Bool)
    (before : completeVotes s → ∃ outcome, s.decision = some outcome)
    (available : completeVotes (recordVote s sender yes).1) :
    ∃ outcome, (recordVote s sender yes).1.decision = some outcome := by
  revert available
  unfold recordVote
  split
  · split
    · exact finish_complete _
    · split
      · exact finish_complete _
      · split
        · exact finish_complete _
        · exact before
  · exact before

theorem record_vote_slot_latched (s : State) (sender : Nat) (yes : Bool) (peer : Nat)
    {old : Bool} (recorded : voteAt s peer = some old) :
    voteAt (recordVote s sender yes).1 peer = some old := by
  rw [record_vote_slots, recorded]
  simp

end TwoPhaseCommit
