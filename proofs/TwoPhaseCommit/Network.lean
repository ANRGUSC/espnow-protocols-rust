import TwoPhaseCommit.Spec

namespace TwoPhaseCommit

structure Message where
  sender : Nat
  recipient : Nat
  frame : Frame
  deriving DecidableEq, Repr

def outgoing (id : Nat) : Plan → List Message
  | .prepare => [⟨id, 80, .prepare⟩, ⟨id, 81, .prepare⟩, ⟨id, 82, .prepare⟩]
  | .vote yes => [⟨id, 67, .vote yes⟩]
  | .decide yes => [⟨id, 80, .decision yes⟩, ⟨id, 81, .decision yes⟩, ⟨id, 82, .decision yes⟩]
  | _ => []

structure World where
  nodes : Nat → State
  sent : List Message

def initial : World := ⟨fun _ => fresh, []⟩

def World.apply (w : World) (id : Nat) (result : State × Plan) : World :=
  ⟨fun node => if node = id then result.1 else w.nodes node, outgoing id result.2 ++ w.sent⟩

def tick (w : World) (id token : Nat) : World :=
  w.apply id (onTimer id (w.nodes id) token)

def deliver (w : World) (consent : Nat → Bool) (message : Message) : World :=
  w.apply message.recipient
    (receive message.recipient (consent message.recipient) (w.nodes message.recipient)
      message.sender (some message.frame))

/-- Every delivered frame is an earlier send. Holding the send history permits
loss, duplication, delay, and reordering. The consent function and node state
are retained throughout one transaction. -/
inductive Reachable (consent : Nat → Bool) : World → Prop
  | start : Reachable consent initial
  | timer {w : World} {node token : Nat} : Reachable consent w → Reachable consent (tick w node token)
  | receipt {w : World} {message : Message} : Reachable consent w → message ∈ w.sent →
      Reachable consent (deliver w consent message)

private theorem outgoing_vote (id : Nat) (plan : Plan) {message : Message} {yes : Bool}
    (sent : message ∈ outgoing id plan) (frame : message.frame = .vote yes) :
    plan = .vote yes ∧ message.sender = id ∧ message.recipient = 67 := by
  cases plan <;> simp [outgoing] at sent <;> grind

private theorem outgoing_decision (id : Nat) (plan : Plan) {message : Message} {yes : Bool}
    (sent : message ∈ outgoing id plan) (frame : message.frame = .decision yes) :
    plan = .decide yes ∧ message.sender = id ∧ participant message.recipient := by
  cases plan <;> simp [outgoing] at sent <;> grind [participant]

private structure Sound (consent : Nat → Bool) (w : World) : Prop where
  votes : ∀ {id yes}, voteAt (w.nodes 67) id = some yes → participant id ∧ yes = consent id
  outcome : ∀ {yes}, (w.nodes 67).decision = some yes → collected (w.nodes 67) yes
  decisions : ∀ {id yes}, id ≠ 67 → (w.nodes id).decision = some yes →
    (w.nodes 67).decision = some yes
  sentVotes : ∀ {message yes}, message ∈ w.sent → message.frame = .vote yes →
    participant message.sender ∧ message.recipient = 67 ∧ yes = consent message.sender ∧
      (w.nodes message.sender).started = true
  sentDecisions : ∀ {message yes}, message ∈ w.sent → message.frame = .decision yes →
    message.sender = 67 ∧ participant message.recipient ∧ (w.nodes 67).decision = some yes

private theorem initial_sound (consent : Nat → Bool) : Sound consent initial where
  votes := by intro id yes h; simp [initial, fresh, voteAt] at h
  outcome := by intro yes h; simp [initial, fresh] at h
  decisions := by intro id yes nonCoord h; simp [initial, fresh] at h
  sentVotes := by intro message yes h; simp [initial] at h
  sentDecisions := by intro message yes h; simp [initial] at h

private theorem sound_apply {consent : Nat → Bool} {w : World} (sound : Sound consent w)
    (id : Nat) (result : State × Plan)
    (keepDecision : ∀ yes, (w.nodes id).decision = some yes → result.1.decision = some yes)
    (keepStarted : (w.nodes id).started = true → result.1.started = true)
    (safeVotes : id = 67 → ∀ peer yes, voteAt result.1 peer = some yes → participant peer ∧ yes = consent peer)
    (safeOutcome : id = 67 → ∀ yes, result.1.decision = some yes → collected result.1 yes)
    (safeParticipant : id ≠ 67 → ∀ yes, result.1.decision = some yes → (w.nodes 67).decision = some yes)
    (safeVotePlan : ∀ yes, result.2 = .vote yes →
      participant id ∧ yes = consent id ∧ result.1.started = true)
    (safeDecidePlan : ∀ yes, result.2 = .decide yes → id = 67 ∧ result.1.decision = some yes) :
    Sound consent (w.apply id result) := by
  have coordKeep (yes : Bool) (old : (w.nodes 67).decision = some yes) :
      ((w.apply id result).nodes 67).decision = some yes := by
    by_cases coord : id = 67
    · subst id
      simpa [World.apply] using keepDecision yes old
    · simpa [World.apply, Ne.symm coord] using old
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro peer yes accepted
    by_cases coord : id = 67
    · subst id
      exact safeVotes rfl peer yes (by simpa [World.apply] using accepted)
    · exact sound.votes (by simpa [World.apply, Ne.symm coord] using accepted)
  · intro yes accepted
    by_cases coord : id = 67
    · subst id
      simpa [World.apply] using safeOutcome rfl yes (by simpa [World.apply] using accepted)
    · simpa [World.apply, Ne.symm coord] using
        sound.outcome (by simpa [World.apply, Ne.symm coord] using accepted)
  · intro peer yes nonCoord accepted
    apply coordKeep
    by_cases self : peer = id
    · subst peer
      exact safeParticipant nonCoord yes (by simpa [World.apply] using accepted)
    · exact sound.decisions nonCoord (by simpa [World.apply, self] using accepted)
  · intro message yes sent frame
    change message ∈ outgoing id result.2 ++ w.sent at sent
    rcases List.mem_append.mp sent with new | old
    · obtain ⟨plan, actor, toCoord⟩ := outgoing_vote id result.2 new frame
      obtain ⟨configured, value, started⟩ := safeVotePlan yes plan
      simpa [actor, World.apply] using And.intro configured (And.intro toCoord (And.intro value started))
    · obtain ⟨configured, toCoord, value, started⟩ := sound.sentVotes old frame
      refine ⟨configured, toCoord, value, ?_⟩
      by_cases self : message.sender = id
      · simpa [World.apply, self] using keepStarted (self ▸ started)
      · simpa [World.apply, self] using started
  · intro message yes sent frame
    change message ∈ outgoing id result.2 ++ w.sent at sent
    rcases List.mem_append.mp sent with new | old
    · obtain ⟨plan, actor, toPeer⟩ := outgoing_decision id result.2 new frame
      obtain ⟨coord, value⟩ := safeDecidePlan yes plan
      refine ⟨actor.trans coord, toPeer, ?_⟩
      simpa [World.apply, coord] using value
    · obtain ⟨actor, toPeer, decision⟩ := sound.sentDecisions old frame
      exact ⟨actor, toPeer, coordKeep yes decision⟩

private theorem sound_tick {consent : Nat → Bool} {w : World} (sound : Sound consent w)
    (id token : Nat) : Sound consent (tick w id token) := by
  let s := w.nodes id
  have state := timer_preserves_state id s token
  have plans : (onTimer id s token).2 = .idle ∨ (onTimer id s token).2 = .prepare := by
    unfold onTimer
    split <;> simp
  refine sound_apply sound id (onTimer id s token)
    (fun yes old => state.2.2.2.trans old) (timer_started_mono id s token) ?_ ?_ ?_ ?_ ?_
  · intro coord peer yes vote
    subst id
    simp only [voteAt, state.1, state.2.1, state.2.2.1] at vote
    exact sound.votes vote
  · intro coord yes decision
    subst id
    simpa only [collected, state.1, state.2.1, state.2.2.1] using
      sound.outcome (state.2.2.2.symm.trans decision)
  · intro nonCoord yes decision
    exact sound.decisions nonCoord (state.2.2.2.symm.trans decision)
  · intro yes plan
    rcases plans with idle | prepare <;> simp_all
  · intro yes plan
    rcases plans with idle | prepare <;> simp_all

private theorem sound_deliver {consent : Nat → Bool} {w : World} (sound : Sound consent w)
    (message : Message) (sent : message ∈ w.sent) : Sound consent (deliver w consent message) := by
  let id := message.recipient
  let s := w.nodes id
  let frame := some message.frame
  let step := receive id (consent id) s message.sender frame
  refine sound_apply sound id step (receive_preserves_decision id (consent id) s message.sender frame)
    (receive_started_mono id (consent id) s message.sender frame) ?_ ?_ ?_ ?_ ?_
  · intro coord peer yes vote
    have vote' : voteAt (receive 67 (consent id) (w.nodes 67) message.sender (some message.frame)).1 peer =
        some yes := by simpa only [step, s, coord, frame] using vote
    rw [coordinator_receive] at vote'
    cases h : message.frame with
    | prepare | decision => exact sound.votes (by simpa [h] using vote')
    | vote ballot =>
      simp only [h] at vote'
      rw [record_vote_slots] at vote'
      split at vote'
      · rename_i stored
        have actual := sound.sentVotes sent h
        have recorded : ballot = yes := by simpa using vote'
        exact ⟨stored.2.1, recorded.symm.trans (by simpa [stored.1] using actual.2.2.1)⟩
      · exact sound.votes vote'
  · intro coord yes decision
    have decision' : (receive 67 (consent id) (w.nodes 67) message.sender (some message.frame)).1.decision =
        some yes := by simpa only [step, s, coord, frame] using decision
    have goalSame : step = receive 67 (consent id) (w.nodes 67) message.sender (some message.frame) := by
      simp only [step, s, frame, coord]
    rw [goalSame, coordinator_receive]
    rw [coordinator_receive] at decision'
    cases h : message.frame with
    | prepare | decision => exact sound.outcome (by simpa [h] using decision')
    | vote ballot =>
      simp only [h] at decision'
      rcases record_vote_spec (w.nodes 67) message.sender ballot with ⟨preserved, _⟩ |
        ⟨outcome, decided, _, all⟩
      · have retained : (w.nodes 67).decision = some yes := preserved.symm.trans decision'
        simpa [h, record_vote_latched (w.nodes 67) message.sender ballot retained] using
          sound.outcome retained
      · have hOutcome : outcome = yes := by simpa [decided] using decision'
        simpa [h, hOutcome] using all
  · intro nonCoord yes decision
    rcases participant_decision_origin id (consent id) s message.sender frame yes nonCoord decision with old | new
    · exact sound.decisions nonCoord old
    · obtain ⟨_, frameIs, _, _⟩ := new
      exact (sound.sentDecisions sent (by simpa [frame] using frameIs)).2.2
  · exact receive_vote_origin id (consent id) s message.sender frame
  · exact receive_decide_origin id (consent id) s message.sender frame

private theorem reachable_sound {consent : Nat → Bool} {w : World} (history : Reachable consent w) :
    Sound consent w := by
  induction history with
  | start => exact initial_sound consent
  | timer _ ih => exact sound_tick ih _ _
  | receipt _ sent ih => exact sound_deliver ih _ sent

/-- Every decision is the coordinator's decision in the same execution. -/
theorem decision_agreement_with_coordinator {consent : Nat → Bool} {w : World}
    (history : Reachable consent w) {id : Nat} {yes : Bool} (decision : (w.nodes id).decision = some yes) :
    (w.nodes 67).decision = some yes := by
  by_cases coord : id = 67
  · simpa [coord] using decision
  · exact (reachable_sound history).decisions coord decision

theorem agreement {consent : Nat → Bool} {w : World} (history : Reachable consent w)
    {a b : Nat} {left right : Bool} (one : (w.nodes a).decision = some left)
    (two : (w.nodes b).decision = some right) : left = right :=
  Option.some.inj ((decision_agreement_with_coordinator history one).symm.trans
    (decision_agreement_with_coordinator history two))

/-- Commit requires a genuine YES from each configured participant. -/
theorem commit_requires_all_yes {consent : Nat → Bool} {w : World} (history : Reachable consent w)
    {id : Nat} (commit : (w.nodes id).decision = some true) (peer : Nat)
    (configured : participant peer) :
    voteAt (w.nodes 67) peer = some true ∧ consent peer = true := by
  have sound := reachable_sound history
  obtain ⟨p, q, r, hp, hq, hr, unanimous⟩ :=
    sound.outcome (decision_agreement_with_coordinator history commit)
  have yeses : p = true ∧ q = true ∧ r = true := by
    simpa only [Bool.and_eq_true, and_assoc] using unanimous.symm
  have recorded : voteAt (w.nodes 67) peer = some true := by
    rcases configured with rfl | rfl | rfl <;> simp [voteAt, hp, hq, hr, yeses.1, yeses.2.1, yeses.2.2]
  exact ⟨recorded, (sound.votes recorded).2.symm⟩

theorem coordinator_complete_when_all_votes_recorded {consent : Nat → Bool} {w : World}
    (history : Reachable consent w) :
    completeVotes (w.nodes 67) → ∃ yes, (w.nodes 67).decision = some yes := by
  induction history with
  | start => simp [initial, fresh, completeVotes]
  | @timer before id token _ ih =>
    by_cases coord : id = 67
    · subst id
      have same := timer_preserves_state 67 (before.nodes 67) token
      simpa [tick, World.apply, completeVotes, same.1, same.2.1, same.2.2.1, same.2.2.2] using
        (show completeVotes (before.nodes 67) → ∃ yes, (before.nodes 67).decision = some yes from ih)
    · simpa [tick, World.apply, Ne.symm coord] using ih
  | @receipt before message _ _ ih =>
    by_cases coord : message.recipient = 67
    · simp only [deliver, World.apply, coord, coordinator_receive]
      cases message.frame with
      | prepare | decision => exact ih
      | vote ballot => exact record_vote_complete (before.nodes 67) message.sender ballot ih
    · simpa [deliver, World.apply, Ne.symm coord] using ih

/-- A finite suffix built from the same event relation as a fresh execution. -/
inductive Extends (consent : Nat → Bool) (first : World) : World → Prop
  | empty : Extends consent first first
  | timer {w : World} {node token : Nat} : Extends consent first w →
      Extends consent first (tick w node token)
  | receipt {w : World} {message : Message} : Extends consent first w → message ∈ w.sent →
      Extends consent first (deliver w consent message)

theorem Extends.vote_retained {consent : Nat → Bool} {first last : World}
    (suffix : Extends consent first last) (peer : Nat) (yes : Bool)
    (recorded : voteAt (first.nodes 67) peer = some yes) : voteAt (last.nodes 67) peer = some yes := by
  induction suffix with
  | empty => exact recorded
  | @timer before id token _ ih =>
    by_cases coord : id = 67
    · subst id
      have same := timer_preserves_state 67 (before.nodes 67) token
      simpa [tick, World.apply, voteAt, same.1, same.2.1, same.2.2.1] using ih
    · simpa [tick, World.apply, Ne.symm coord] using ih
  | @receipt before message _ _ ih =>
    by_cases coord : message.recipient = 67
    · simp only [deliver, World.apply, coord, coordinator_receive]
      cases message.frame with
      | prepare | decision => exact ih
      | vote ballot => exact record_vote_slot_latched (before.nodes 67) message.sender ballot peer ih
    · simpa [deliver, World.apply, Ne.symm coord] using ih

theorem Extends.decision_retained {consent : Nat → Bool} {first last : World}
    (suffix : Extends consent first last) (node : Nat) (yes : Bool)
    (recorded : (first.nodes node).decision = some yes) : (last.nodes node).decision = some yes := by
  induction suffix with
  | empty => exact recorded
  | @timer before id token _ ih =>
    by_cases self : node = id
    · subst id
      simpa [tick, World.apply, (timer_preserves_state node (before.nodes node) token).2.2.2] using ih
    · simpa [tick, World.apply, self] using ih
  | @receipt before message _ _ ih =>
    by_cases self : node = message.recipient
    · subst node
      simpa [deliver, World.apply] using
        (receive_preserves_decision message.recipient (consent message.recipient)
          (before.nodes message.recipient) message.sender (some message.frame) yes ih)
    · simpa [deliver, World.apply, self] using ih

theorem deliver_vote_records {consent : Nat → Bool} {w : World} (history : Reachable consent w)
    {peer : Nat} {yes : Bool} (sent : Message.mk peer 67 (.vote yes) ∈ w.sent)
    (started : (w.nodes 67).started = true) :
    voteAt ((deliver w consent ⟨peer, 67, .vote yes⟩).nodes 67) peer = some yes := by
  have sound := reachable_sound history
  have actual := sound.sentVotes sent (show (Message.mk peer 67 (.vote yes)).frame = .vote yes from rfl)
  change voteAt (recordVote (w.nodes 67) peer yes).1 peer = some yes
  cases slot : voteAt (w.nodes 67) peer with
  | some old =>
    have agree : old = yes := (sound.votes slot).2.trans actual.2.2.1.symm
    subst old
    exact record_vote_slot_latched (w.nodes 67) peer yes peer slot
  | none =>
    have openVote : (w.nodes 67).decision = none := by
      cases decision : (w.nodes 67).decision with
      | none => rfl
      | some outcome =>
        obtain ⟨p, q, r, hp, hq, hr, _⟩ := sound.outcome decision
        have configured : participant peer := actual.1
        rcases configured with rfl | rfl | rfl <;> simp [voteAt, hp, hq, hr] at slot
    rw [record_vote_slots]
    simp [actual.1, started, openVote, slot]

theorem deliver_decision_applies {consent : Nat → Bool} {w : World} (history : Reachable consent w)
    {peer : Nat} {yes : Bool} (sent : Message.mk 67 peer (.decision yes) ∈ w.sent)
    (started : (w.nodes peer).started = true) :
    ((deliver w consent ⟨67, peer, .decision yes⟩).nodes peer).decision = some yes := by
  have sound := reachable_sound history
  have ⟨_, configured, outcome⟩ :=
    sound.sentDecisions sent (show (Message.mk 67 peer (.decision yes)).frame = .decision yes from rfl)
  simp only [deliver, World.apply]
  cases decision : (w.nodes peer).decision with
  | some old =>
    have same := agreement history decision outcome
    subst old
    exact receive_preserves_decision peer (consent peer) (w.nodes peer) 67 (some (.decision yes)) yes decision
  | none =>
    have allowed : yes = false ∨ consent peer = true := by
      cases yes with
      | false => exact .inl rfl
      | true => exact .inr (commit_requires_all_yes history outcome peer configured).2
    simp [receive, configured, started, decision, allowed]

def VoteArrived (consent : Nat → Bool) (last : World) (peer : Nat) : Prop :=
  ∃ before yes, Reachable consent before ∧ (before.nodes 67).started = true ∧
    Message.mk peer 67 (.vote yes) ∈ before.sent ∧
    Extends consent (deliver before consent ⟨peer, 67, .vote yes⟩) last

def DecisionArrived (consent : Nat → Bool) (last : World) (peer : Nat) (yes : Bool) : Prop :=
  ∃ before, Reachable consent before ∧ (before.nodes peer).started = true ∧
    Message.mk 67 peer (.decision yes) ∈ before.sent ∧
    Extends consent (deliver before consent ⟨67, peer, .decision yes⟩) last

/-- Completion requires service of the votes at the running coordinator and
service of its decision at each prepared participant. -/
theorem serviced_transaction_finishes {consent : Nat → Bool} {last : World}
    (history : Reachable consent last)
    (votes : ∀ peer, participant peer → VoteArrived consent last peer)
    (decisions : ∀ yes, (last.nodes 67).decision = some yes →
      ∀ peer, participant peer → DecisionArrived consent last peer yes) :
    ∃ yes, (last.nodes 67).decision = some yes ∧ ∀ peer, participant peer →
      (last.nodes peer).decision = some yes := by
  have recorded (peer : Nat) (configured : participant peer) :
      ∃ yes, voteAt (last.nodes 67) peer = some yes := by
    obtain ⟨before, yes, earlier, started, sent, suffix⟩ := votes peer configured
    exact ⟨yes, suffix.vote_retained peer yes (deliver_vote_records earlier sent started)⟩
  obtain ⟨p, hp⟩ := recorded 80 (.inl rfl)
  obtain ⟨q, hq⟩ := recorded 81 (.inr (.inl rfl))
  obtain ⟨r, hr⟩ := recorded 82 (.inr (.inr rfl))
  simp [voteAt] at hp hq hr
  have ready : completeVotes (last.nodes 67) := by simp [completeVotes, hp, hq, hr]
  obtain ⟨yes, outcome⟩ := coordinator_complete_when_all_votes_recorded history ready
  refine ⟨yes, outcome, ?_⟩
  intro peer configured
  obtain ⟨before, earlier, started, sent, suffix⟩ := decisions yes outcome peer configured
  exact suffix.decision_retained peer yes (deliver_decision_applies earlier sent started)

private def demoConsent (_ : Nat) : Bool := true

private def demoStart : World := tick initial 67 0
private def demoP : World := deliver demoStart demoConsent ⟨67, 80, .prepare⟩
private def demoQ : World := deliver demoP demoConsent ⟨67, 81, .prepare⟩
private def demoR : World := deliver demoQ demoConsent ⟨67, 82, .prepare⟩
private def demoOne : World := deliver demoR demoConsent ⟨80, 67, .vote true⟩
private def demoTwo : World := deliver demoOne demoConsent ⟨81, 67, .vote true⟩

private theorem demoTwo_reachable : Reachable demoConsent demoTwo :=
  .receipt (.receipt (.receipt (.receipt (.receipt (.timer .start) (by decide)) (by decide))
    (by decide)) (by decide)) (by decide)

/-- All participants responded YES, but the coordinator cannot resolve
the transaction if R's genuine vote is never delivered. -/
theorem lost_vote_can_block :
    ∃ w, Reachable (fun _ => true) w ∧ Message.mk 82 67 (.vote true) ∈ w.sent ∧
      (w.nodes 67).p = some true ∧ (w.nodes 67).q = some true ∧ (w.nodes 67).r = none ∧
      (w.nodes 67).decision = none :=
  ⟨demoTwo, demoTwo_reachable, by decide, by decide, by decide, by decide, by decide⟩

private def demoThree : World := deliver demoTwo demoConsent ⟨82, 67, .vote true⟩
private def demoDoneP : World := deliver demoThree demoConsent ⟨67, 80, .decision true⟩
private def demoDoneQ : World := deliver demoDoneP demoConsent ⟨67, 81, .decision true⟩
private def demoDoneR : World := deliver demoDoneQ demoConsent ⟨67, 82, .decision true⟩

theorem delivered_yes_votes_commit :
    ∃ w, Reachable (fun _ => true) w ∧ (w.nodes 67).decision = some true ∧
      (w.nodes 80).decision = some true ∧ (w.nodes 81).decision = some true ∧
      (w.nodes 82).decision = some true :=
  ⟨demoDoneR, .receipt (.receipt (.receipt (.receipt demoTwo_reachable (by decide)) (by decide))
    (by decide)) (by decide), by decide, by decide, by decide, by decide⟩

end TwoPhaseCommit
