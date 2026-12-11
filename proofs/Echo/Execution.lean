import Echo.Causal
import Echo.Provenance

namespace Echo.Execution

open Causal Trace

def consumedAt (log : Log) (time : Nat) (node : Node) : Option Consumed :=
  match log.events[time]? with
  | none => none
  | some event => if event.node = node then consumes (snapshot log time node) event.input else none

theorem consumedAt_event (log : Log) {time node : Nat} {response : Consumed}
    (consumed : consumedAt log time node = some response) :
    ∃ input, log.events[time]? = some ⟨node, input⟩ ∧
      consumes (snapshot log time node) input = some response := by
  cases recorded : log.events[time]? with
  | none => simp [consumedAt, recorded] at consumed
  | some event =>
    obtain ⟨receiver, input⟩ := event
    by_cases same : receiver = node
    · subst receiver
      exact ⟨input, rfl, by simpa [consumedAt, recorded] using consumed⟩
    · simp [consumedAt, recorded, same] at consumed

def WasConsumed (log : Log) (before : Nat) (node peer : Node) : Prop :=
  ∃ time < before, ∃ response, consumedAt log time node = some response ∧ response.peer = peer

private theorem consumed_succ (log : Log) (time : Nat) (node peer : Node) :
    WasConsumed log (time + 1) node peer ↔ WasConsumed log time node peer ∨
      ∃ response, consumedAt log time node = some response ∧ response.peer = peer := by
  constructor
  · rintro ⟨earlier, bound, response, observation, same⟩
    by_cases strict : earlier < time
    · exact Or.inl ⟨earlier, strict, response, observation, same⟩
    · have : earlier = time := by omega
      subst earlier
      exact Or.inr ⟨response, observation, same⟩
  · rintro (⟨earlier, strict, response, observation, same⟩ | ⟨response, observation, same⟩)
    · exact ⟨earlier, by omega, response, observation, same⟩
    · exact ⟨time, by omega, response, observation, same⟩

private theorem consume_implies_joined (log : Log) {time node : Nat} {response : Consumed}
    (consumed : consumedAt log time node = some response) : (snapshot log time node).joined = true := by
  obtain ⟨input, _, h⟩ := consumedAt_event log consumed
  have pending := consumed_requires_pending _ _ response h
  cases joined : (snapshot log time node).joined
  · have empty := ((snapshot_consistent log time node).1 joined).1
    simp [empty] at pending
  · rfl

private theorem notConsumed_while_fresh (log : Log) {time node peer : Nat}
    (fresh : (snapshot log time node).joined = false) : ¬ WasConsumed log (time + 1) node peer := by
  rintro ⟨earlier, order, response, observation, _⟩
  have joined := consume_implies_joined log observation
  have stillJoined := (snapshot_joined_parent log (show earlier ≤ time by omega) node joined).1
  rw [fresh] at stillJoined
  contradiction

/-- After joining, the operational wait set is exactly the fixed nonparent
neighbors from whom no valid response has been consumed yet. -/
theorem pending_iff (log : Log) {time : Nat} (bound : time ≤ log.events.length) (node peer : Node)
    (joined : (snapshot log time node).joined = true) :
    peer ∈ (snapshot log time node).pending ↔ peer ∈ log.neighbors node ∧
      (snapshot log time node).parent ≠ some peer ∧ ¬ WasConsumed log time node peer := by
  induction time with
  | zero => simp [snapshot, inbox, Trace.perform] at joined
  | succ time ih =>
    have existsEvent : time < log.events.length := by omega
    let event := log.events[time]
    have recorded : log.events[time]? = some event := List.getElem?_eq_getElem existsEvent
    have next := snapshot_next log recorded node
    by_cases same : event.node = node
    · simp only [same, if_true] at next
      cases previous : (snapshot log time node).joined with
      | false =>
        have joinedStep : (step (snapshot log time node) event.input).1.joined = true := next ▸ joined
        obtain ⟨_, first⟩ := Provenance.first_join_provenance _ _ previous joinedStep
        have newState : snapshot log (time + 1) node =
            (join (snapshot log time node) (snapshot log (time + 1) node).parent).1 := by
          simpa only [← next] using next.trans (congrArg Prod.fst first)
        have waits := join_waits_for (snapshot log time node) (snapshot log (time + 1) node).parent peer
        rw [← newState, snapshot_neighbors] at waits
        simpa [notConsumed_while_fresh log previous] using waits
      | true =>
        have keeps := step_joined_parent (snapshot log time node) event.input previous
        have old := ih (by omega) previous
        rw [next, keeps.2, consumed_succ, step_pending_after_join _ _ previous]
        cases taken : consumes (snapshot log time node) event.input with
        | none => simpa [consumedAt, recorded, same, taken] using old
        | some response =>
          simp [consumedAt, recorded, same, taken, old]
          grind
    · have unchanged : snapshot log (time + 1) node = snapshot log time node := by
        simpa [same] using next
      have previous : (snapshot log time node).joined = true := unchanged ▸ joined
      rw [consumed_succ, unchanged]
      simpa [consumedAt, recorded, same] using ih (by omega) previous

private def HasReply (log : Log) (node : Node) (response : Consumed) : Prop :=
  ∃ time < log.events.length, consumedAt log time node = some response

theorem reply_unique (log : Log) {node left right : Node} (leftInLog : left < log.events.length)
    (rightInLog : right < log.events.length) {first second : Consumed}
    (firstAt : consumedAt log left node = some first)
    (secondAt : consumedAt log right node = some second) (samePeer : first.peer = second.peer) :
    left = right ∧ first = second := by
  have noEarlier : ∀ {earlier later : Nat} {old new : Consumed}, later < log.events.length →
      consumedAt log earlier node = some old → consumedAt log later node = some new →
      old.peer = new.peer → ¬ earlier < later := by
    intro earlier later old new bound oldAt newAt same older
    obtain ⟨input, _, consumesNew⟩ := consumedAt_event log newAt
    have pending := consumed_requires_pending _ input new consumesNew
    have joined := consume_implies_joined log newAt
    have ⟨_, _, notConsumed⟩ := (pending_iff log (Nat.le_of_lt bound) node new.peer joined).mp pending
    exact notConsumed ⟨earlier, older, old, oldAt, same⟩
  have sameTime : left = right := by
    have notEarlier := noEarlier rightInLog firstAt secondAt samePeer
    have notLater := noEarlier leftInLog secondAt firstAt samePeer.symm
    exact Nat.le_antisymm (Nat.le_of_not_gt notLater) (Nat.le_of_not_gt notEarlier)
  subst right
  exact ⟨rfl, Option.some.inj (firstAt.symm.trans secondAt)⟩

/-- `reply` records accepted replies, with Echo precedence in the definition.
`reply_unique` proves the choice is never ambiguous. -/
noncomputable def reply (log : Log) (node peer : Node) : Option Network.Reply :=
  open Classical in
  if HasReply log node (.echo peer) then some .echo
  else if HasReply log node (.reject peer) then some .reject
  else none

theorem observed_echo_accepted (log : Log) {time node peer : Nat} (bound : time < log.events.length)
    (observation : consumedAt log time node = some (.echo peer)) : reply log node peer = some .echo := by
  have h : HasReply log node (.echo peer) := ⟨time, bound, observation⟩
  simp [reply, h]

theorem observed_reject_accepted (log : Log) {time node peer : Nat} (bound : time < log.events.length)
    (observation : consumedAt log time node = some (.reject peer)) : reply log node peer = some .reject := by
  have observed : HasReply log node (.reject peer) := ⟨time, bound, observation⟩
  have noEcho : ¬ HasReply log node (.echo peer) := by
    rintro ⟨earlier, earlierBound, echo⟩
    have different := (reply_unique log bound earlierBound observation echo rfl).2
    contradiction
  simp [reply, noEcho, observed]

theorem reply_any_iff (log : Log) (node peer : Node) :
    (∃ r, reply log node peer = some r) ↔ WasConsumed log log.events.length node peer := by
  classical
  have observes : WasConsumed log log.events.length node peer ↔
      HasReply log node (.echo peer) ∨ HasReply log node (.reject peer) := by
    constructor
    · rintro ⟨time, bound, response, matched, sender⟩
      cases response with
      | echo a => cases sender; exact Or.inl ⟨time, bound, matched⟩
      | reject a => cases sender; exact Or.inr ⟨time, bound, matched⟩
    · rintro (⟨time, bound, matched⟩ | ⟨time, bound, matched⟩)
      · exact ⟨time, bound, .echo peer, matched, rfl⟩
      · exact ⟨time, bound, .reject peer, matched, rfl⟩
  rw [observes]
  by_cases echo : HasReply log node (.echo peer) <;>
    by_cases reject : HasReply log node (.reject peer) <;> simp [reply, echo, reject]

theorem complete_iff (log : Log) {node : Node} :
    (final log node).complete = true ↔ (final log node).joined = true ∧
      ∀ peer, peer ∈ log.neighbors node → (final log node).parent ≠ some peer →
        ∃ r, reply log node peer = some r := by
  constructor
  · intro complete
    have joined := snapshot_joined_of_complete log log.events.length node complete
    refine ⟨joined, ?_⟩
    intro peer configured notParent
    rw [reply_any_iff]
    by_cases received : WasConsumed log log.events.length node peer
    · exact received
    · have waiting := (pending_iff log (Nat.le_refl _) node peer joined).mpr
        ⟨configured, notParent, received⟩
      have empty := ((snapshot_consistent log log.events.length node).2 joined).mp complete
      simp [empty] at waiting
  · rintro ⟨joined, allReplies⟩
    apply ((snapshot_consistent log log.events.length node).2 joined).mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro peer waiting
    have ⟨configured, notParent, notReceived⟩ :=
      (pending_iff log (Nat.le_refl _) node peer joined).mp waiting
    exact notReceived ((reply_any_iff log node peer).mp (allReplies peer configured notParent))

private theorem echo_observation (log : Log) {node peer : Node}
    (accepted : reply log node peer = some .echo) : HasReply log node (.echo peer) := by
  classical
  by_cases echo : HasReply log node (.echo peer)
  · exact echo
  · by_cases reject : HasReply log node (.reject peer) <;> simp [reply, echo, reject] at accepted

private theorem reject_observation (log : Log) {node peer : Node}
    (accepted : reply log node peer = some .reject) : HasReply log node (.reject peer) := by
  classical
  by_cases echo : HasReply log node (.echo peer)
  · simp [reply, echo] at accepted
  · by_cases reject : HasReply log node (.reject peer)
    · exact reject
    · simp [reply, echo, reject] at accepted

theorem echo_cause (log : Log) (authentic : log.Authentic) {node peer : Node}
    (accepted : reply log node peer = some .echo) :
    (final log peer).complete = true ∧ (final log peer).parent = some node := by
  obtain ⟨time, bound, consumed⟩ := echo_observation log accepted
  obtain ⟨input, received, observation⟩ := consumedAt_event log consumed
  obtain ⟨receiveInput, _, _⟩ := (consumes_echo_iff _ _ _).mp observation
  subst input
  obtain ⟨earlier, input, order, sentAt, sent⟩ := authentic received
  have originExists : ∃ payload, Provenance.SendCause (snapshot log earlier peer)
      (step (snapshot log earlier peer) input).1 node 2 payload :=
    ⟨peer, Provenance.send_provenance _ _ _ _ _ sent⟩
  obtain ⟨payload, origin⟩ := originExists
  cases origin with
  | echo _ done _ parent =>
    have after : snapshot log (earlier + 1) peer = (step (snapshot log earlier peer) input).1 := by
      simpa using snapshot_next log sentAt peer
    have completeAfter : (snapshot log (earlier + 1) peer).complete = true := after ▸ done
    have finalDone := snapshot_complete log (show earlier + 1 ≤ log.events.length by omega) peer completeAfter
    have finalParent := (snapshot_joined_parent log (show earlier + 1 ≤ log.events.length by omega) peer
      (snapshot_joined_of_complete log (earlier + 1) peer completeAfter)).2
    exact ⟨finalDone, finalParent.trans (after ▸ parent)⟩

theorem reject_cause (log : Log) (authentic : log.Authentic) (rootParent : (final log 65).parent = none)
    {node peer : Node} (accepted : reply log node peer = some .reject) :
    ((final log peer).joined = true ∨ peer = 65) ∧ (final log peer).parent ≠ some node := by
  obtain ⟨time, bound, consumed⟩ := reject_observation log accepted
  obtain ⟨input, received, observation⟩ := consumedAt_event log consumed
  obtain ⟨receiveInput, _, _⟩ := (consumes_reject_iff _ _ _).mp observation
  subst input
  obtain ⟨earlier, input, order, sentAt, sent⟩ := authentic received
  have originExists : ∃ payload, Provenance.SendCause (snapshot log earlier peer)
      (step (snapshot log earlier peer) input).1 node 3 payload :=
    ⟨peer, Provenance.send_provenance _ _ _ _ _ sent⟩
  obtain ⟨payload, origin⟩ := originExists
  cases origin with
  | reject participates notParent _ =>
    rcases participates with joined | root
    · have after : snapshot log (earlier + 1) peer = (step (snapshot log earlier peer) input).1 := by
        simpa using snapshot_next log sentAt peer
      have joinedAfter : (snapshot log (earlier + 1) peer).joined = true :=
        after ▸ (step_joined_parent _ _ joined).1
      obtain ⟨finalJoined, finalParent⟩ := snapshot_joined_parent log
        (show earlier + 1 ≤ log.events.length by omega) peer joinedAfter
      refine ⟨Or.inl finalJoined, fun h => notParent ?_⟩
      rw [← after, ← finalParent]
      exact h
    · have isRoot : peer = 65 := (snapshot_id log earlier peer).symm.trans root
      subst peer
      exact ⟨Or.inr rfl, by simp [rootParent]⟩

theorem observed_report_is_root (log : Log) {time node : Nat} {input : Input}
    (bound : time < log.events.length) (recorded : log.events[time]? = some ⟨node, input⟩)
    (reported : Action.report ∈ (step (snapshot log time node) input).2) :
    node = 65 ∧ (final log 65).complete = true := by
  have report := Provenance.report_provenance _ _ reported
  have next := snapshot_after_event log recorded
  have complete : (snapshot log (time + 1) node).complete = true := next ▸ report.complete
  have persists := snapshot_complete log (Nat.succ_le_of_lt bound) node complete
  have joined := snapshot_joined_of_complete log (time + 1) node complete
  have ⟨finalJoined, parentStable⟩ := snapshot_joined_parent log (Nat.succ_le_of_lt bound) node joined
  by_cases root : node = 65
  · subst node
    exact ⟨rfl, persists⟩
  · obtain ⟨peer, parent⟩ := joined_nonroot_parent log finalJoined root
    have noParent : (final log node).parent = none := parentStable.trans (next ▸ report.noParent)
    rw [noParent] at parent
    contradiction

private theorem finish_children (s : State) : (finish s).1.children = s.children := by
  simp only [finish]
  split <;> rfl

private theorem step_child_iff (s : State) (input : Input) (child : Node) :
    child ∈ (step s input).1.children ↔
      child ∈ s.children ∨ consumes s input = some (.echo child) := by
  cases input with
  | timer token =>
    simp only [step, Echo.timer, consumes]
    split <;> simp [join, finish_children]
  | receive peer bytes =>
    simp only [step, Echo.receive, consumes]
    cases reception s.id s.joined (s.parent == some peer) (s.neighbors.contains peer)
        (s.pending.contains peer) peer bytes <;>
      simp [applyReception, join, resolve, finish_children, eq_comm]

private theorem children_iff_history (log : Log) {time : Nat} (bound : time ≤ log.events.length)
    (node child : Node) : child ∈ (snapshot log time node).children ↔
      ∃ earlier < time, consumedAt log earlier node = some (.echo child) := by
  induction time with
  | zero => simp [snapshot, inbox, Trace.perform]
  | succ time ih =>
    have canRead : time < log.events.length := by omega
    let event := log.events[time]
    have recorded : log.events[time]? = some event := List.getElem?_eq_getElem canRead
    have next := snapshot_next log recorded node
    have nextHistory : (∃ earlier < time + 1, consumedAt log earlier node = some (.echo child)) ↔
        (∃ earlier < time, consumedAt log earlier node = some (.echo child)) ∨
          consumedAt log time node = some (.echo child) := by
      constructor
      · rintro ⟨earlier, order, observation⟩
        by_cases strictly : earlier < time
        · exact .inl ⟨earlier, strictly, observation⟩
        · have : earlier = time := by omega
          subst earlier
          exact .inr observation
      · rintro (⟨earlier, order, observation⟩ | now)
        · exact ⟨earlier, by omega, observation⟩
        · exact ⟨time, by omega, now⟩
    rw [next, nextHistory]
    by_cases same : event.node = node
    · simp [same, step_child_iff, ih (by omega), consumedAt, recorded]
    · simp [same, ih (by omega), consumedAt, recorded]

/-- The recorded child set is exactly the peers whose Echo replies were consumed. -/
theorem final_child_iff (log : Log) (node child : Node) :
    child ∈ (final log node).children ↔ reply log node child = some .echo := by
  rw [final, children_iff_history log (Nat.le_refl _) node child]
  constructor
  · rintro ⟨time, bound, observation⟩
    exact observed_echo_accepted log bound observation
  · exact echo_observation log

end Echo.Execution
