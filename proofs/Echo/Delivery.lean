import Echo.Execution

namespace Echo.Delivery

open Causal Trace Execution

/-- A finite prefix in which the root timer was handled and every emitted wire
request has a later matching receive event. The same action can be delivered
more than once. This is a sufficient service premise for progress. -/
structure Serviced (log : Log) : Prop where
  start : ∃ time : Nat, log.events[time]? = some (Event.mk 65 (.timer 0))
  wire : ∀ {earlier source input destination bytes},
    log.events[earlier]? = some ⟨source, input⟩ →
    .send destination bytes ∈ (step (snapshot log earlier source) input).2 →
    ∃ later, earlier < later ∧ log.events[later]? = some ⟨destination, .receive source bytes⟩

private theorem recorded_in_log {log : Log} {time : Nat} {event : Event}
    (recorded : log.events[time]? = some event) : time < log.events.length := by
  by_cases inLog : time < log.events.length
  · exact inLog
  · simp [List.getElem?_eq_none (Nat.le_of_not_gt inLog)] at recorded

private theorem root_started (log : Log) (serviced : Serviced log) : (final log 65).joined = true := by
  obtain ⟨time, recorded⟩ := serviced.start
  have bound := recorded_in_log recorded
  have order : time + 1 ≤ log.events.length := by omega
  apply (snapshot_joined_parent log order 65 ?_).1
  rw [snapshot_after_event log recorded]
  cases previous : (snapshot log time 65).joined with
  | true => exact (step_joined_parent _ _ previous).1
  | false => simp [step, timer, snapshot_id, previous, Provenance.join_joined]

private theorem explore_arrived (log : Log) (serviced : Serviced log) {a b : Node}
    (joined : (final log a).joined = true) (configured : b ∈ log.neighbors a)
    (notParent : (final log a).parent ≠ some b) :
    ∃ time, log.events[time]? = some ⟨b, .receive a [1, 0]⟩ ∧
      (snapshot log time a).joined = true := by
  let time := joinTime log a
  obtain ⟨bound, first⟩ := join_time_first log a joined
  obtain ⟨input, recorded, next⟩ := first_join_event log bound first
  have joinedAfter : (step (snapshot log time a) input).1.joined = true := next ▸ first.2
  have joinedStep := (Provenance.first_join_provenance _ _ first.1 joinedAfter).2
  have stable := (snapshot_joined_parent log (Nat.succ_le_of_lt bound) a first.2).2
  have sent : Action.send b [1, 0] ∈ (step (snapshot log time a) input).2 := by
    rw [joinedStep]
    apply Provenance.join_emits_explore
    · simpa [snapshot_neighbors] using configured
    · rw [← next, ← stable]
      exact notParent
  obtain ⟨later, order, received⟩ := serviced.wire recorded sent
  exact ⟨later, received, (snapshot_joined_parent log (Nat.succ_le_of_lt order) a first.2).1⟩

private theorem fresh_explore_parent (log : Log) {time a b : Nat}
    (recorded : log.events[time]? = some ⟨b, .receive a [1, 0]⟩) (configured : a ∈ log.neighbors b)
    (nonroot : b ≠ 65) (fresh : (snapshot log time b).joined = false) :
    (final log b).joined = true ∧ (final log b).parent = some a := by
  have stepJoin := Provenance.configured_explore_joins (snapshot log time b) a
    (by simpa [snapshot_neighbors] using configured) (by simpa [snapshot_id] using nonroot) fresh
  have next : snapshot log (time + 1) b = (join (snapshot log time b) (some a)).1 :=
    (snapshot_after_event log recorded).trans (congrArg Prod.fst stepJoin)
  have joinedAfter : (snapshot log (time + 1) b).joined = true := by
    simp [next, Provenance.join_joined]
  obtain ⟨joined, parent⟩ := snapshot_joined_parent log
    (Nat.succ_le_of_lt (recorded_in_log recorded)) b joinedAfter
  exact ⟨joined, parent.trans (by rw [next, Provenance.join_parent])⟩

private theorem serviced_explore (log : Log) (serviced : Serviced log) {a b : Node}
    (joined : (final log a).joined = true) (configured : b ∈ log.neighbors a)
    (notParent : (final log a).parent ≠ some b) : (final log b).joined = true := by
  obtain ⟨time, received, _⟩ := explore_arrived log serviced joined configured notParent
  by_cases root : b = 65
  · exact root ▸ root_started log serviced
  · cases previously : (snapshot log time b).joined with
    | true => exact (snapshot_joined_parent log (Nat.le_of_lt (recorded_in_log received)) b previously).1
    | false => exact (fresh_explore_parent log received (log.symmetric configured) root previously).1

private theorem response_arrived (log : Log) {time node peer : Nat} (response : Network.Reply)
    (recorded : log.events[time]? = some ⟨node, .receive peer
      [(match response with | .echo => 2 | .reject => 3), peer]⟩)
    (joined : (snapshot log time node).joined = true) (configured : peer ∈ log.neighbors node)
    (notParent : (final log node).parent ≠ some peer) : ∃ r, reply log node peer = some r := by
  have bound := recorded_in_log recorded
  by_cases pending : peer ∈ (snapshot log time node).pending
  · have configuredHere : peer ∈ (snapshot log time node).neighbors := by
      simpa [snapshot_neighbors] using configured
    cases response with
    | echo =>
      have h := (consumes_echo_iff (snapshot log time node) (.receive peer [2, peer]) peer).mpr
        ⟨rfl, configuredHere, pending⟩
      exact ⟨.echo, observed_echo_accepted log bound (by simp [consumedAt, recorded, h])⟩
    | reject =>
      have h := (consumes_reject_iff (snapshot log time node) (.receive peer [3, peer]) peer).mpr
        ⟨rfl, configuredHere, pending⟩
      exact ⟨.reject, observed_reject_accepted log bound (by simp [consumedAt, recorded, h])⟩
  · have parentStable := (snapshot_joined_parent log (Nat.le_of_lt bound) node joined).2
    have notParentHere : (snapshot log time node).parent ≠ some peer := by
      rw [← parentStable]
      exact notParent
    by_cases consumed : WasConsumed log time node peer
    · obtain ⟨earlier, earlierThan, obs, eq, same⟩ := consumed
      exact (reply_any_iff log node peer).mpr ⟨earlier, by omega, obs, eq, same⟩
    · exact (pending ((pending_iff log (Nat.le_of_lt bound) node peer joined).mpr
        ⟨configured, notParentHere, consumed⟩)).elim

private theorem serviced_reject (log : Log) (authentic : log.Authentic) (serviced : Serviced log)
    {a b : Node} (joined : (final log a).joined = true) (configured : b ∈ log.neighbors a)
    (notParent : (final log a).parent ≠ some b) (notChild : (final log b).parent ≠ some a) :
    reply log a b = some .reject := by
  obtain ⟨time, received, senderJoined⟩ := explore_arrived log serviced joined configured notParent
  have bound := recorded_in_log received
  have participated : (snapshot log time b).joined = true ∨ (snapshot log time b).id = 65 := by
    by_cases isRoot : b = 65
    · exact Or.inr ((snapshot_id log _ _).trans isRoot)
    · cases joinedHere : (snapshot log time b).joined with
      | true => exact Or.inl rfl
      | false => exact (notChild (fresh_explore_parent log received (log.symmetric configured) isRoot joinedHere).2).elim
  have notChosen : (snapshot log time b).parent ≠ some a := by
    cases joinedHere : (snapshot log time b).joined with
    | false => simp [snapshot_unjoined_parent log time b joinedHere]
    | true =>
      have stable := (snapshot_joined_parent log (Nat.le_of_lt bound) b joinedHere).2
      rw [← stable]
      exact notChild
  have rejected := Provenance.configured_explore_rejected (snapshot log time b) a
    (by simpa [snapshot_neighbors] using log.symmetric configured) participated notChosen
  have sent : Action.send a [3, b] ∈ (step (snapshot log time b) (.receive a [1, 0])).2 := by
    simp [rejected, snapshot_id]
  obtain ⟨later, order, response⟩ := serviced.wire received sent
  have senderStillJoined := (snapshot_joined_parent log (Nat.le_of_lt order) a senderJoined).1
  obtain ⟨result, took⟩ := response_arrived log .reject response senderStillJoined configured notParent
  cases result with
  | echo => exact (notChild (echo_cause log authentic took).2).elim
  | reject => exact took

private theorem completion_event (log : Log) {time node : Nat} (bound : time ≤ log.events.length)
    (complete : (snapshot log time node).complete = true) :
    ∃ t < time, ∃ input, log.events[t]? = some ⟨node, input⟩ ∧
      (snapshot log t node).complete = false ∧ (snapshot log (t + 1) node).complete = true := by
  induction time with
  | zero => simp [snapshot, inbox, Trace.perform] at complete
  | succ time ih =>
    cases previous : (snapshot log time node).complete with
    | true =>
      obtain ⟨earlier, order, rest⟩ := ih (by omega) previous
      exact ⟨earlier, by omega, rest⟩
    | false =>
      have inLog : time < log.events.length := by omega
      let event := log.events[time]
      have recorded : log.events[time]? = some event := List.getElem?_eq_getElem inLog
      have next := snapshot_next log recorded node
      by_cases same : event.node = node
      · have appears : log.events[time]? = some ⟨node, event.input⟩ := by
          rw [recorded]
          apply congrArg some
          calc
            event = ⟨event.node, event.input⟩ := by cases event; rfl
            _ = ⟨node, event.input⟩ := by rw [same]
        exact ⟨time, Nat.lt_succ_self _, event.input, appears, previous, complete⟩
      · simp [same] at next
        simp [next, previous] at complete

private theorem serviced_echo (log : Log) (authentic : log.Authentic) (serviced : Serviced log)
    {a b : Node} (complete : (final log b).complete = true) (parent : (final log b).parent = some a) :
    reply log a b = some .echo := by
  obtain ⟨time, bound, input, recorded, before, after⟩ := completion_event log (Nat.le_refl _) complete
  have joinedAfter := snapshot_joined_of_complete log (time + 1) b after
  have parentAfter := (snapshot_joined_parent log (Nat.succ_le_of_lt bound) b joinedAfter).2.symm.trans parent
  have next := snapshot_after_event log recorded
  have sent : Action.send a [2, b] ∈ (step (snapshot log time b) input).2 := by
    simpa [snapshot_id] using
      Provenance.completion_sends_echo (snapshot log time b) input a before (next ▸ after) (next ▸ parentAfter)
  obtain ⟨later, order, response⟩ := serviced.wire recorded sent
  obtain ⟨_, link, parentJoined, parentEarlier⟩ := parent_cause log authentic parent
  obtain ⟨joinedBy, afterTime, afterFirst⟩ := first_join_exists log b joinedAfter
  have timeB := first_join_unique log (join_time_first log b (snapshot_joined_of_complete log _ b complete)).2 afterFirst
  have parentBy := (join_time_first log a parentJoined).2.2
  have stillJoined := (snapshot_joined_parent log (show joinTime log a + 1 ≤ later by omega) a parentBy).1
  have notParent : (final log a).parent ≠ some b := by
    intro reverse
    exact Nat.lt_asymm parentEarlier (parent_cause log authentic reverse).2.2.2
  obtain ⟨result, took⟩ := response_arrived log .echo response stillJoined (log.symmetric link) notParent
  cases result with
  | echo => exact took
  | reject => exact ((reject_cause log authentic (root_parent log) took).2 parent).elim

theorem serviced_delivery_closed (log : Log) (authentic : log.Authentic) (serviced : Serviced log) :
    Network.DeliveryClosed (summary log (reply log)) where
  started := root_started log serviced
  explore := serviced_explore log serviced
  reject := serviced_reject log authentic serviced
  echo := serviced_echo log authentic serviced

end Echo.Delivery
