import Echo.Provenance
import Echo.Network

namespace Echo.Causal

structure Event where
  node : Node
  input : Trace.Input

structure Log where
  neighbors : Node → List Node
  events : List Event
  symmetric : ∀ {a b}, b ∈ neighbors a → a ∈ neighbors b

def inbox (events : List Event) (node : Node) : List Trace.Input :=
  events.filterMap fun event => if event.node = node then some event.input else none

def snapshot (log : Log) (time : Nat) (node : Node) : State :=
  (Trace.perform {id := node, neighbors := log.neighbors node}
    (inbox (log.events.take time) node)).1

def final (log : Log) (node : Node) : State := snapshot log log.events.length node

def Log.Authentic (log : Log) : Prop :=
  ∀ {time node peer bytes}, log.events[time]? = some ⟨node, .receive peer bytes⟩ →
    ∃ earlier input, earlier < time ∧ log.events[earlier]? = some ⟨peer, input⟩ ∧
      .send node bytes ∈ (Trace.step (snapshot log earlier peer) input).2

theorem perform_append (s : State) (before after : List Trace.Input) :
    (Trace.perform s (before ++ after)).1 = (Trace.perform (Trace.perform s before).1 after).1 := by
  induction before generalizing s with
  | nil => rfl
  | cons input rest ih => exact ih (Trace.step s input).1

theorem snapshot_next (log : Log) {time : Nat} {event : Event}
    (recorded : log.events[time]? = some event) (node : Node) :
    snapshot log (time + 1) node = if event.node = node then
      (Trace.step (snapshot log time node) event.input).1 else snapshot log time node := by
  unfold snapshot
  rw [List.take_add_one, recorded]
  by_cases same : event.node = node <;>
    simp [inbox, perform_append, Trace.perform, same]

theorem snapshot_suffix (log : Log) {earlier later : Nat} (order : earlier ≤ later) (node : Node) :
    ∃ inputs, snapshot log later node = (Trace.perform (snapshot log earlier node) inputs).1 := by
  let tail := (log.events.take later).drop earlier
  have h : log.events.take later = log.events.take earlier ++ tail := by
    simpa [tail, List.take_take, Nat.min_eq_left order] using
      (List.take_append_drop earlier (log.events.take later)).symm
  exact ⟨inbox tail node, by simp [snapshot, h, inbox, perform_append]⟩

theorem snapshot_joined_parent (log : Log) {earlier later : Nat} (order : earlier ≤ later)
    (node : Node) (joined : (snapshot log earlier node).joined = true) :
    (snapshot log later node).joined = true ∧
      (snapshot log later node).parent = (snapshot log earlier node).parent := by
  obtain ⟨inputs, run⟩ := snapshot_suffix log order node
  rw [run]
  exact Trace.trace_joined_parent _ _ joined

theorem snapshot_complete (log : Log) {earlier later : Nat} (order : earlier ≤ later)
    (node : Node) (done : (snapshot log earlier node).complete = true) :
    (snapshot log later node).complete = true := by
  obtain ⟨inputs, run⟩ := snapshot_suffix log order node
  rw [run]
  exact (Trace.trace_completed_is_silent _ _ done).1

theorem snapshot_consistent (log : Log) (time : Nat) (node : Node) :
    Trace.WaitConsistent (snapshot log time node) :=
  Trace.fresh_trace_consistent _ _ _

theorem snapshot_joined_of_complete (log : Log) (time : Nat) (node : Node)
    (done : (snapshot log time node).complete = true) : (snapshot log time node).joined = true := by
  cases joined : (snapshot log time node).joined
  · have incomplete := ((snapshot_consistent log time node).1 joined).2
    simp [done] at incomplete
  · rfl

theorem perform_id (s : State) (inputs : List Trace.Input) :
    (Trace.perform s inputs).1.id = s.id := by
  induction inputs generalizing s with
  | nil => rfl
  | cons input rest ih => exact (ih _).trans (Trace.step_id _ _)

theorem snapshot_id (log : Log) (time : Nat) (node : Node) : (snapshot log time node).id = node :=
  perform_id _ _

private theorem finish_neighbors (s : State) : (finish s).1.neighbors = s.neighbors := by
  unfold finish
  split <;> rfl

private theorem step_neighbors (s : State) (input : Trace.Input) :
    (Trace.step s input).1.neighbors = s.neighbors := by
  cases input with
  | timer token =>
    simp only [Trace.step, timer]
    split <;> simp [join, finish_neighbors]
  | receive peer bytes =>
    simp only [Trace.step, receive]
    cases reception s.id s.joined (s.parent == some peer) (s.neighbors.contains peer)
        (s.pending.contains peer) peer bytes <;> simp [applyReception, join, resolve, finish_neighbors]

theorem snapshot_neighbors (log : Log) (time : Nat) (node : Node) :
    (snapshot log time node).neighbors = log.neighbors node := by
  unfold snapshot
  generalize inbox (log.events.take time) node = inputs
  suffices invariant : ∀ s, (Trace.perform s inputs).1.neighbors = s.neighbors from invariant _
  induction inputs with
  | nil => intro s; rfl
  | cons input rest ih => intro s; exact (ih _).trans (step_neighbors _ _)

def FirstJoin (log : Log) (node : Node) (time : Nat) : Prop :=
  (snapshot log time node).joined = false ∧ (snapshot log (time + 1) node).joined = true

theorem first_join_exists (log : Log) {time : Nat} (node : Node)
    (joined : (snapshot log time node).joined = true) : ∃ t < time, FirstJoin log node t := by
  induction time with
  | zero => simp [snapshot, inbox, Trace.perform] at joined
  | succ time ih =>
    cases previous : (snapshot log time node).joined
    · exact ⟨time, Nat.lt_succ_self _, previous, joined⟩
    · obtain ⟨t, ht, first⟩ := ih previous
      exact ⟨t, by omega, first⟩

theorem first_join_unique (log : Log) {node left right : Nat}
    (first : FirstJoin log node left) (other : FirstJoin log node right) : left = right := by
  rcases Nat.lt_trichotomy left right with lt | equal | gt
  · have joined := (snapshot_joined_parent log (show left + 1 ≤ right by omega) node first.2).1
    simp [other.1] at joined
  · exact equal
  · have joined := (snapshot_joined_parent log (show right + 1 ≤ left by omega) node other.2).1
    simp [first.1] at joined

theorem first_join_event (log : Log) {node time : Nat} (inPrefix : time < log.events.length)
    (first : FirstJoin log node time) :
    ∃ input, log.events[time]? = some ⟨node, input⟩ ∧
      snapshot log (time + 1) node = (Trace.step (snapshot log time node) input).1 := by
  let event := log.events[time]
  have atTime : log.events[time]? = some event := List.getElem?_eq_getElem inPrefix
  have next := snapshot_next log atTime node
  by_cases same : event.node = node
  · refine ⟨event.input, ?_, by simpa [same] using next⟩
    rw [atTime]
    congr
    cases h : event with
    | mk who input => simpa [h] using same
  · have unchanged : snapshot log (time + 1) node = snapshot log time node := by simpa [same] using next
    have joined := first.2
    rw [unchanged, first.1] at joined
    contradiction

noncomputable def joinTime (log : Log) (node : Node) : Nat :=
  open Classical in
  if h : ∃ time < log.events.length, FirstJoin log node time then h.choose else 0

theorem join_time_first (log : Log) (node : Node) (joined : (final log node).joined = true) :
    joinTime log node < log.events.length ∧ FirstJoin log node (joinTime log node) := by
  have h := first_join_exists log node joined
  simpa only [joinTime, dif_pos h] using h.choose_spec

private theorem step_unjoined_parent (s : State) (input : Trace.Input)
    (unjoined : (Trace.step s input).1.joined = false) :
    (Trace.step s input).1.parent = s.parent := by
  cases input with
  | timer token =>
    simp only [Trace.step, timer] at unjoined ⊢
    split at unjoined
    · simp [Provenance.join_joined] at unjoined
    · rename_i gate
      simp [gate]
  | receive peer bytes =>
    simp only [Trace.step, receive] at unjoined ⊢
    generalize reception _ _ _ _ _ _ _ = outcome at unjoined ⊢
    cases outcome <;> simp [applyReception, resolve, Provenance.join_joined] at unjoined ⊢
    all_goals unfold finish; split <;> rfl

private theorem perform_unjoined_parent (s : State) (inputs : List Trace.Input)
    (unjoined : (Trace.perform s inputs).1.joined = false) :
    (Trace.perform s inputs).1.parent = s.parent := by
  induction inputs generalizing s with
  | nil => rfl
  | cons input rest ih =>
    have nextUnjoined : (Trace.step s input).1.joined = false := by
      cases next : (Trace.step s input).1.joined
      · rfl
      · have joined := (Trace.trace_joined_parent _ rest next).1
        change (Trace.perform (Trace.step s input).1 rest).1.joined = false at unjoined
        simp [unjoined] at joined
    exact (ih _ unjoined).trans (step_unjoined_parent s input nextUnjoined)

theorem snapshot_unjoined_parent (log : Log) (time : Nat) (node : Node)
    (unjoined : (snapshot log time node).joined = false) :
    (snapshot log time node).parent = none :=
  perform_unjoined_parent _ _ unjoined

theorem first_join_details (log : Log) {node time : Nat} (inPrefix : time < log.events.length)
    (first : FirstJoin log node time) :
    ∃ input, log.events[time]? = some ⟨node, input⟩ ∧
      Provenance.JoinCause (snapshot log time node) input (snapshot log (time + 1) node).parent ∧
      snapshot log (time + 1) node =
        (join (snapshot log time node) (snapshot log (time + 1) node).parent).1 := by
  obtain ⟨input, recorded, next⟩ := first_join_event log inPrefix first
  have joined := first.2
  rw [next] at joined
  obtain ⟨cause, step⟩ := Provenance.first_join_provenance _ input first.1 joined
  refine ⟨input, recorded, ?_, ?_⟩
  · rw [next]
    exact cause
  · have state := congrArg Prod.fst step
    rw [← next] at state
    exact state

private theorem join_cause_shape {s : State} {input : Trace.Input} {parent : Option Node}
    (cause : Provenance.JoinCause s input parent) :
    (s.id = 65 ∧ parent = none) ∨ (s.id ≠ 65 ∧ ∃ peer, parent = some peer) := by
  cases cause with
  | rootTimer root => exact .inl ⟨root, rfl⟩
  | explore nonroot _ => exact .inr ⟨nonroot, _, rfl⟩

theorem root_parent (log : Log) : (final log 65).parent = none := by
  cases joined : (final log 65).joined
  · exact snapshot_unjoined_parent log _ _ joined
  · obtain ⟨inPrefix, first⟩ := join_time_first log 65 joined
    obtain ⟨input, _, cause, _⟩ := first_join_details log inPrefix first
    have stable := (snapshot_joined_parent log (Nat.succ_le_of_lt inPrefix) 65 first.2).2
    rcases join_cause_shape cause with ⟨_, parent⟩ | ⟨nonroot, _⟩
    · exact stable.trans parent
    · exact (nonroot (snapshot_id _ _ _)).elim

theorem joined_nonroot_parent (log : Log) {node : Node} (joined : (final log node).joined = true)
    (nonroot : node ≠ 65) : ∃ peer, (final log node).parent = some peer := by
  obtain ⟨inPrefix, first⟩ := join_time_first log node joined
  obtain ⟨input, _, cause, _⟩ := first_join_details log inPrefix first
  have stable := (snapshot_joined_parent log (Nat.succ_le_of_lt inPrefix) node first.2).2
  rcases join_cause_shape cause with ⟨root, _⟩ | ⟨_, peer, parent⟩
  · exact (nonroot ((snapshot_id _ _ _).symm.trans root)).elim
  · exact ⟨peer, stable.trans parent⟩

theorem snapshot_after_event (log : Log) {time node : Nat} {input : Trace.Input}
    (recorded : log.events[time]? = some ⟨node, input⟩) :
    snapshot log (time + 1) node = (Trace.step (snapshot log time node) input).1 := by
  simpa using snapshot_next log recorded node

theorem parent_cause (log : Log) (authentic : log.Authentic) {node peer : Node}
    (parent : (final log node).parent = some peer) :
    (final log node).joined = true ∧ peer ∈ log.neighbors node ∧
      (final log peer).joined = true ∧ joinTime log peer < joinTime log node := by
  have joined : (final log node).joined = true := by
    cases joined : (final log node).joined
    · change (snapshot log log.events.length node).parent = some peer at parent
      rw [snapshot_unjoined_parent log _ _ joined] at parent
      contradiction
    · rfl
  let time := joinTime log node
  obtain ⟨inPrefix, first⟩ := join_time_first log node joined
  have afterParent : (snapshot log (time + 1) node).parent = some peer :=
    ((snapshot_joined_parent log (Nat.succ_le_of_lt inPrefix) node first.2).2).symm.trans parent
  obtain ⟨input, recorded, cause, _⟩ := first_join_details log inPrefix first
  change Provenance.JoinCause (snapshot log time node) input _ at cause
  rw [afterParent] at cause
  cases cause with
  | explore _ configured =>
    obtain ⟨earlier, sentOn, earlierThan, senderAt, sent⟩ := authentic recorded
    have explain := Provenance.send_provenance _ sentOn node 1 0 sent
    have after : (snapshot log (earlier + 1) peer).joined = true := by
      rw [snapshot_after_event log senderAt]
      cases explain with
      | explore _ joined _ _ => exact joined
    have peerJoined := (snapshot_joined_parent log (show earlier + 1 ≤ log.events.length by
      change time < log.events.length at inPrefix
      omega)
      peer after).1
    obtain ⟨when, beforeSend, firstPeer⟩ := first_join_exists log peer after
    have actually := first_join_unique log (join_time_first log peer peerJoined).2 firstPeer
    refine ⟨joined, by simpa [snapshot_neighbors] using configured, peerJoined, ?_⟩
    change joinTime log peer < time
    omega

noncomputable def summary (log : Log) (reply : Node → Node → Option Network.Reply) :
    Network.Run Node where
  root := 65
  edge := fun a b => b ∈ log.neighbors a
  historyLength := log.events.length
  joined := fun a => (final log a).joined = true
  joinAt := joinTime log
  parent := fun a => (final log a).parent
  complete := fun a => (final log a).complete = true
  reply := reply

end Echo.Causal
