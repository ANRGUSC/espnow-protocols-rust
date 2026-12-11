import Echo.Spec

namespace Echo.Trace

inductive Input where
  | receive (peer : Node) (bytes : Frame)
  | timer (token : Nat)
  deriving DecidableEq, Repr

def step (s : State) : Input → State × List Action
  | .receive peer bytes => Echo.receive s peer bytes
  | .timer token => Echo.timer s token

/-- The trace lists the actions in request order. A radio may service each
request zero, one, or several times. -/
def perform (s : State) : List Input → State × List Action
  | [] => (s, [])
  | input :: rest =>
    let first := step s input
    let tail := perform first.1 rest
    (tail.1, first.2 ++ tail.2)

def terminal : Action → Bool
  | .report => true
  | .send _ [2, _] => true
  | _ => false

private theorem finish_joined (s : State) : (finish s).1.joined = s.joined := by
  simp only [finish]
  split <;> rfl

private theorem finish_pending (s : State) : (finish s).1.pending = s.pending := by
  simp only [finish]
  split <;> rfl

private theorem finish_id (s : State) : (finish s).1.id = s.id := by
  simp only [finish]
  split <;> rfl

theorem step_id (s : State) (input : Input) : (step s input).1.id = s.id := by
  cases input with
  | timer token =>
    simp only [step, Echo.timer]
    split <;> simp [join, finish_id]
  | receive peer bytes =>
    simp only [step, Echo.receive]
    cases reception s.id s.joined (s.parent == some peer) (s.neighbors.contains peer)
        (s.pending.contains peer) peer bytes <;>
      simp [applyReception, join, resolve, finish_id]

private theorem reception_cannot_rejoin (s : State) (peer : Node) (bytes : Frame)
    (alreadyJoined : s.joined = true) :
    reception s.id s.joined (s.parent == some peer) (s.neighbors.contains peer)
      (s.pending.contains peer) peer bytes ≠ .join := by
  simp only [reception]
  split <;> simp [alreadyJoined]
  all_goals (repeat split) <;> simp_all <;> grind

theorem step_joined_parent (s : State) (input : Input) (alreadyJoined : s.joined = true) :
    (step s input).1.joined = true ∧ (step s input).1.parent = s.parent := by
  cases input with
  | timer token => simp [step, Echo.timer, alreadyJoined]
  | receive peer bytes =>
    refine ⟨?_, receive_preserves_joined_parent s peer bytes alreadyJoined⟩
    simp only [step, Echo.receive]
    generalize h : reception _ _ _ _ _ _ _ = result
    cases result with
    | join => exact (reception_cannot_rejoin s peer bytes alreadyJoined h).elim
    | ignore | reject => exact alreadyJoined
    | acceptEcho | acceptReject => simp [applyReception, resolve, finish_joined, alreadyJoined]

theorem trace_joined_parent (s : State) (inputs : List Input) (alreadyJoined : s.joined = true) :
    (perform s inputs).1.joined = true ∧ (perform s inputs).1.parent = s.parent := by
  induction inputs generalizing s with
  | nil => exact ⟨alreadyJoined, rfl⟩
  | cons input rest ih =>
    obtain ⟨joined, parent⟩ := step_joined_parent s input alreadyJoined
    obtain ⟨tailJoined, tailParent⟩ := ih (step s input).1 joined
    exact ⟨tailJoined, tailParent.trans parent⟩

private theorem finish_terminal_accounting (s : State) :
    ((finish s).2.filter terminal).length + s.complete.toNat = (finish s).1.complete.toNat := by
  cases pending : s.pending <;> cases complete : s.complete <;> cases parent : s.parent <;>
    simp [finish, pending, complete, parent, terminal] <;> rfl

private theorem explore_has_no_terminal (peers : List Node) :
    ((peers.map fun peer => Action.send peer [1, 0]).filter terminal).length = 0 := by
  induction peers <;> simp_all [terminal]

private theorem join_terminal_accounting (s : State) (parent : Option Node) :
    ((join s parent).2.filter terminal).length + s.complete.toNat =
      (join s parent).1.complete.toNat := by
  simpa [join, List.filter_append, List.length_append, explore_has_no_terminal] using
    finish_terminal_accounting {s with
      joined := true
      parent := parent
      pending := s.neighbors.filter (fun to => parent != some to)}

theorem step_terminal_accounting (s : State) (input : Input) :
    ((step s input).2.filter terminal).length + s.complete.toNat =
      (step s input).1.complete.toNat := by
  cases input with
  | timer token =>
    simp only [step, Echo.timer]
    split
    · exact join_terminal_accounting s none
    · simp
  | receive peer bytes =>
    simp only [step, Echo.receive]
    cases reception s.id s.joined (s.parent == some peer) (s.neighbors.contains peer)
        (s.pending.contains peer) peer bytes with
    | join => exact join_terminal_accounting s (some peer)
    | acceptEcho => exact finish_terminal_accounting _
    | acceptReject => exact finish_terminal_accounting _
    | ignore | reject => simp [applyReception, terminal]

theorem trace_terminal_accounting (s : State) (inputs : List Input) :
    ((perform s inputs).2.filter terminal).length + s.complete.toNat =
      (perform s inputs).1.complete.toNat := by
  induction inputs generalizing s with
  | nil => simp [perform]
  | cons input rest ih =>
    have first := step_terminal_accounting s input
    have tail := ih (step s input).1
    simp only [perform, List.filter_append, List.length_append]
    omega

theorem trace_terminal_at_most_once (s : State) (inputs : List Input) :
    ((perform s inputs).2.filter terminal).length ≤ 1 := by
  have account := trace_terminal_accounting s inputs
  calc
    _ ≤ _ + s.complete.toNat := Nat.le_add_right _ _
    _ = _ := account
    _ ≤ 1 := by cases (perform s inputs).1.complete <;> decide

theorem trace_completed_is_silent (s : State) (inputs : List Input) (complete : s.complete = true) :
    (perform s inputs).1.complete = true ∧ (perform s inputs).2.filter terminal = [] := by
  have account := trace_terminal_accounting s inputs
  cases h : (perform s inputs).1.complete <;> simp_all

inductive Consumed where
  | echo (peer : Node)
  | reject (peer : Node)
  deriving DecidableEq, Repr

def Consumed.peer : Consumed → Node
  | .echo peer | .reject peer => peer

def consumes (s : State) : Input → Option Consumed
  | .timer _ => none
  | .receive peer bytes =>
    match reception s.id s.joined (s.parent == some peer) (s.neighbors.contains peer)
        (s.pending.contains peer) peer bytes with
    | .acceptEcho => some (.echo peer)
    | .acceptReject => some (.reject peer)
    | _ => none

private theorem reception_accept_echo (s : State) (peer : Node) (bytes : Frame) :
    reception s.id s.joined (s.parent == some peer) (s.neighbors.contains peer)
      (s.pending.contains peer) peer bytes = .acceptEcho ↔
        bytes = [2, peer] ∧ peer ∈ s.neighbors ∧ peer ∈ s.pending := by
  unfold reception
  split <;> simp_all <;> grind

private theorem reception_accept_reject (s : State) (peer : Node) (bytes : Frame) :
    reception s.id s.joined (s.parent == some peer) (s.neighbors.contains peer)
      (s.pending.contains peer) peer bytes = .acceptReject ↔
        bytes = [3, peer] ∧ peer ∈ s.neighbors ∧ peer ∈ s.pending := by
  unfold reception
  split <;> simp_all <;> grind

theorem consumes_echo_iff (s : State) (input : Input) (peer : Node) :
    consumes s input = some (.echo peer) ↔
      input = .receive peer [2, peer] ∧ peer ∈ s.neighbors ∧ peer ∈ s.pending := by
  cases input with
  | timer _ => simp [consumes]
  | receive sender bytes =>
    have accepts := reception_accept_echo s sender bytes
    simp only [consumes]
    split <;> simp_all <;> grind

theorem consumes_reject_iff (s : State) (input : Input) (peer : Node) :
    consumes s input = some (.reject peer) ↔
      input = .receive peer [3, peer] ∧ peer ∈ s.neighbors ∧ peer ∈ s.pending := by
  cases input with
  | timer _ => simp [consumes]
  | receive sender bytes =>
    have accepts := reception_accept_reject s sender bytes
    simp only [consumes]
    split <;> simp_all <;> grind

theorem step_pending_after_join (s : State) (input : Input) (joined : s.joined = true) :
    (step s input).1.pending =
      match consumes s input with
      | none => s.pending
      | some response => s.pending.filter (· != response.peer) := by
  cases input with
  | timer token => simp [step, Echo.timer, consumes, joined]
  | receive peer bytes =>
    simp only [step, Echo.receive, consumes]
    generalize h : reception _ _ _ _ _ _ _ = result
    cases result with
    | join => exact (reception_cannot_rejoin s peer bytes joined h).elim
    | ignore | reject => rfl
    | acceptEcho | acceptReject => simp [applyReception, resolve, finish_pending, Consumed.peer]

theorem consumed_requires_pending (s : State) (input : Input) (response : Consumed)
    (consumed : consumes s input = some response) : response.peer ∈ s.pending := by
  cases response with
  | echo peer => exact ((consumes_echo_iff s input peer).mp consumed).2.2
  | reject peer => exact ((consumes_reject_iff s input peer).mp consumed).2.2

theorem step_pending_subset (s : State) (input : Input) (joined : s.joined = true) :
    ∀ {peer}, peer ∈ (step s input).1.pending → peer ∈ s.pending := by
  rw [step_pending_after_join s input joined]
  cases consumes s input <;> simp_all

theorem trace_pending_subset (s : State) (inputs : List Input) (joined : s.joined = true) :
    ∀ {peer}, peer ∈ (perform s inputs).1.pending → peer ∈ s.pending := by
  induction inputs generalizing s with
  | nil => simp [perform]
  | cons input rest ih =>
    intro peer pending
    exact step_pending_subset s input joined
      (ih (step s input).1 (step_joined_parent s input joined).1 pending)

/-- A consumed reply removes the sender from the wait set. No suffix in the
same run can put it back or consume another reply from that sender. -/
theorem consumed_peer_never_pending (s : State) (input : Input) (rest : List Input)
    (joined : s.joined = true) (response : Consumed) (consumed : consumes s input = some response) :
    response.peer ∉ (perform s (input :: rest)).1.pending := by
  intro pending
  let next := (step s input).1
  have waiting : response.peer ∈ next.pending :=
    trace_pending_subset next rest (step_joined_parent s input joined).1 pending
  change response.peer ∈ (step s input).1.pending at waiting
  rw [step_pending_after_join s input joined, consumed] at waiting
  simp at waiting

theorem no_second_consumption (s : State) (first last : Input) (middle : List Input)
    (joined : s.joined = true) {response later : Consumed}
    (consumed : consumes s first = some response) (samePeer : later.peer = response.peer) :
    consumes (perform s (first :: middle)).1 last ≠ some later := by
  intro duplicate
  exact consumed_peer_never_pending s first middle joined response consumed
    (samePeer ▸ consumed_requires_pending _ _ later duplicate)

def WaitConsistent (s : State) : Prop :=
  (s.joined = false → s.pending = [] ∧ s.complete = false) ∧
  (s.joined = true → (s.complete = true ↔ s.pending = []))

private theorem finish_wait_consistent (s : State) (joined : s.joined = true)
    (emptyWhenComplete : s.complete = true → s.pending = []) : WaitConsistent (finish s).1 := by
  constructor
  · simp [finish_joined, joined]
  · intro _
    cases pending : s.pending <;> cases complete : s.complete <;>
      simp_all [finish]

private theorem join_wait_consistent (s : State) (parent : Option Node)
    (notComplete : s.complete = false) : WaitConsistent (join s parent).1 := by
  exact finish_wait_consistent _ rfl (by simp [notComplete])

private theorem resolve_wait_consistent (s : State) (peer : Node) (child : Bool)
    (consistent : WaitConsistent s) (pending : peer ∈ s.pending) :
    WaitConsistent (resolve s peer child).1 := by
  have joined : s.joined = true := by
    cases already : s.joined with
    | false => simp [(consistent.1 already).1] at pending
    | true => rfl
  unfold resolve
  refine finish_wait_consistent _ ?_ ?_
  · exact joined
  intro complete
  have empty := (consistent.2 joined).mp complete
  simp [empty]

theorem step_wait_consistent (s : State) (input : Input) (consistent : WaitConsistent s) :
    WaitConsistent (step s input).1 := by
  cases input with
  | timer token =>
    simp only [step, Echo.timer]
    split
    · rename_i starts
      exact join_wait_consistent s none (consistent.1 starts.2.1).2
    · exact consistent
  | receive peer bytes =>
    simp only [step, Echo.receive]
    generalize h : reception _ _ _ _ _ _ _ = result
    cases result with
    | ignore | reject => exact consistent
    | join =>
      apply join_wait_consistent
      apply And.right ∘ consistent.1
      cases already : s.joined with
      | false => rfl
      | true => exact (reception_cannot_rejoin s peer bytes already h).elim
    | acceptEcho =>
      exact resolve_wait_consistent s peer true consistent ((reception_accept_echo s peer bytes).mp h).2.2
    | acceptReject =>
      exact resolve_wait_consistent s peer false consistent ((reception_accept_reject s peer bytes).mp h).2.2

theorem trace_wait_consistent (s : State) (inputs : List Input) (consistent : WaitConsistent s) :
    WaitConsistent (perform s inputs).1 := by
  induction inputs generalizing s with
  | nil => exact consistent
  | cons input rest ih => exact ih (step s input).1 (step_wait_consistent s input consistent)

theorem fresh_trace_consistent (id : Node) (neighbors : List Node) (inputs : List Input) :
    WaitConsistent (perform {id, neighbors} inputs).1 :=
  trace_wait_consistent _ inputs (by simp [WaitConsistent])

def consumedReplies (s : State) : List Input → List Consumed
  | [] => []
  | input :: rest =>
    let tail := consumedReplies (step s input).1 rest
    match consumes s input with
    | none => tail
    | some response => response :: tail

theorem trace_pending_iff (s : State) (inputs : List Input) (peer : Node) (joined : s.joined = true) :
    peer ∈ (perform s inputs).1.pending ↔
      peer ∈ s.pending ∧ peer ∉ (consumedReplies s inputs).map Consumed.peer := by
  induction inputs generalizing s with
  | nil => simp [perform, consumedReplies]
  | cons input rest ih =>
    change peer ∈ (perform (step s input).1 rest).1.pending ↔ _
    rw [ih _ (step_joined_parent s input joined).1, step_pending_after_join s input joined]
    cases outcome : consumes s input <;> simp [consumedReplies, outcome] <;> grind

theorem join_waits_for (s : State) (parent : Option Node) (peer : Node) :
    peer ∈ (join s parent).1.pending ↔ peer ∈ s.neighbors ∧ parent ≠ some peer := by
  simp [join, finish_pending]

/-- Once joined, a node is complete exactly when each neighbor other than its
selected parent has supplied a consumed Echo or Reject during the suffix. -/
theorem completion_after_join_iff (s : State) (parent : Option Node) (inputs : List Input)
    (notComplete : s.complete = false) :
    (perform (join s parent).1 inputs).1.complete = true ↔
      ∀ peer, peer ∈ s.neighbors → parent ≠ some peer →
        peer ∈ (consumedReplies (join s parent).1 inputs).map Consumed.peer := by
  have joined : (join s parent).1.joined = true := by simp [join, finish_joined]
  have finalJoined := (trace_joined_parent (join s parent).1 inputs joined).1
  rw [(trace_wait_consistent (join s parent).1 inputs
    (join_wait_consistent s parent notComplete)).2 finalJoined, List.eq_nil_iff_forall_not_mem]
  simp only [trace_pending_iff _ _ _ joined, join_waits_for]
  constructor
  · intro nonePending peer configured notParent
    by_cases received : peer ∈ (consumedReplies (join s parent).1 inputs).map Consumed.peer
    · exact received
    · exact (nonePending peer ⟨⟨configured, notParent⟩, received⟩).elim
  · intro allReceived peer ⟨⟨configured, notParent⟩, notReceived⟩
    exact notReceived (allReceived peer configured notParent)

end Echo.Trace
