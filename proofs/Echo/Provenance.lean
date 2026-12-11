import Echo.Trace

namespace Echo.Provenance

open Trace

private theorem reception_joins (s : State) (peer : Node) (bytes : Frame)
    (h : reception s.id s.joined (s.parent == some peer) (s.neighbors.contains peer)
      (s.pending.contains peer) peer bytes = .join) :
    s.joined = false ∧ s.id ≠ 65 ∧ peer ∈ s.neighbors ∧ bytes = [1, 0] := by
  unfold reception at h
  split at h <;> simp_all <;> grind

private theorem reception_rejects (s : State) (peer : Node) (bytes : Frame)
    (h : reception s.id s.joined (s.parent == some peer) (s.neighbors.contains peer)
      (s.pending.contains peer) peer bytes = .reject) :
    (s.joined = true ∨ s.id = 65) ∧ s.parent ≠ some peer ∧ peer ∈ s.neighbors ∧ bytes = [1, 0] := by
  unfold reception at h
  split at h <;> simp_all <;> grind

private theorem finish_parent (s : State) : (finish s).1.parent = s.parent := by
  simp only [finish]
  split <;> rfl

private theorem finish_joined (s : State) : (finish s).1.joined = s.joined := by
  simp only [finish]
  split <;> rfl

theorem join_parent (s : State) (parent : Option Node) : (join s parent).1.parent = parent := by
  simp [join, finish_parent]

theorem join_joined (s : State) (parent : Option Node) : (join s parent).1.joined = true := by
  simp [join, finish_joined]

inductive JoinCause (s : State) : Input → Option Node → Prop where
  | rootTimer : s.id = 65 → JoinCause s (.timer 0) none
  | explore {peer : Node} : s.id ≠ 65 → peer ∈ s.neighbors →
    JoinCause s (.receive peer [1, 0]) (some peer)

theorem first_join_provenance (s : State) (input : Input) (fresh : s.joined = false)
    (joined : (step s input).1.joined = true) :
    JoinCause s input (step s input).1.parent ∧
      step s input = join s (step s input).1.parent := by
  cases input with
  | timer token =>
    simp only [step, Echo.timer] at joined ⊢
    split at joined
    · rename_i starts
      obtain ⟨id, _, rfl⟩ := starts
      simp [id, fresh, join_parent]
      exact .rootTimer id
    · simp [fresh] at joined
  | receive peer bytes =>
    simp only [step, Echo.receive] at joined ⊢
    generalize h : reception _ _ _ _ _ _ _ = result at joined ⊢
    cases result with
    | ignore | reject => simp [applyReception, fresh] at joined
    | acceptEcho | acceptReject => simp [applyReception, resolve, finish_joined, fresh] at joined
    | join =>
      obtain ⟨_, id, configured, rfl⟩ := reception_joins s peer bytes h
      simp [applyReception, join_parent]
      exact .explore id configured

inductive SendCause (before after : State) : Node → Nat → Nat → Prop where
  | explore {peer : Node} : before.joined = false → after.joined = true →
    peer ∈ before.neighbors → after.parent ≠ some peer → SendCause before after peer 1 0
  | echo {peer : Node} : before.complete = false → after.complete = true →
    after.pending = [] → after.parent = some peer → SendCause before after peer 2 before.id
  | reject {peer : Node} : (before.joined = true ∨ before.id = 65) →
    after.parent ≠ some peer → peer ∈ before.neighbors → SendCause before after peer 3 before.id

private theorem finish_wire {before s : State} {peer kind payload : Nat}
    (sameId : s.id = before.id) (sameComplete : s.complete = before.complete)
    (sent : Action.send peer [kind, payload] ∈ (finish s).2) :
    SendCause before (finish s).1 peer kind payload := by
  simp only [finish] at sent ⊢
  split at sent
  · rename_i ready
    have empty : s.pending = [] := by
      cases h : s.pending <;> simp_all
    have fresh : before.complete = false := by simp_all
    cases parent : s.parent with
    | none => simp [parent] at sent
    | some selected =>
      simp [parent] at sent
      obtain ⟨rfl, rfl, rfl⟩ := sent
      simp only [ready, if_true, sameId]
      exact .echo fresh rfl empty rfl
  · simp at sent

private theorem join_wire {s : State} {parent : Option Node} {peer kind payload : Nat}
    (fresh : s.joined = false) (sent : Action.send peer [kind, payload] ∈ (join s parent).2) :
    SendCause s (join s parent).1 peer kind payload := by
  simp only [join, List.mem_append] at sent
  rcases sent with explore | finishSent
  · obtain ⟨neighbor, waiting, equal⟩ := List.mem_map.mp explore
    simp at equal
    obtain ⟨rfl, rfl, rfl⟩ := equal
    have ⟨configured, notParent⟩ := List.mem_filter.mp waiting
    exact .explore fresh (join_joined s parent) configured
      (by simpa [join_parent] using notParent)
  · exact finish_wire rfl rfl finishSent

theorem send_provenance (s : State) (input : Input) (peer kind payload : Nat)
    (sent : Action.send peer [kind, payload] ∈ (step s input).2) :
    SendCause s (step s input).1 peer kind payload := by
  cases input with
  | timer token =>
    simp only [step, Echo.timer] at sent ⊢
    split at sent
    · rename_i starts
      simp only [starts]
      exact join_wire starts.2.1 sent
    · simp at sent
  | receive sender bytes =>
    simp only [step, Echo.receive] at sent ⊢
    generalize h : reception _ _ _ _ _ _ _ = result at sent ⊢
    cases result with
    | ignore => simp [applyReception] at sent
    | join => exact join_wire (reception_joins s sender bytes h).1 sent
    | reject =>
      obtain ⟨joinedOrRoot, notParent, configured, _⟩ := reception_rejects s sender bytes h
      simp [applyReception] at sent
      obtain ⟨rfl, rfl, rfl⟩ := sent
      exact .reject joinedOrRoot notParent configured
    | acceptEcho | acceptReject => exact finish_wire rfl rfl sent

theorem configured_explore_joins (s : State) (peer : Node)
    (configured : peer ∈ s.neighbors) (nonroot : s.id ≠ 65) (fresh : s.joined = false) :
    step s (.receive peer [1, 0]) = join s (some peer) := by
  simp [step, receive, reception, configured, nonroot, fresh, applyReception]

theorem configured_explore_rejected (s : State) (peer : Node)
    (configured : peer ∈ s.neighbors) (joinedOrRoot : s.joined = true ∨ s.id = 65)
    (notParent : s.parent ≠ some peer) :
    step s (.receive peer [1, 0]) = (s, [.send peer [3, s.id]]) := by
  rcases joinedOrRoot with joined | root <;>
    first
    | simp [step, receive, reception, configured, joined, notParent, applyReception]
    | simp [step, receive, reception, configured, root, notParent, applyReception]

theorem join_emits_explore (s : State) (parent : Option Node) (peer : Node)
    (configured : peer ∈ s.neighbors) (notParent : parent ≠ some peer) :
    Action.send peer [1, 0] ∈ (join s parent).2 := by
  simp only [join, List.mem_append]
  exact Or.inl (List.mem_map.mpr ⟨peer, by simp [configured, notParent], rfl⟩)

private theorem finish_completes_with_echo (s : State) (peer : Node)
    (incomplete : s.complete = false) (complete : (finish s).1.complete = true)
    (parent : (finish s).1.parent = some peer) : Action.send peer [2, s.id] ∈ (finish s).2 := by
  rw [finish_parent] at parent
  simp only [finish] at complete ⊢
  split at complete
  · rename_i ready
    simp [ready, parent]
  · simp [incomplete] at complete

theorem completion_sends_echo (s : State) (input : Input) (peer : Node)
    (incomplete : s.complete = false) (complete : (step s input).1.complete = true)
    (parent : (step s input).1.parent = some peer) :
    Action.send peer [2, s.id] ∈ (step s input).2 := by
  have joined : ∀ selected, (join s selected).1.complete = true →
      (join s selected).1.parent = some peer → Action.send peer [2, s.id] ∈ (join s selected).2 := by
    intro selected done parent
    simp only [join, List.mem_append]
    exact Or.inr (finish_completes_with_echo _ peer incomplete done parent)
  cases input with
  | timer token =>
    simp only [step, timer] at complete parent ⊢
    split at complete
    · rename_i starts
      simp [starts, join_parent] at parent
    · simp [incomplete] at complete
  | receive sender bytes =>
    simp only [step, receive] at complete parent ⊢
    generalize h : reception _ _ _ _ _ _ _ = result at complete parent ⊢
    cases result with
    | ignore | reject => simp [applyReception, incomplete] at complete
    | join => exact joined (some sender) complete parent
    | acceptEcho | acceptReject => exact finish_completes_with_echo _ peer incomplete complete parent

structure ReportCause (before after : State) : Prop where
  incomplete : before.complete = false
  complete : after.complete = true
  noPending : after.pending = []
  noParent : after.parent = none

private theorem finish_report {before s : State} (sameComplete : s.complete = before.complete)
    (report : Action.report ∈ (finish s).2) : ReportCause before (finish s).1 := by
  simp only [finish] at report ⊢
  split at report
  · rename_i ready
    have empty : s.pending = [] := by cases h : s.pending <;> simp_all
    have fresh : before.complete = false := by simp_all
    cases parent : s.parent with
    | none =>
      have cause : ReportCause before {s with complete := true} := ⟨fresh, rfl, empty, parent⟩
      simpa [ready, parent] using cause
    | some peer => simp [parent] at report
  · simp at report

private theorem join_report {s : State} {parent : Option Node}
    (report : Action.report ∈ (join s parent).2) : ReportCause s (join s parent).1 := by
  simp only [join, List.mem_append] at report
  rcases report with explore | finishReport
  · obtain ⟨_, _, equal⟩ := List.mem_map.mp explore
    contradiction
  · exact finish_report rfl finishReport

theorem report_provenance (s : State) (input : Input)
    (report : Action.report ∈ (step s input).2) : ReportCause s (step s input).1 := by
  cases input with
  | timer token =>
    simp only [step, Echo.timer] at report ⊢
    split at report
    · rename_i starts
      simp only [starts]
      exact join_report report
    · simp at report
  | receive sender bytes =>
    simp only [step, Echo.receive] at report ⊢
    generalize h : reception _ _ _ _ _ _ _ = result at report ⊢
    cases result with
    | ignore | reject => simp [applyReception] at report
    | join => exact join_report report
    | acceptEcho | acceptReject => exact finish_report rfl report

end Echo.Provenance
