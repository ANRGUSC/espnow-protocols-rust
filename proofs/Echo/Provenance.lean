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

end Echo.Provenance
