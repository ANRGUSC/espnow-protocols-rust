import Echo.Delivery

namespace Echo.Examples

open Causal Trace Delivery

private def pairNeighbors (node : Node) : List Node :=
  if node = 65 then [66] else if node = 66 then [65] else []

private def pairLog (delivered : Bool) : Log where
  neighbors := pairNeighbors
  events := [⟨65, .timer 0⟩, ⟨66, .receive 65 [1, 0]⟩] ++
    if delivered then [⟨65, .receive 66 [2, 66]⟩] else []
  symmetric := by
    intro a b configured
    by_cases root : a = 65
    · simp [pairNeighbors, root] at configured
      simp [pairNeighbors, root, configured]
    · by_cases leaf : a = 66
      · simp [pairNeighbors, leaf] at configured
        simp [pairNeighbors, leaf, configured]
      · simp [pairNeighbors, root, leaf] at configured

theorem pair_authentic (delivered : Bool) : (pairLog delivered).Authentic := by
  intro time node peer bytes recorded
  have bound : time < (pairLog delivered).events.length := by
    by_cases inLog : time < (pairLog delivered).events.length
    · exact inLog
    · simp [List.getElem?_eq_none (Nat.le_of_not_gt inLog)] at recorded
  have positions : time = 0 ∨ time = 1 ∨ time = 2 := by
    cases delivered <;> simp [pairLog] at bound <;> omega
  rcases positions with rfl | rfl | rfl
  · simp [pairLog] at recorded
  · simp [pairLog] at recorded
    obtain ⟨rfl, rfl, rfl⟩ := recorded
    refine ⟨0, .timer 0, by decide, ?_, ?_⟩
    · cases delivered <;> rfl
    · cases delivered <;> decide
  · cases delivered with
    | false => simp [pairLog] at bound
    | true =>
      simp [pairLog] at recorded
      obtain ⟨rfl, rfl, rfl⟩ := recorded
      exact ⟨1, .receive 65 [1, 0], by decide, rfl, by decide⟩

theorem pair_serviced : Serviced (pairLog true) where
  start := ⟨0, rfl⟩
  wire := by
    intro time source input destination bytes recorded sent
    have bound : time < 3 := by
      by_cases inLog : time < (pairLog true).events.length
      · exact inLog
      · simp [List.getElem?_eq_none (Nat.le_of_not_gt inLog)] at recorded
    have positions : time = 0 ∨ time = 1 ∨ time = 2 := by omega
    rcases positions with rfl | rfl | rfl
    · simp [pairLog] at recorded
      obtain ⟨rfl, rfl⟩ := recorded
      change Action.send destination bytes ∈ [Action.send 66 [1, 0]] at sent
      simp at sent
      obtain ⟨rfl, rfl⟩ := sent
      exact ⟨1, by decide, rfl⟩
    · simp [pairLog] at recorded
      obtain ⟨rfl, rfl⟩ := recorded
      change Action.send destination bytes ∈ [Action.send 65 [2, 66]] at sent
      simp at sent
      obtain ⟨rfl, rfl⟩ := sent
      exact ⟨2, by decide, rfl⟩
    · simp [pairLog] at recorded
      obtain ⟨rfl, rfl⟩ := recorded
      change Action.send destination bytes ∈ [Action.report] at sent
      simp at sent

theorem delivered_pair_completes : ∃ log : Log,
    log.Authentic ∧ Serviced log ∧ (final log 65).complete = true ∧ (final log 66).complete = true :=
  ⟨pairLog true, pair_authentic true, pair_serviced, by decide, by decide⟩

/-- A processes its start and B processes the Explore. B's genuine Echo has no
delivery event, leaving A waiting even though B is complete. -/
theorem lost_reply_waits : ∃ log : Log,
    log.Authentic ∧ 66 ∈ log.neighbors 65 ∧ (final log 66).complete = true ∧
      (final log 65).pending = [66] ∧ (final log 65).complete = false ∧ ¬ Serviced log := by
  refine ⟨pairLog false, pair_authentic false, by decide, by decide, by decide, by decide, ?_⟩
  intro service
  have sent : Action.send 65 [2, 66] ∈
      (step (snapshot (pairLog false) 1 66) (.receive 65 [1, 0])).2 := by decide
  obtain ⟨time, order, delivered⟩ := service.wire (earlier := 1) rfl sent
  have outside : (pairLog false).events.length ≤ time := by
    change 2 ≤ time
    omega
  simp [List.getElem?_eq_none outside] at delivered

end Echo.Examples
