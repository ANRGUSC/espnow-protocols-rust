import BeaconEtx.Spec

namespace BeaconEtx

theorem observation_attribution (log : List Probe) (sender epoch endSeq offset : Nat)
    (reported : offset ∈ observed log sender epoch endSeq) :
    offset < 20 ∧ offset ≤ endSeq ∧ Probe.mk sender epoch (endSeq - offset) ∈ log := by
  simp [observed, expected, inWindow, Nat.lt_min] at reported
  have within := reported.1.2
  exact ⟨reported.1.1, by omega, reported.2.2⟩

theorem distinct_count_bounded (log : List Probe) (sender epoch endSeq : Nat) :
    (observed log sender epoch endSeq).Nodup ∧
    (observed log sender epoch endSeq).length ≤ expected endSeq := by
  constructor
  · unfold observed
    exact List.filter_sublist.nodup List.nodup_range
  · unfold observed
    simpa using List.length_filter_le (l := List.range (expected endSeq))
      (p := fun offset => inWindow offset && log.contains ⟨sender, epoch, endSeq - offset⟩)

theorem duplicates_do_not_change_observations (log : List Probe) (probe : Probe)
    (sender epoch endSeq : Nat) (earlier : probe ∈ log) :
    observed (probe :: log) sender epoch endSeq = observed log sender epoch endSeq := by
  unfold observed
  apply List.filter_congr
  intro offset _
  congr 1
  by_cases previous : Probe.mk sender epoch (endSeq - offset) ∈ log
  · have current : Probe.mk sender epoch (endSeq - offset) ∈ probe :: log := List.mem_cons_of_mem _ previous
    simp only [List.contains_eq_mem, previous, current, decide_true]
  · have current : Probe.mk sender epoch (endSeq - offset) ∉ probe :: log :=
      fun membership => previous ((List.mem_cons.mp membership).elim (fun same => same.symm ▸ earlier) id)
    simp only [List.contains_eq_mem, previous, current, decide_false]

theorem ack_cost_is_reciprocal (receivedIn sentIn receivedOut sentOut : Nat) :
    ackCost receivedIn sentIn receivedOut sentOut = ackCost receivedOut sentOut receivedIn sentIn := by
  simp [ackCost, Nat.mul_comm, and_comm]

theorem asymmetric_window_example :
    directionCost 18 20 = some 112 ∧ directionCost 10 20 = some 200 ∧ ackCost 18 20 10 20 = some 223 := by
  decide

end BeaconEtx
