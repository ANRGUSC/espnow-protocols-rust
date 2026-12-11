import BeaconEtx.Local
import BeaconEtx.Network

open Aeneas Aeneas.Std

namespace BeaconEtx

/-- Independently supplied authenticated receipts and an enumeration of candidate
offsets from a single receiver's snapshot. Each offset is screened by the actual
extracted Rust comparison before it can contribute. -/
def rustObserved (log : List Probe) (sender epoch endSeq : Nat) : List U16 → Result (List Nat)
  | [] => .ok []
  | offset :: rest => do
    let inRange ← Generated.window.in_window offset
    let tail ← rustObserved log sender epoch endSeq rest
    if inRange && log.contains ⟨sender, epoch, endSeq - offset.val⟩ then
      pure (offset.val :: tail)
    else pure tail

theorem rust_observed_correct (log : List Probe) (sender epoch endSeq : Nat) (offsets : List U16) :
    rustObserved log sender epoch endSeq offsets =
      .ok ((offsets.map fun offset => offset.val).filter fun offset =>
        inWindow offset && log.contains ⟨sender, epoch, endSeq - offset⟩) := by
  induction offsets with
  | nil => rfl
  | cons head tail ih =>
    simp only [rustObserved, rust_window_correct, bind_ok, ih, List.map_cons]
    cases seen : inWindow head.val && log.contains ⟨sender, epoch, endSeq - head.val⟩ <;>
      simp [List.filter, seen, Pure.pure, -List.contains_eq_mem]

theorem rust_snapshot_sound (log : List Probe) (sender epoch endSeq : Nat)
    (offsets : List U16) (shown : List Nat)
    (canonical : offsets.map (fun item => item.val) = List.range (expected endSeq))
    (run : rustObserved log sender epoch endSeq offsets = .ok shown) :
    shown.Nodup ∧ shown.length ≤ expected endSeq ∧
      ∀ offset ∈ shown, offset < 20 ∧ offset ≤ endSeq ∧ Probe.mk sender epoch (endSeq - offset) ∈ log := by
  rw [rust_observed_correct, canonical] at run
  change Result.ok (observed log sender epoch endSeq) = .ok shown at run
  rw [← Result.ok_injective run]
  exact ⟨(distinct_count_bounded log sender epoch endSeq).1, (distinct_count_bounded log sender epoch endSeq).2,
    fun offset membership => observation_attribution log sender epoch endSeq offset membership⟩

end BeaconEtx
