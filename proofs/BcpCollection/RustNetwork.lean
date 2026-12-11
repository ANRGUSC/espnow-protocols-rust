import BcpCollection.Local
import BcpCollection.Network

open Aeneas Aeneas.Std

namespace BcpCollection

abbrev Rated := Nat × I64

def view (option : Rated) : Candidate := ⟨option.1, option.2.val⟩

def rustScan (current : Rated) : List Rated → Result Rated
  | [] => .ok current
  | head :: tail => do
    let improve ← Generated.score_guard.improves current.2 head.2
    rustScan (if improve then head else current) tail

def rustView (current : Rated) (options : List Rated) : Result Candidate := do
  let winner ← rustScan current options
  pure (view winner)

theorem rust_scan_correct (current : Rated) (options : List Rated) :
    rustView current options = .ok (scan (view current) (options.map view)) := by
  induction options generalizing current with
  | nil => simp [rustView, rustScan, scan, Pure.pure]
  | cons head tail ih =>
    cases decision : improves current.2.val head.2.val <;>
      simpa [rustView, rustScan, rust_improves_correct, scan, better, view, decision] using
        ih (if improves current.2.val head.2.val then head else current)

theorem rust_eligible_maximum (options : List Rated) (chosen : Rated)
    (run : rustScan (0, 0#i64) options = .ok chosen) :
    0 ≤ chosen.2.val ∧ ∀ candidate ∈ options, candidate.2.val ≤ chosen.2.val := by
  have exactView : Result.ok (view chosen) = .ok (scan (view (0, 0#i64)) (options.map view)) := by
    simpa [rustView, run, Pure.pure] using rust_scan_correct (0, 0#i64) options
  have sameView := Result.ok_injective exactView
  have bounds := scan_bounds (view (0, 0#i64)) (options.map view)
  rw [← sameView] at bounds
  refine ⟨by simpa [view] using bounds.1, ?_⟩
  intro candidate listed
  exact bounds.2 (view candidate) (List.mem_map.mpr ⟨candidate, listed, rfl⟩)

theorem rust_waits_iff_no_positive (options : List Rated) (chosen : Rated)
    (run : rustScan (0, 0#i64) options = .ok chosen) :
    0 < chosen.2.val ↔ ∃ candidate ∈ options, 0 < candidate.2.val := by
  have exactView : Result.ok (view chosen) = .ok (scan wait (options.map view)) := by
    have start : view (0, 0#i64) = wait := rfl
    simpa [rustView, run, Pure.pure, start] using rust_scan_correct (0, 0#i64) options
  have sameView := Result.ok_injective exactView
  have waiting := positive_choice_exists_iff (options.map view)
  rw [← sameView] at waiting
  constructor
  · intro positive
    obtain ⟨candidate, listed, hasScore⟩ := waiting.mp positive
    obtain ⟨original, eligible, rfl⟩ := List.mem_map.mp listed
    exact ⟨original, eligible, hasScore⟩
  · rintro ⟨candidate, listed, positive⟩
    exact waiting.mpr ⟨view candidate, List.mem_map.mpr ⟨candidate, listed, rfl⟩, positive⟩

theorem rust_retains_maximal_incumbent (current chosen : Rated) (options : List Rated)
    (run : rustScan current options = .ok chosen)
    (bounded : ∀ candidate ∈ options, candidate.2.val ≤ current.2.val) : view chosen = view current := by
  have exactView : Result.ok (view chosen) = .ok (scan (view current) (options.map view)) := by
    simpa [rustView, run, Pure.pure] using rust_scan_correct current options
  rw [Result.ok_injective exactView]
  apply scan_retains_maximal_incumbent
  intro candidate present
  obtain ⟨original, listed, rfl⟩ := List.mem_map.mp present
  exact bounded original listed

/-- The scheduler owns in-flight items. Only a positive result of the Rust
comparison replay can create an in-flight item in this ownership model. -/
inductive RustReach : Ledger → Prop
  | start : RustReach initial
  | injection {state : Ledger} : RustReach state →
      RustReach { state with injected := state.injected + 1, queued := state.queued + 1 }
  | send {state : Ledger} (options : List Rated) (chosen : Rated) :
      RustReach state → 0 < state.queued →
      rustScan (0, 0#i64) options = .ok chosen → 0 < chosen.2.val →
      RustReach { state with queued := state.queued - 1, pending := state.pending + 1 }
  | accepted {state : Ledger} : RustReach state → 0 < state.pending →
      RustReach { state with pending := state.pending - 1, queued := state.queued + 1 }
  | delivery {state : Ledger} : RustReach state → 0 < state.pending →
      RustReach { state with pending := state.pending - 1, delivered := state.delivered + 1 }
  | loss {state : Ledger} : RustReach state → 0 < state.pending →
      RustReach { state with pending := state.pending - 1, dropped := state.dropped + 1 }
  | overflow {state : Ledger} : RustReach state →
      RustReach { state with injected := state.injected + 1, dropped := state.dropped + 1 }
  | duplicate {state : Ledger} : RustReach state → RustReach state

theorem rust_modeled_flow_conserved {state : Ledger} (history : RustReach state) : conserved state := by
  induction history with
  | start => simp [conserved, initial]
  | injection _ ih => exact move_preserves_conservation (.injection _) ih
  | send _ _ _ queued _ _ ih => exact move_preserves_conservation (.send _ queued) ih
  | accepted _ pending ih => exact move_preserves_conservation (.accepted _ pending) ih
  | delivery _ pending ih => exact move_preserves_conservation (.delivery _ pending) ih
  | loss _ pending ih => exact move_preserves_conservation (.loss _ pending) ih
  | overflow _ ih => exact move_preserves_conservation (.overflow _) ih
  | duplicate _ ih => exact ih

end BcpCollection
