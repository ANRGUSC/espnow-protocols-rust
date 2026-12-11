import TagAggregation.Local
import TagAggregation.Network

open Aeneas Aeneas.Std

namespace TagAggregation

def rustStep (state : Ledger) (arrival : Arrival) : Result Ledger := do
  let admitted ← Generated.transition.admits_child true arrival.current
    (decide (arrival.report ∈ state.pending)) arrival.shape
  pure (if admitted then applyReport state arrival.report else state)

theorem rust_step_correct (state : Ledger) (arrival : Arrival) :
    rustStep state arrival = .ok (step state arrival) := by
  cases admitted : admitsChild true arrival.current (decide (arrival.report ∈ state.pending)) arrival.shape <;>
    simp [rustStep, rust_admits_child_correct, step, admit, bind_ok, Pure.pure, admitted]

def rustReplay (state : Ledger) : List Arrival → Result Ledger
  | [] => .ok state
  | arrival :: rest => do
      let next ← rustStep state arrival
      rustReplay next rest

theorem rust_replay_correct (state : Ledger) (arrivals : List Arrival) :
    rustReplay state arrivals = .ok (replay state arrivals) := by
  induction arrivals generalizing state with
  | nil => rfl
  | cons arrival rest ih => simp [rustReplay, rust_step_correct, replay, ih, bind_ok]

theorem rust_complete_epoch_exact (sample : Int) (expected : List Report) (arrivals : List Arrival)
    {final : Ledger} (ran : rustReplay ⟨⟨sample, 1⟩, expected⟩ arrivals = .ok final)
    (complete : final.pending = []) :
    final.collected = (⟨sample, 1⟩ : Aggregate).add (total expected) := by
  rw [rust_replay_correct] at ran
  cases Result.ok_injective ran
  exact complete_epoch_exact sample expected arrivals complete

end TagAggregation
