import SprayAndWait.Local
import SprayAndWait.Network

open Aeneas Aeneas.Std

namespace SprayAndWait

inductive RustEvent
  | reserve (holding : U8)
  | accept (grant : Nat)
  | reserveDirect
  | delivered
  | replayOrLoss

def RustEvent.model : RustEvent → Event
  | .reserve holding => .reserve holding.val
  | .accept grant => .accept grant
  | .reserveDirect => .reserveDirect
  | .delivered => .delivered
  | .replayOrLoss => .replayOrLoss

def rustStep (state : Ledger) : RustEvent → Result Ledger
  | .reserve holding => do
      let grant ← rustGrantHalf holding
      pure (reserve state holding.val grant)
  | event => .ok (step state event.model)

theorem rust_step_correct (state : Ledger) (event : RustEvent) :
    rustStep state event = .ok (step state event.model) := by
  cases event <;> simp [rustStep, RustEvent.model, step, rust_grant_half_correct, bind_ok, Pure.pure]

def rustReplay (state : Ledger) : List RustEvent → Result Ledger
  | [] => .ok state
  | event :: rest => do
      let next ← rustStep state event
      rustReplay next rest

theorem rust_replay_correct (state : Ledger) (events : List RustEvent) :
    rustReplay state events = .ok (replay state (events.map RustEvent.model)) := by
  induction events generalizing state with
  | nil => rfl
  | cons event rest ih => simp [rustReplay, rust_step_correct, replay, ih, bind_ok]

theorem rust_credits_never_exceed_initial (initial : Ledger) (events : List RustEvent) :
    ∃ final, rustReplay initial events = .ok final ∧ credits final ≤ credits initial :=
  ⟨_, rust_replay_correct initial events, credits_never_exceed_initial _ _⟩

end SprayAndWait
