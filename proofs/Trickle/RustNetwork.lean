import Trickle.Local
import Trickle.Network

open Aeneas Aeneas.Std

namespace Trickle

structure RustDecision where
  qualifies : Bool
  consistent : U16

def RustDecision.model (event : RustDecision) : Decision := ⟨event.qualifies, event.consistent.val⟩

def rustReplay (k : U16) (decided : Bool) : List RustDecision → Result Nat
  | [] => .ok 0
  | event :: rest =>
      if decided || !event.qualifies then
        rustReplay k decided rest
      else do
        let allowed ← Generated.transition.permits event.consistent k
        let forwards ← rustReplay k true rest
        pure (allowed.toNat + forwards)

theorem rust_replay_correct (k : U16) (decided : Bool) (events : List RustDecision) :
    rustReplay k decided events = .ok (replay k.val decided (events.map RustDecision.model)) := by
  induction events generalizing decided with
  | nil => rfl
  | cons event rest ih =>
      by_cases gate : (decided || !event.qualifies) = true <;>
        simp [rustReplay, replay, RustDecision.model, gate, ih, rust_permits_correct, bind_ok, Pure.pure]

theorem rust_one_decision_per_generation (k : U16) (decided : Bool) (events : List RustDecision) :
    ∃ forwards, rustReplay k decided events = .ok forwards ∧ forwards ≤ 1 :=
  ⟨_, rust_replay_correct k decided events, at_most_one_per_generation _ _ _⟩

end Trickle
