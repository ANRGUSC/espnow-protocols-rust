import CoapConfirmable.Local
import CoapConfirmable.Network

open Aeneas Aeneas.Std

namespace CoapConfirmable

def rustReplay (seen : Bool) : List Bool → Result (Bool × Nat)
  | [] => .ok (seen, 0)
  | room :: rest => do
      let effect ← Generated.transition.first_effect seen room
      let (final, effects) ← rustReplay (seen || effect) rest
      pure (final, effects + effect.toNat)

theorem rust_replay_correct (seen : Bool) (arrivals : List Bool) :
    rustReplay seen arrivals = .ok (replay seen arrivals) := by
  induction arrivals generalizing seen with
  | nil => rfl
  | cons room rest ih => simp [rustReplay, rust_first_effect_correct, ih, replay, bind_ok, Pure.pure]

theorem rust_effect_once (seen : Bool) (arrivals : List Bool) :
    ∃ final count, rustReplay seen arrivals = .ok (final, count) ∧ count ≤ 1 := by
  exact ⟨(replay seen arrivals).1, (replay seen arrivals).2,
    rust_replay_correct seen arrivals, effect_once seen arrivals⟩

end CoapConfirmable
