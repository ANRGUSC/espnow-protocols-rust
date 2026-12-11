import StabilizingRing.Local
import StabilizingRing.Network

open Aeneas Aeneas.Std

namespace StabilizingRing

def RustRead (bottom : Bool) (currentRegister predecessor after : Fin 3) : Prop :=
  ∃ current left : U16, current.val = currentRegister.val ∧ left.val = predecessor.val ∧
    rustNext bottom current left 3#u16 = .ok (some after.val)

inductive RustStep : Ring → Ring → Prop where
  | bottom (ring : Ring) (after : Fin 3) (read : RustRead true ring.a ring.c after) :
      RustStep ring { ring with a := after }
  | middle (ring : Ring) (after : Fin 3) (read : RustRead false ring.b ring.a after) :
      RustStep ring { ring with b := after }
  | top (ring : Ring) (after : Fin 3) (read : RustRead false ring.c ring.b after) :
      RustStep ring { ring with c := after }

private theorem read_refines (read : RustRead bottom currentRegister predecessor after) :
    nextRegister bottom currentRegister.val predecessor.val 3 = some after.val := by
  obtain ⟨current, left, before, sensed, ran⟩ := read
  rw [rust_next_register_correct] at ran
  simpa [before, sensed] using Result.ok_injective ran

private theorem bottom_decoded (currentRegister predecessor after : Fin 3) :
    nextRegister true currentRegister.val predecessor.val 3 = some after.val →
      predecessor = currentRegister ∧ after = currentRegister + 1 := by
  rcases register_cases currentRegister with rfl | rfl | rfl <;>
    rcases register_cases predecessor with rfl | rfl | rfl <;>
    rcases register_cases after with rfl | rfl | rfl <;> decide

private theorem follower_decoded (currentRegister predecessor after : Fin 3) :
    nextRegister false currentRegister.val predecessor.val 3 = some after.val →
      predecessor ≠ currentRegister ∧ after = predecessor := by
  rcases register_cases currentRegister with rfl | rfl | rfl <;>
    rcases register_cases predecessor with rfl | rfl | rfl <;>
    rcases register_cases after with rfl | rfl | rfl <;> decide

theorem rust_step_refines (step : RustStep start after) : after ∈ moves start := by
  cases step with
  | bottom =>
      rename_i read
      obtain ⟨same, rfl⟩ := bottom_decoded _ _ _ (read_refines read)
      simp [moves, same]
  | middle =>
      rename_i read
      obtain ⟨diff, rfl⟩ := follower_decoded _ _ _ (read_refines read)
      simp [moves, diff]
  | top =>
      rename_i read
      obtain ⟨diff, rfl⟩ := follower_decoded _ _ _ (read_refines read)
      simp [moves, diff]

theorem rust_legitimate_closed (legit : legitimate start = true) (step : RustStep start after) :
    legitimate after = true := legitimate_closed start after legit (rust_step_refines step)

theorem rust_three_node_settles_after_two_moves (first : RustStep start middle) (last : RustStep middle after) :
    legitimate after = true := by
  have remaining := settles_preserved_after_move start middle 1 (three_node_settles_after_two_moves start) (rust_step_refines first)
  exact settles_preserved_after_move middle after 0 remaining (rust_step_refines last)

end StabilizingRing
