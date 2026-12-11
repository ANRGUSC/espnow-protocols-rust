import Trickle.Spec

namespace Trickle

structure Decision where
  qualifies : Bool
  consistent : Nat

/-- The prefix is for a single retained generation. The adapter supplies
the current-generation/time-window check. An eligible timer consumes the
decision even when redundant; duplicates or old timers cannot redo it. -/
def replay (k : Nat) (decided : Bool) : List Decision → Nat
  | [] => 0
  | event :: rest =>
      if decided || !event.qualifies then
        replay k decided rest
      else
        (permits event.consistent k).toNat + replay k true rest

theorem consumed_generation_is_quiet (k : Nat) (events : List Decision) :
    replay k true events = 0 := by
  induction events with
  | nil => rfl
  | cons event rest ih => simpa [replay] using ih

theorem at_most_one_per_generation (k : Nat) (decided : Bool) (events : List Decision) :
    replay k decided events ≤ 1 := by
  induction events with
  | nil => simp [replay]
  | cons event rest ih =>
      cases gate : (decided || !event.qualifies)
      · rw [replay, if_neg (by simp [gate]), consumed_generation_is_quiet]
        cases permits event.consistent k <;> decide
      · simpa [replay, gate] using ih

theorem one_when_sparse :
    replay 2 false [⟨true, 1⟩, ⟨true, 0⟩] = 1 := by decide

theorem equality_suppresses_and_consumes :
    replay 2 false [⟨true, 2⟩, ⟨true, 0⟩] = 0 := by decide

end Trickle
