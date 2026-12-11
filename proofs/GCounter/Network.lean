import GCounter.Spec

namespace GCounter

def replay (current : Nat) : List Nat → Nat
  | [] => current
  | offered :: rest => replay (mergeWord current offered) rest

theorem initial_lower_bound (current : Nat) (inputs : List Nat) :
    current ≤ replay current inputs := by
  induction inputs generalizing current with
  | nil => simp [replay]
  | cons x xs ih =>
      exact Nat.le_trans (Nat.le_max_left current x) (ih (mergeWord current x))

theorem delivered_lower_bound (current : Nat) {value : Nat} {inputs : List Nat}
    (delivered : value ∈ inputs) : value ≤ replay current inputs := by
  induction inputs generalizing current with
  | nil => simp at delivered
  | cons x xs ih =>
      rcases List.mem_cons.mp delivered with same | later
      · subst x
        exact Nat.le_trans (Nat.le_max_right current value)
          (initial_lower_bound (mergeWord current value) xs)
      · exact ih (mergeWord current x) later

theorem upper_bound {current limit : Nat} {inputs : List Nat} (seed : current ≤ limit)
    (authentic : ∀ x ∈ inputs, x ≤ limit) : replay current inputs ≤ limit := by
  induction inputs generalizing current with
  | nil => exact seed
  | cons x xs ih =>
      apply ih
      · exact Nat.max_le_of_le_of_le seed (authentic x (by simp))
      · intro y member
        exact authentic y (by simp [member])

theorem convergence_after_final_delivery {current limit : Nat} {inputs : List Nat}
    (seed : current ≤ limit) (authentic : ∀ x ∈ inputs, x ≤ limit)
    (covered : current = limit ∨ limit ∈ inputs) : replay current inputs = limit := by
  apply Nat.le_antisymm (upper_bound seed authentic)
  rcases covered with own | received
  · simpa [own] using initial_lower_bound current inputs
  · exact delivered_lower_bound current received

theorem duplicate_or_stale_does_not_decrease :
    replay 2 [5, 5, 1] = 5 := by decide

theorem isolated_replicas_can_differ : replay 1 [] ≠ replay 2 [] := by decide

end GCounter
