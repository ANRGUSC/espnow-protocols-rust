import StabilizingRing.Spec

namespace StabilizingRing

theorem register_cases (register : Fin 3) : register = 0 ∨ register = 1 ∨ register = 2 := by
  have possibilities : register.val = 0 ∨ register.val = 1 ∨ register.val = 2 := by omega
  rcases possibilities with first | second | third
  · exact .inl (Fin.ext first)
  · exact .inr (.inl (Fin.ext second))
  · exact .inr (.inr (Fin.ext third))

theorem enabled_nonempty (start : Ring) : (moves start).isEmpty = false := by
  obtain ⟨a,b,c⟩ := start
  rcases register_cases a with rfl | rfl | rfl <;>
    rcases register_cases b with rfl | rfl | rfl <;>
    rcases register_cases c with rfl | rfl | rfl <;> decide

theorem legitimate_closed (start next : Ring) (legit : legitimate start = true)
    (move : next ∈ moves start) : legitimate next = true := by
  have allGood : ∀ s : Ring, legitimate s = true → (moves s).all legitimate = true := by
    intro s
    obtain ⟨a,b,c⟩ := s
    rcases register_cases a with rfl | rfl | rfl <;>
      rcases register_cases b with rfl | rfl | rfl <;>
      rcases register_cases c with rfl | rfl | rfl <;> decide
  exact List.all_eq_true.mp (allGood start legit) next move

theorem three_node_settles_after_two_moves (start : Ring) : settlesWithin 2 start = true := by
  obtain ⟨a,b,c⟩ := start
  rcases register_cases a with rfl | rfl | rfl <;>
    rcases register_cases b with rfl | rfl | rfl <;>
    rcases register_cases c with rfl | rfl | rfl <;> decide

theorem settles_preserved_after_move (start next : Ring) (steps : Nat)
    (bound : settlesWithin (steps + 1) start = true) (step : next ∈ moves start) :
    settlesWithin steps next = true := by
  have already : ∀ fuel ring, legitimate ring = true → settlesWithin fuel ring = true := by
    intro fuel ring legit
    cases fuel <;> simp [settlesWithin, legit]
  cases legit : legitimate start with
  | true => exact already steps next (legitimate_closed start next legit step)
  | false =>
      have successors : (moves start).all (settlesWithin steps) = true := by
        simpa only [settlesWithin, legit, Bool.false_or] using bound
      exact List.all_eq_true.mp successors next step

end StabilizingRing
