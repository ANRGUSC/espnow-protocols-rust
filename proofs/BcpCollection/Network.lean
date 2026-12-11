import BcpCollection.Spec

namespace BcpCollection

theorem updates_only_on_strict_improvement (current candidate : Candidate)
    (tie : current.score = candidate.score) : better current candidate = current := by
  simp [better, improves, tie]

private theorem better_ge (current candidate : Candidate) :
    current.score ≤ (better current candidate).score ∧ candidate.score ≤ (better current candidate).score := by
  by_cases betterScore : current.score < candidate.score
  · simp [better, improves, betterScore, Int.le_of_lt betterScore]
  · have le : candidate.score ≤ current.score := by omega
    simp [better, improves, betterScore, le]

theorem scan_bounds (initial : Candidate) (candidates : List Candidate) :
    initial.score ≤ (scan initial candidates).score ∧
    ∀ candidate ∈ candidates, candidate.score ≤ (scan initial candidates).score := by
  induction candidates generalizing initial with
  | nil => simp [scan]
  | cons head tail ih =>
    have next := ih (better initial head)
    refine ⟨Int.le_trans (better_ge initial head).1 next.1, ?_⟩
    intro candidate membership
    rcases List.mem_cons.mp membership with equal | rest
    · subst candidate
      exact Int.le_trans (better_ge initial head).2 next.1
    · exact next.2 candidate rest

theorem scan_retains_maximal_incumbent (current : Candidate) (candidates : List Candidate)
    (bounded : ∀ candidate ∈ candidates, candidate.score ≤ current.score) : scan current candidates = current := by
  induction candidates with
  | nil => rfl
  | cons head tail ih =>
    have below := bounded head List.mem_cons_self
    have notImprovement : ¬ current.score < head.score := by omega
    have retained : better current head = current := by simp [better, improves, notImprovement]
    change scan (better current head) tail = current
    rw [retained]
    exact ih fun candidate occurs => bounded candidate (List.mem_cons_of_mem _ occurs)

theorem positive_choice_exists_iff (candidates : List Candidate) :
    0 < (scan wait candidates).score ↔ ∃ candidate ∈ candidates, 0 < candidate.score := by
  have origin : ∀ current options, scan current options = current ∨ scan current options ∈ options := by
    intro current options
    induction options generalizing current with
    | nil => simp [scan]
    | cons head tail ih =>
      rcases ih (better current head) with unchanged | found
      · change scan current (head :: tail) = better current head at unchanged
        rw [unchanged]
        unfold better
        split
        · exact Or.inr List.mem_cons_self
        · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ found)
  constructor
  · intro positive
    rcases origin wait candidates with empty | winner
    · rw [empty] at positive
      simp [wait] at positive
    · exact ⟨_, winner, positive⟩
  · rintro ⟨candidate, present, positive⟩
    exact Int.lt_of_lt_of_le positive ((scan_bounds wait candidates).2 candidate present)

theorem move_preserves_conservation {state next : Ledger} (move : Move state next)
    (balanced : conserved state) : conserved next := by
  cases move <;> simp [conserved] at * <;> omega

end BcpCollection
