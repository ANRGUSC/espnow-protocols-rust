import Init

namespace LeaderElection

structure Candidate where
  origin : Nat
  priority : Nat
  deriving DecidableEq, Repr

def Valid (candidate : Candidate) : Prop :=
  65 ≤ candidate.origin ∧ candidate.origin ≤ 90 ∧
    1 ≤ candidate.priority ∧ candidate.priority ≤ 100

instance (candidate : Candidate) : Decidable (Valid candidate) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def encode (candidate : Candidate) : List Nat :=
  [1, candidate.origin, candidate.priority]

def decode : List Nat → Option Candidate
  | [tag, origin, priority] =>
    let candidate : Candidate := ⟨origin, priority⟩
    if tag = 1 ∧ Valid candidate then some candidate else none
  | _ => none

def outranks (incoming best : Candidate) : Prop :=
  best.priority < incoming.priority ∨
    (best.priority = incoming.priority ∧ best.origin < incoming.origin)

instance (incoming best : Candidate) : Decidable (outranks incoming best) :=
  inferInstanceAs (Decidable (_ ∨ (_ ∧ _)))

def promotes (best incoming : Candidate) : Bool :=
  Decidable.decide (outranks incoming best)

def decide (seen : Bool) (best incoming : Candidate) : Option Bool :=
  if seen then none else some (promotes best incoming)

def atMost (a b : Candidate) : Prop :=
  a.priority < b.priority ∨ (a.priority = b.priority ∧ a.origin ≤ b.origin)

theorem atMost_refl (a : Candidate) : atMost a a :=
  Or.inr ⟨rfl, Nat.le_refl _⟩

theorem atMost_trans {a b c : Candidate} (first : atMost a b) (second : atMost b c) :
    atMost a c := by
  unfold atMost at *
  omega

theorem atMost_antisymm {a b : Candidate} (ab : atMost a b) (ba : atMost b a) : a = b := by
  cases a
  cases b
  simp only [atMost] at ab ba
  congr <;> omega

theorem promotes_spec (best incoming : Candidate) :
    promotes best incoming = true ↔ outranks incoming best := by
  simp [promotes]

theorem promotes_atMost {best incoming : Candidate} (wins : promotes best incoming = true) :
    atMost best incoming := by
  have h := (promotes_spec _ _).mp wins
  unfold outranks at h
  unfold atMost
  omega

theorem no_promote_atMost {best incoming : Candidate} (loses : promotes best incoming = false) :
    atMost incoming best := by
  have h : ¬ outranks incoming best := by
    intro higher
    have win := (promotes_spec _ _).mpr higher
    simp [loses] at win
  unfold outranks at h
  unfold atMost
  omega

theorem decode_encode (candidate : Candidate) (valid : Valid candidate) :
    decode (encode candidate) = some candidate := by
  cases candidate
  simpa [decode, encode] using valid

theorem decode_exact {bytes : List Nat} {candidate : Candidate} :
    decode bytes = some candidate ↔ bytes = encode candidate ∧ Valid candidate := by
  rcases bytes with _ | ⟨tag, _ | ⟨origin, _ | ⟨priority, _ | ⟨extra, rest⟩⟩⟩⟩
  all_goals simp [decode, encode]
  cases candidate with
  | mk otherOrigin otherPriority =>
    simp only [Candidate.mk.injEq]
    by_cases tagOK : tag = 1
    · subst tag
      simp only [true_and]
      by_cases valid : Valid ⟨origin, priority⟩
      · simp [valid]
        intro hOrigin hPriority
        simpa [← hOrigin, ← hPriority] using valid
      · simp [valid]
        intro hOrigin hPriority
        simpa [← hOrigin, ← hPriority] using valid
    · simp [tagOK]

end LeaderElection
