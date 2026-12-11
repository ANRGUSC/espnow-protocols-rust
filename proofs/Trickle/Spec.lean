import Std

namespace Trickle

def permits (c k : Nat) : Bool := decide (k = 0 ∨ c < k)

theorem suppresses_at_redundancy {c k : Nat} (positive : 0 < k) (reached : k ≤ c) :
    permits c k = false := by
  have notBelow : ¬ c < k := by omega
  have nonzero : k ≠ 0 := by omega
  simp [permits, notBelow, nonzero]

end Trickle
