import Trickle.Generated.Funs
import Trickle.Spec

open Aeneas Aeneas.Std

namespace Trickle

attribute [local simp] UScalar.eq_equiv UScalar.lt_equiv

theorem rust_permits_correct (c k : U16) :
    Generated.transition.permits c k = .ok (permits c.val k.val) := by
  first
  | by_cases disabled : k.val = 0 <;> by_cases below : c.val < k.val <;>
      simp [Generated.transition.permits, permits, disabled, below]
    done
  | fail "Rust Trickle redundancy gate differs from the Lean specification"

theorem rust_suppresses_at_redundancy (c k : U16)
    (positive : 0 < k.val) (reached : k.val ≤ c.val) :
    Generated.transition.permits c k = .ok false := by
  rw [rust_permits_correct, suppresses_at_redundancy positive reached]

end Trickle
