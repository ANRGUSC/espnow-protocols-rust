import OrwForwarding.Generated.Funs
import OrwForwarding.Spec

open Aeneas Aeneas.Std

namespace OrwForwarding

theorem rust_forward_eligible_correct (previous rank : U16) :
    Generated.transition.forward_eligible previous rank =
      .ok (decide (rank.val < previous.val)) := by
  first
  | simp [Generated.transition.forward_eligible, UScalar.lt_equiv]
    done
  | fail "ORW forwarding gate differs from strict rank descent"

end OrwForwarding
