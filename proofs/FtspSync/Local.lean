import FtspSync.Generated.Funs
import FtspSync.Spec

open Aeneas Aeneas.Std

namespace FtspSync

theorem rust_holdover_fresh_correct (age allowance : U32) :
    Generated.transition.holdover_fresh age allowance = .ok (freshAge age.val allowance.val) := by
  first
  | simp [Generated.transition.holdover_fresh, freshAge, UScalar.le_equiv]
    done
  | fail "Rust FTSP holdover guard differs from the Lean specification"

end FtspSync
