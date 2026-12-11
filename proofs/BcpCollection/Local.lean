import BcpCollection.Generated.Funs
import BcpCollection.Spec

open Aeneas Aeneas.Std

namespace BcpCollection

theorem rust_improves_correct (highest challenger : I64) :
    Generated.selection.improves highest challenger = .ok (improves highest.val challenger.val) := by
  first
  | simp [Generated.selection.improves, improves, IScalar.lt_equiv]
    done
  | fail "Rust BCP choice differs from the Lean specification"

end BcpCollection
