import CtpCollection.Generated.Funs
import CtpCollection.Spec

open Aeneas Aeneas.Std

namespace CtpCollection

theorem rust_decreasing_correct (sender receiver : U16) :
    Generated.rank_guard.decreasing sender receiver = .ok (decreasing sender.val receiver.val) := by
  first
  | by_cases strict : receiver.val < sender.val <;> by_cases bounded : sender.val ≤ 60000 <;>
      simp [Generated.rank_guard.decreasing, Generated.rank_guard.MAX_RANK, decreasing,
        UScalar.lt_equiv, UScalar.le_equiv, strict, bounded]
    done
  | fail "Rust CTP gradient differs from the Lean specification"

end CtpCollection
