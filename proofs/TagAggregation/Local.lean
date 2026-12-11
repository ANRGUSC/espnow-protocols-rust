import TagAggregation.Generated.Funs
import TagAggregation.Spec

open Aeneas Aeneas.Std

namespace TagAggregation

theorem rust_admits_child_correct (openNow current waiting shape : Bool) :
    Generated.transition.admits_child openNow current waiting shape =
      .ok (admitsChild openNow current waiting shape) := by
  first
  | cases openNow <;> cases current <;> cases waiting <;> cases shape <;> rfl
    done
  | fail "Rust TAG child gate differs from the Lean specification"

end TagAggregation
