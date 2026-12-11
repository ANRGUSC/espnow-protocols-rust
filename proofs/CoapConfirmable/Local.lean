import CoapConfirmable.Generated.Funs
import CoapConfirmable.Spec

open Aeneas Aeneas.Std

namespace CoapConfirmable

theorem rust_first_effect_correct (seen room : Bool) :
    Generated.transition.first_effect seen room = .ok (firstEffect seen room) := by
  first
  | cases seen <;> cases room <;> rfl
    done
  | fail "Rust CoAP duplicate gate differs from the Lean specification"

end CoapConfirmable
