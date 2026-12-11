import SprayAndWait.Generated.Funs
import SprayAndWait.Spec

open Aeneas Aeneas.Std

namespace SprayAndWait

def rustGrantHalf (held : U8) : Result Nat := do
  let value ← Generated.transition.grant_half held
  pure value.val

theorem rust_grant_half_correct (held : U8) :
    rustGrantHalf held = .ok (grantHalf held.val) := by
  first
  | obtain ⟨half, divides, halfValue⟩ := UScalar.div_spec held (y := 2#u8) (by decide)
    change half.val = held.val / 2 at halfValue
    simp [rustGrantHalf, Generated.transition.grant_half, divides, halfValue, grantHalf, Pure.pure]
    done
  | fail "Rust Spray and Wait split differs from the Lean specification"

end SprayAndWait
