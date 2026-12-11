import StabilizingRing.Generated.Funs
import StabilizingRing.Spec

open Aeneas Aeneas.Std

namespace StabilizingRing

private theorem successful_result {m : Result α} {post : α → Prop} (success : WP.spec m post) :
    ∃ value, m = .ok value ∧ post value := by
  cases m with
  | ret result => exact ⟨result, rfl, (WP.spec_ok result).mp success⟩
  | vis effect cont => simp at success
  | div => simp at success

def rustNext (bottom : Bool) (value read modulus : U16) : Result (Option Nat) := do
  let result ← Generated.transition.next_register bottom value read modulus
  pure (result.map (fun register => register.val))

attribute [local simp] UScalar.eq_equiv UScalar.lt_equiv UScalar.le_equiv

theorem rust_next_register_correct (bottom : Bool) (value read modulus : U16) :
    rustNext bottom value read modulus = .ok (nextRegister bottom value.val read.val modulus.val) := by
  first
  | by_cases low : modulus.val < 2
    · simp [rustNext, Generated.transition.next_register, nextRegister, Pure.pure, low]
    · by_cases high : 256 < modulus.val
      · simp [rustNext, Generated.transition.next_register, nextRegister, Pure.pure, low, high]
      · by_cases invalidValue : modulus.val ≤ value.val
        · simp [rustNext, Generated.transition.next_register, nextRegister, Pure.pure, low, high, invalidValue]
        · by_cases invalidRead : modulus.val ≤ read.val
          · simp [rustNext, Generated.transition.next_register, nextRegister, Pure.pure, low, high, invalidValue, invalidRead]
          · cases bottom with
            | false =>
                by_cases same : read.val = value.val <;>
                  simp [rustNext, Generated.transition.next_register, nextRegister, Pure.pure, low, high,
                    invalidValue, invalidRead, same, Ne.symm]
            | true =>
                by_cases same : read.val = value.val
                · have within : value.val + (1#u16 : U16).val ≤ U16.max := by scalar_tac
                  obtain ⟨incremented, adds, added⟩ := successful_result
                    (U16.add_spec (x := value) (y := 1#u16) within)
                  have added' : incremented.val = value.val + 1 := by simpa using added
                  by_cases wraps : value.val + 1 = modulus.val <;>
                    simp [rustNext, Generated.transition.next_register, nextRegister, Pure.pure, low, high,
                      invalidValue, invalidRead, same, adds, added', wraps]
                · simp [rustNext, Generated.transition.next_register, nextRegister, Pure.pure, low, high,
                    invalidValue, invalidRead, same, Ne.symm]
    done
  | fail "Rust stabilizing ring transition differs from the Lean specification"

end StabilizingRing
