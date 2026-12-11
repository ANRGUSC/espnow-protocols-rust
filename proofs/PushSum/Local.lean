import PushSum.Generated.Funs
import PushSum.Spec

open Aeneas Aeneas.Std

namespace PushSum

private theorem successful_result {m : Result α} {post : α → Prop} (success : WP.spec m post) :
    ∃ value, m = .ok value ∧ post value := by
  cases m with
  | ret result => exact ⟨result, rfl, (WP.spec_ok result).mp success⟩
  | vis effect cont => simp at success
  | div => simp at success

def rustSplit (value : U32) : Result (Nat × Nat) := do
  let (kept, sent) ← Generated.transition.split value
  pure (kept.val, sent.val)

theorem rust_split_correct (value : U32) : rustSplit value = .ok (split value.val) := by
  first
  | have nonzero : (2#u32 : U32).val ≠ 0 := by decide
    obtain ⟨sent, divides, sentValue⟩ := UScalar.div_spec value nonzero
    have sentValue' : sent.val = value.val / 2 := by simpa using sentValue
    have within : sent.val ≤ value.val := by rw [sentValue']; exact Nat.div_le_self _ _
    obtain ⟨kept, subtracts, keptValue, _⟩ := successful_result (U32.sub_spec (x := value) (y := sent) within)
    simp [rustSplit, Generated.transition.split, divides, subtracts, keptValue, sentValue', split, Pure.pure]
    done
  | fail "Rust Push-Sum split differs from the Lean specification"

end PushSum
