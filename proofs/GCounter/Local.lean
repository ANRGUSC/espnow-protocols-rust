import GCounter.Generated.Funs
import GCounter.Spec

open Aeneas Aeneas.Std

namespace GCounter

attribute [local simp] UScalar.lt_equiv

def choose (current offered : U32) : U32 :=
  if current.val < offered.val then offered else current

theorem rust_merge_word_correct (current offered : U32) :
    Generated.transition.merge_word current offered = .ok (choose current offered) := by
  first
  | by_cases larger : current.val < offered.val <;>
      simp [Generated.transition.merge_word, choose, larger]
    done
  | fail "Rust G-counter merge differs from the Lean specification"

theorem choose_value (current offered : U32) :
    (choose current offered).val = mergeWord current.val offered.val := by
  by_cases larger : current.val < offered.val
  · simp [choose, mergeWord, larger, Nat.max_eq_right (Nat.le_of_lt larger)]
  · simp [choose, mergeWord, larger, Nat.max_eq_left (Nat.le_of_not_gt larger)]

end GCounter
