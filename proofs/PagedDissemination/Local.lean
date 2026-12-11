import PagedDissemination.Generated.Funs
import PagedDissemination.Spec

open Aeneas Aeneas.Std

namespace PagedDissemination

private theorem rust_full (mask count : U8) :
    Generated.transition.contains_every_index mask count = .ok (full mask.val count.val) := by
  by_cases one : count.val = 1
  · simp [Generated.transition.contains_every_index, full, UScalar.eq_equiv, one]
  · by_cases two : count.val = 2
    · simp [Generated.transition.contains_every_index, full, UScalar.eq_equiv, one, two]
    · by_cases three : count.val = 3
      · simp [Generated.transition.contains_every_index, full, UScalar.eq_equiv, one, two, three]
      · by_cases four : count.val = 4 <;>
          simp [Generated.transition.contains_every_index, full, UScalar.eq_equiv, one, two, three, four]

theorem rust_page_ready_correct (mask count : U8) (actual expected : U16) :
    Generated.transition.page_ready mask count actual expected =
      .ok (pageReady mask.val count.val actual.val expected.val) := by
  first
  | cases complete : full mask.val count.val <;>
      simp [Generated.transition.page_ready, rust_full, pageReady, complete, UScalar.eq_equiv]
    done
  | fail "Rust page integrity gate differs from the Lean specification"

theorem rust_all_pages_ready_correct (mask count : U8) :
    Generated.transition.all_pages_ready mask count = .ok (full mask.val count.val) := by
  simpa [Generated.transition.all_pages_ready] using rust_full mask count

end PagedDissemination
