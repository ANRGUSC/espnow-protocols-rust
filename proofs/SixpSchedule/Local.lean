import SixpSchedule.Generated.Funs
import SixpSchedule.Spec

open Aeneas Aeneas.Std

namespace SixpSchedule

theorem rust_matches_confirm_correct (offeredSlot offeredChannel slot channel : U8) :
    Generated.transition.matching_confirm offeredSlot offeredChannel slot channel =
      .ok (if offeredSlot = slot then decide (offeredChannel = channel) else false) := by
  first
  | by_cases sameSlot : offeredSlot = slot <;>
      simp [Generated.transition.matching_confirm, sameSlot]
    done
  | fail "6P confirmation guard differs from the offered cell"

theorem rust_valid_cell_correct (slot channel : U8) :
    Generated.transition.valid_cell slot channel =
      .ok (if slot.val < 32 then decide (channel.val < 16) else false) := by
  by_cases allowed : slot.val < 32 <;>
    simp [Generated.transition.valid_cell, UScalar.lt_equiv, allowed]

end SixpSchedule
