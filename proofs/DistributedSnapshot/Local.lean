import DistributedSnapshot.Generated.Funs
import DistributedSnapshot.Spec

open Aeneas Aeneas.Std

namespace DistributedSnapshot

theorem rust_records_crossing_correct (recording closed : Bool) :
    Generated.transition.records_crossing recording closed = .ok (recordsCrossing recording closed) := by
  first
  | cases recording <;> cases closed <;> simp [Generated.transition.records_crossing, recordsCrossing]
    done
  | fail "Rust snapshot recording gate differs from the Lean specification"

end DistributedSnapshot
