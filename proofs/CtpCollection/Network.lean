import CtpCollection.Spec

namespace CtpCollection

theorem path_decreases {rank : Nat → Nat} {start finish : Nat} (path : Path rank start finish) :
    rank finish < rank start := by
  induction path with
  | edge edge => exact (of_decide_eq_true edge).1
  | extend edge _ ih => exact Nat.lt_trans ih (of_decide_eq_true edge).1

theorem fixed_snapshot_has_no_cycle {rank : Nat → Nat} {node : Nat} : ¬ Path rank node node :=
  fun cycle => Nat.lt_irrefl _ (path_decreases cycle)

/-- Cached ranks are 100 and 200 across the two local selections; actual current
rank at the second node has grown to 300. The directed cycle can be installed
from the mismatched views, but its A-to-B data-path check detects it. -/
theorem stale_snapshot_requires_repair :
    decreasing 200 100 = true ∧ decreasing 300 200 = true ∧ decreasing 200 300 = false := by
  decide

end CtpCollection
