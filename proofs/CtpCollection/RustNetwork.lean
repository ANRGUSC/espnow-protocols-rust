import CtpCollection.Local
import CtpCollection.Network

open Aeneas Aeneas.Std

namespace CtpCollection

/-- Every hop in this path passed the extracted data-path rank guard using one
common snapshot. Suitability of a cached advertised rank is a separate premise. -/
inductive RustPath (rank : Nat → U16) : Nat → Nat → Prop
  | edge {start finish : Nat} :
      Generated.rank_guard.decreasing (rank start) (rank finish) = .ok true → RustPath rank start finish
  | extend {start next finish : Nat} :
      Generated.rank_guard.decreasing (rank start) (rank next) = .ok true →
      RustPath rank next finish → RustPath rank start finish

theorem rust_path_correct {rank : Nat → U16} {start finish : Nat} (path : RustPath rank start finish) :
    Path (fun node => (rank node).val) start finish := by
  induction path with
  | edge test =>
    rw [rust_decreasing_correct] at test
    exact .edge (Result.ok_injective test)
  | extend test _ ih =>
    rw [rust_decreasing_correct] at test
    exact .extend (Result.ok_injective test) ih

theorem rust_path_strictly_decreases {rank : Nat → U16} {start finish : Nat}
    (path : RustPath rank start finish) : (rank finish).val < (rank start).val :=
  path_decreases (rust_path_correct path)

theorem rust_fixed_snapshot_has_no_cycle {rank : Nat → U16} {node : Nat} : ¬ RustPath rank node node :=
  fun cycle => fixed_snapshot_has_no_cycle (rust_path_correct cycle)

end CtpCollection
