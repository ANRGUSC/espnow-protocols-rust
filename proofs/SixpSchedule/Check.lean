import SixpSchedule.RustNetwork
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for result in [`SixpSchedule.rust_matches_confirm_correct, `SixpSchedule.rust_valid_cell_correct,
      `SixpSchedule.sameCell_eq, `SixpSchedule.completed_cells_complementary,
      `SixpSchedule.lost_confirmation_can_leave_one_sided,
      `SixpSchedule.rust_completed_cells_complementary] do
    unless (← getEnv).contains result do
      throwError "missing proof {result}"
    let axioms ← collectAxioms result
    unless (axioms.filter (fun axiomName => !allowed.contains axiomName)).isEmpty do
      throwError "{result} uses unexpected axioms {axioms.toList}"
