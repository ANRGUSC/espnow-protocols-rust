import TagAggregation.RustNetwork
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for result in [`TagAggregation.rust_admits_child_correct,
      `TagAggregation.rust_complete_epoch_exact,
      `TagAggregation.rust_step_correct,
      `TagAggregation.rust_replay_correct,
      `TagAggregation.complete_epoch_exact,
      `TagAggregation.replay_preserves,
      `TagAggregation.stale_report_leaves_child_pending,
      `TagAggregation.repeated_child_contributes_once] do
    unless (← getEnv).contains result do
      throwError "missing proof {result}"
    let axioms ← collectAxioms result
    let unexpected := axioms.filter (fun axiomName => !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError "{result} uses unexpected axioms {unexpected}"
    logInfo m!"{result}: {axioms.toList}"
