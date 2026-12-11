import StabilizingRing.RustNetwork
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for result in [`StabilizingRing.enabled_nonempty,
      `StabilizingRing.legitimate_closed,
      `StabilizingRing.three_node_settles_after_two_moves,
      `StabilizingRing.rust_next_register_correct,
      `StabilizingRing.rust_step_refines,
      `StabilizingRing.rust_legitimate_closed,
      `StabilizingRing.rust_three_node_settles_after_two_moves] do
    unless (← getEnv).contains result do
      throwError "missing proof {result}"
    let axioms ← collectAxioms result
    let unexpected := axioms.filter (fun axiomName => !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError "{result} uses unexpected axioms {unexpected}"
    logInfo m!"{result}: {axioms.toList}"
