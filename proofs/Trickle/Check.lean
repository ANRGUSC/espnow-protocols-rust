import Trickle.RustNetwork
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for result in [`Trickle.rust_permits_correct,
      `Trickle.rust_one_decision_per_generation,
      `Trickle.rust_suppresses_at_redundancy,
      `Trickle.rust_replay_correct,
      `Trickle.at_most_one_per_generation,
      `Trickle.consumed_generation_is_quiet,
      `Trickle.one_when_sparse,
      `Trickle.equality_suppresses_and_consumes] do
    unless (← getEnv).contains result do
      throwError "missing proof {result}"
    let axioms ← collectAxioms result
    let unexpected := axioms.filter (fun axiomName => !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError "{result} uses unexpected axioms {unexpected}"
    logInfo m!"{result}: {axioms.toList}"
