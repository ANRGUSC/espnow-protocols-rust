import GCounter.RustNetwork
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for result in [`GCounter.rust_merge_word_correct,
      `GCounter.rust_replicas_agree_after_final_delivery,
      `GCounter.choose_value,
      `GCounter.rust_replay_correct,
      `GCounter.rust_convergence_after_final_delivery,
      `GCounter.convergence_after_final_delivery,
      `GCounter.duplicate_or_stale_does_not_decrease,
      `GCounter.isolated_replicas_can_differ] do
    unless (← getEnv).contains result do
      throwError "missing proof {result}"
    let axioms ← collectAxioms result
    let unexpected := axioms.filter (fun axiomName => !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError "{result} uses unexpected axioms {unexpected}"
    logInfo m!"{result}: {axioms.toList}"
