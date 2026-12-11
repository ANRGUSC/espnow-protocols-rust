import SprayAndWait.RustNetwork
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for result in [`SprayAndWait.rust_grant_half_correct,
      `SprayAndWait.rust_credits_never_exceed_initial,
      `SprayAndWait.rust_step_correct,
      `SprayAndWait.rust_replay_correct,
      `SprayAndWait.split_keeps_total,
      `SprayAndWait.credits_never_exceed_initial,
      `SprayAndWait.replayed_grant_does_not_mint,
      `SprayAndWait.lost_grant_can_remain_outstanding] do
    unless (← getEnv).contains result do
      throwError "missing proof {result}"
    let axioms ← collectAxioms result
    let unexpected := axioms.filter (fun axiomName => !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError "{result} uses unexpected axioms {unexpected}"
    logInfo m!"{result}: {axioms.toList}"
