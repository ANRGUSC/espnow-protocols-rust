import FtspSync.RustNetwork
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for result in [`FtspSync.basis_exact,
      `FtspSync.reporting_basis_fresh,
      `FtspSync.no_refresh_expires,
      `FtspSync.deadline_inclusive,
      `FtspSync.rust_holdover_fresh_correct,
      `FtspSync.rust_reporting_basis_fresh,
      `FtspSync.rust_no_refresh_expires,
      `FtspSync.affine_error_bound,
      `FtspSync.rust_report_conditional_error] do
    unless (← getEnv).contains result do
      throwError "missing proof {result}"
    let axioms ← collectAxioms result
    let unexpected := axioms.filter (fun axiomName => !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError "{result} uses unexpected axioms {unexpected}"
    logInfo m!"{result}: {axioms.toList}"
