import PagedDissemination.RustNetwork
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for result in [`PagedDissemination.page_ready_exact,
      `PagedDissemination.staged_certificate_covers_manifest,
      `PagedDissemination.missing_page_cannot_stage,
      `PagedDissemination.rust_page_ready_correct,
      `PagedDissemination.rust_all_pages_ready_correct,
      `PagedDissemination.rust_staged_certificate_covers_manifest] do
    unless (← getEnv).contains result do
      throwError "missing proof {result}"
    let axioms ← collectAxioms result
    let unexpected := axioms.filter (fun axiomName => !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError "{result} uses unexpected axioms {unexpected}"
    logInfo m!"{result}: {axioms.toList}"
