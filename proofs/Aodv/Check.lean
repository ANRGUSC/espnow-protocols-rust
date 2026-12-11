import Aodv.Cache
import Aodv.Codec
import Aodv.RustNetwork
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for result in [`Aodv.rust_decode_request_correct, `Aodv.rust_decode_reply_correct,
      `Aodv.rust_encode_request_correct, `Aodv.rust_encode_reply_correct,
      `Aodv.Wire.request_exact, `Aodv.Wire.reply_exact, `Aodv.Wire.request_roundtrip,
      `Aodv.Wire.reply_roundtrip,
      `Aodv.rust_permits_route_correct, `Aodv.rust_request_hops_correct, `Aodv.rust_reply_hops_correct,
      `Aodv.rust_can_forward_correct, `Aodv.rust_same_request_correct, `Aodv.rust_seen_slot_correct,
      `Aodv.rust_next_request_id_correct, `Aodv.seen_slot_in_bounds, `Aodv.seen_slot_modulo,
      `Aodv.cache_suppresses_duplicate, `Aodv.cache_contents_after_insert,
      `Aodv.learned_rank_backs_relay, `Aodv.reachable_advertisement_backed,
      `Aodv.rust_history_correct, `Aodv.rust_reachable_ranked, `Aodv.rust_reachable_loop_free,
      `Aodv.line_delivers_a_two_hop_route, `Aodv.loss_can_leave_route_absent] do
    unless (← getEnv).contains result do
      throwError "missing proof {result}"
    let axioms ← collectAxioms result
    let unexpected := axioms.filter (fun axiomName => !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError "{result} uses unexpected axioms {unexpected}"
    logInfo m!"{result}: {axioms.toList}"
