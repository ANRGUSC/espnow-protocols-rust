import Aodv.Local
import Aodv.Network

open Aeneas Aeneas.Std

namespace Aodv

inductive Packet where
  | request (packet : Generated.transition.Request)
  | reply (packet : Generated.transition.Reply)

def Packet.destination : Packet → U8
  | .request packet => packet.key.origin
  | .reply packet => packet.dest

def Packet.advertisement (packet : Packet) (sender : U8) : Advertisement :=
  ⟨sender.val, packet.destination.val, match packet with
    | .request p => ⟨p.key.seq.val, p.hops.val⟩
    | .reply p => ⟨p.seq.val, p.hops.val⟩⟩

def Packet.decoded (packet : Packet) (bytes : Slice U8) : Prop :=
  match packet with
  | .request p => Generated.transition.decode_request bytes = .ok (some p)
  | .reply p => Generated.transition.decode_reply bytes = .ok (some p)

def Packet.nextHops (packet : Packet) (node : U8) : Result (Option Nat) :=
  match packet with
  | .request p => rustRequestHops node p.key.origin p.key.dest p.hops
  | .reply p => rustReplyHops node p.origin p.dest p.hops

theorem accepted_offer (packet : Packet) (node sender : U8) (offered : RustRank)
    (sequence : offered.seq.val = (packet.advertisement sender).rank.seq)
    (hop : packet.nextHops node = .ok (some offered.hops.val)) :
    node.val ≠ packet.destination.val ∧ rankOf offered = (packet.advertisement sender).route.rank := by
  cases packet with
  | request p =>
    rw [Packet.nextHops, rust_request_hops_correct] at hop
    have checked := request_hops_exact.mp (Result.ok_injective hop)
    exact ⟨Ne.symm checked.1, by simp [rankOf, Packet.advertisement, Advertisement.route,
      Packet.destination, extend, sequence, checked.2.2.2]⟩
  | reply p =>
    rw [Packet.nextHops, rust_reply_hops_correct] at hop
    have checked := reply_hops_exact.mp (Result.ok_injective hop)
    exact ⟨Ne.symm checked.1, by simp [rankOf, Packet.advertisement, Advertisement.route,
      Packet.destination, extend, sequence, checked.2.2.2]⟩

def rustLearn (w : World) (node sender : U8) (packet : Packet)
    (old : Option RustRank) (offered : RustRank) : Result World := do
  let install ← Generated.transition.permits_route node packet.destination old offered
  if install then
    pure (w.write node.val packet.destination.val ⟨sender.val, rankOf offered⟩)
  else pure w

theorem rust_learn_correct (w : World) (node sender : U8) (packet : Packet)
    (old : Option RustRank) (offered : RustRank)
    (current : old.map rankOf = (w.route node.val packet.destination.val).map Route.rank)
    (sequence : offered.seq.val = (packet.advertisement sender).rank.seq)
    (hop : packet.nextHops node = .ok (some offered.hops.val)) :
    rustLearn w node sender packet old offered = .ok (w.learn node.val (packet.advertisement sender)) := by
  have exactRank := (accepted_offer packet node sender offered sequence hop).2
  simp only [rustLearn, rust_permits_route_correct, current, exactRank, bind_ok, World.learn]
  let install := allows node.val packet.destination.val
    ((w.route node.val packet.destination.val).map Route.rank) (packet.advertisement sender).route.rank
  let updated := w.write node.val packet.destination.val (packet.advertisement sender).route
  change (if install then Result.ok updated else Result.ok w) =
    Result.ok (if install then updated else w)
  cases install <;> rfl

structure Accepted (w : World) (node sender : U8) (packet : Packet) where
  bytes : Slice U8
  old : Option RustRank
  offered : RustRank
  decoded : packet.decoded bytes
  previousSend : packet.advertisement sender ∈ w.sent
  otherSender : node.val ≠ sender.val
  current : old.map rankOf = (w.route node.val packet.destination.val).map Route.rank
  sequence : offered.seq.val = (packet.advertisement sender).rank.seq
  hop : packet.nextHops node = .ok (some offered.hops.val)

/-- The Rust-derived model evaluates the extracted hop and installation
decisions. Each advertisement originates at its destination, at a cache holding
the advertised rank, or at a relay of a prior authentic request or reply. -/
inductive RustReachable : World → Prop
  | start : RustReachable initial
  | originate {w : World} {node seq : Nat} :
      RustReachable w → RustReachable (w.publish ⟨node, node, ⟨seq, 0⟩⟩)
  | cached {w : World} {node destination : Nat} {route : Route} :
      RustReachable w → w.route node destination = some route →
      RustReachable (w.publish ⟨node, destination, route.rank⟩)
  | receive {w next : World} {node sender : U8} {packet : Packet} (frame : Accepted w node sender packet) :
      RustReachable w → rustLearn w node sender packet frame.old frame.offered = .ok next →
      RustReachable next
  | relay {w next : World} {node sender : U8} {packet : Packet} (frame : Accepted w node sender packet) :
      RustReachable w → rustLearn w node sender packet frame.old frame.offered = .ok next →
      Generated.transition.can_forward frame.offered.hops = .ok true →
      RustReachable (next.publish ((packet.advertisement sender).relay node.val))

theorem rust_history_correct {w : World} (history : RustReachable w) : Reachable w := by
  induction history with
  | start => exact .start
  | originate _ earlier => exact .originate earlier
  | cached _ cache earlier => exact .cached earlier cache
  | receive frame _ output earlier =>
    rw [rust_learn_correct _ _ _ _ _ _ frame.current frame.sequence frame.hop] at output
    rw [← Result.ok_injective output]
    exact .receive earlier frame.previousSend frame.otherSender
  | relay frame _ output _ earlier =>
    rw [rust_learn_correct _ _ _ _ _ _ frame.current frame.sequence frame.hop] at output
    rw [← Result.ok_injective output]
    have notDest := (accepted_offer _ _ _ _ frame.sequence frame.hop).1
    exact .relay earlier frame.previousSend frame.otherSender notDest

theorem rust_reachable_ranked {w : World} (history : RustReachable w) : Ranked w :=
  reachable_ranked (rust_history_correct history)

theorem rust_reachable_loop_free {w : World} (history : RustReachable w) (destination node : Nat) :
    ¬ Path w destination node node :=
  reachable_loop_free (rust_history_correct history) destination node

end Aodv
