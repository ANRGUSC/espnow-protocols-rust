import Aodv.Generated.Funs
import Aodv.Spec

open Aeneas Aeneas.Std

namespace Aodv

abbrev RustRank := Generated.transition.Rank
abbrev RustRequestKey := Generated.transition.RequestKey

def rankOf (rank : RustRank) : Rank :=
  ⟨rank.seq.val, rank.hops.val⟩

structure RequestIdentity where
  origin : Nat
  dest : Nat
  seq : Nat
  id : Nat
  deriving DecidableEq

def requestIdentityOf (key : RustRequestKey) : RequestIdentity :=
  ⟨key.origin.val, key.dest.val, key.seq.val, key.id.val⟩

def seenSlot (index : Nat) : Nat :=
  if index < 31 then index + 1 else 0

def nextRequestId (id : Nat) : Option Nat :=
  if id < 65535 then some (id + 1) else none

def rustRequestHops (node origin destination hops : U8) : Result (Option Nat) := do
  let next ← Generated.transition.request_hops node origin destination hops
  pure (next.map (·.val))

def rustReplyHops (node origin destination hops : U8) : Result (Option Nat) := do
  let next ← Generated.transition.reply_hops node origin destination hops
  pure (next.map (·.val))

def rustSeenSlot (index : Usize) : Result Nat := do
  let next ← Generated.transition.next_seen_slot index
  pure next.val

def rustNextRequestId (id : U16) : Result (Option Nat) := do
  let next ← Generated.transition.next_request_id id
  pure (next.map (·.val))

attribute [local simp] UScalar.lt_equiv UScalar.eq_equiv

theorem rust_permits_route_correct (node destination : U8) (old : Option RustRank) (offered : RustRank) :
    Generated.transition.permits_route node destination old offered =
      .ok (allows node.val destination.val (old.map rankOf) (rankOf offered)) := by
  first
  | by_cases self : node.val = destination.val
    · simp [Generated.transition.permits_route, allows, self]
    · cases old with
      | none => simp [Generated.transition.permits_route, allows, self]
      | some current =>
        by_cases newer : current.seq.val < offered.seq.val
        · simp [Generated.transition.permits_route, allows, better, rankOf, self, newer]
        · by_cases same : offered.seq.val = current.seq.val
          · by_cases shorter : offered.hops.val < current.hops.val <;>
              simp [Generated.transition.permits_route, allows, better, rankOf, self, newer, same, shorter]
          · simp [Generated.transition.permits_route, allows, better, rankOf, self, newer, same]
    done
  | fail "Rust AODV route rule differs from the Lean specification"

theorem rust_can_forward_correct (hops : U8) :
    Generated.transition.can_forward hops = .ok (decide (hops.val < 25)) := by
  simp [Generated.transition.can_forward, Generated.transition.MAX_HOPS]

private theorem successful_result {m : Result α} {post : α → Prop} (success : WP.spec m post) :
    ∃ value, m = .ok value ∧ post value := by
  cases m with
  | ret result => exact ⟨result, rfl, (WP.spec_ok result).mp success⟩
  | vis effect cont => simp at success
  | div => simp at success

private theorem byte_step (hops : U8) (room : hops.val < 25) :
    ∃ next, hops + 1#u8 = Result.ok next ∧ next.val = hops.val + 1 := by
  have bound : hops.val + (1#u8 : U8).val ≤ U8.max := by scalar_tac
  simpa using successful_result (U8.add_spec (x := hops) (y := 1#u8) bound)

theorem rust_request_hops_correct (node origin destination hops : U8) :
    rustRequestHops node origin destination hops =
      .ok (requestHops node.val origin.val destination.val hops.val) := by
  by_cases sameNode : origin.val = node.val
  · simp [rustRequestHops, Generated.transition.request_hops, requestHops, Pure.pure, sameNode]
  · by_cases same : origin.val = destination.val
    · simp [rustRequestHops, Generated.transition.request_hops, requestHops, Pure.pure, sameNode, same]
    · by_cases room : hops.val < 25
      · obtain ⟨next, increment, value⟩ := byte_step hops room
        simp [rustRequestHops, Generated.transition.request_hops, rust_can_forward_correct,
          requestHops, Pure.pure, sameNode, same, increment, value, room, Nat.not_le_of_lt room]
      · simp [rustRequestHops, Generated.transition.request_hops, rust_can_forward_correct,
          requestHops, Pure.pure, sameNode, same, room, Nat.le_of_not_gt room]

theorem rust_reply_hops_correct (node origin destination hops : U8) :
    rustReplyHops node origin destination hops =
      .ok (replyHops node.val origin.val destination.val hops.val) := by
  by_cases sameNode : destination.val = node.val
  · simp [rustReplyHops, Generated.transition.reply_hops, replyHops, Pure.pure, sameNode]
  · by_cases same : destination.val = origin.val
    · simp [rustReplyHops, Generated.transition.reply_hops, replyHops, Pure.pure, sameNode, same]
    · by_cases room : hops.val < 25
      · obtain ⟨next, increment, value⟩ := byte_step hops room
        simp [rustReplyHops, Generated.transition.reply_hops, rust_can_forward_correct,
          replyHops, Pure.pure, sameNode, same, increment, value, room, Nat.not_le_of_lt room]
      · simp [rustReplyHops, Generated.transition.reply_hops, rust_can_forward_correct,
          replyHops, Pure.pure, sameNode, same, room, Nat.le_of_not_gt room]

theorem rust_same_request_correct (left right : RustRequestKey) :
    Generated.transition.same_request left right =
      .ok (decide (requestIdentityOf left = requestIdentityOf right)) := by
  by_cases origin : left.origin.val = right.origin.val <;>
    by_cases dest : left.dest.val = right.dest.val <;>
    by_cases seq : left.seq.val = right.seq.val <;>
    by_cases id : left.id.val = right.id.val <;>
    simp [Generated.transition.same_request, requestIdentityOf, origin, dest, seq, id]

theorem rust_seen_slot_correct (index : Usize) : rustSeenSlot index = .ok (seenSlot index.val) := by
  have capacity : 1 ≤ Generated.transition.SEEN_CAPACITY.val := by
    simp [Generated.transition.SEEN_CAPACITY]
  obtain ⟨limit, subtract, value, _⟩ := successful_result
    (Usize.sub_spec (x := Generated.transition.SEEN_CAPACITY) (y := 1#usize) capacity)
  have limitValue : limit.val = 31 := by simpa [Generated.transition.SEEN_CAPACITY] using value
  by_cases room : index.val < 31
  · have bound : index.val + (1#usize : Usize).val ≤ Usize.max := by scalar_tac
    obtain ⟨next, increment, value⟩ := successful_result (Usize.add_spec (x := index) (y := 1#usize) bound)
    have value' : next.val = index.val + 1 := value
    simp [rustSeenSlot, Generated.transition.next_seen_slot, seenSlot, Pure.pure, subtract,
      limitValue, room, increment, value']
  · simp [rustSeenSlot, Generated.transition.next_seen_slot, seenSlot, Pure.pure, subtract,
      limitValue, room]

theorem rust_next_request_id_correct (id : U16) :
    rustNextRequestId id = .ok (nextRequestId id.val) := by
  have maxId : core.num.U16.MAX.val = 65535 := by decide
  by_cases room : id.val < 65535
  · have bound : id.val + (1#u16 : U16).val ≤ U16.max := by scalar_tac
    obtain ⟨next, increment, value⟩ := successful_result (U16.add_spec (x := id) (y := 1#u16) bound)
    have value' : next.val = id.val + 1 := value
    simp [rustNextRequestId, Generated.transition.next_request_id, nextRequestId, Pure.pure, room,
      maxId, increment, value']
  · simp [rustNextRequestId, Generated.transition.next_request_id, nextRequestId, Pure.pure, maxId, room]

theorem seen_slot_in_bounds (index : Nat) : seenSlot index < 32 := by
  unfold seenSlot
  split <;> omega

theorem seen_slot_modulo {index : Nat} (inBounds : index < 32) :
    seenSlot index = (index + 1) % 32 := by
  by_cases room : index < 31
  · simp [seenSlot, room, Nat.mod_eq_of_lt (show index + 1 < 32 by omega)]
  · have last : index = 31 := by omega
    simp [seenSlot, last]

theorem next_request_id_exact {id next : Nat} :
    nextRequestId id = some next ↔ id < 65535 ∧ next = id + 1 := by
  by_cases room : id < 65535 <;> simp [nextRequestId, room, eq_comm]

end Aodv
