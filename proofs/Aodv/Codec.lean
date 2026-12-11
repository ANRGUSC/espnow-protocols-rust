import Aodv.Generated.Funs
import Aodv.WireSpec

open Aeneas Aeneas.Std

namespace Aodv

def bytesOf (bytes : Slice U8) : List Nat := bytes.val.map (·.val)

def requestOf (frame : Generated.transition.Request) : Wire.Request :=
  ⟨frame.key.origin.val, frame.key.dest.val, frame.key.seq.val, frame.key.id.val, frame.hops.val⟩

def replyOf (frame : Generated.transition.Reply) : Wire.Reply :=
  ⟨frame.dest.val, frame.seq.val, frame.origin.val, frame.hops.val⟩

def rustDecodeRequest (bytes : Slice U8) : Result (Option Wire.Request) := do
  let decoded ← Generated.transition.decode_request bytes
  pure (decoded.map requestOf)

def rustDecodeReply (bytes : Slice U8) : Result (Option Wire.Reply) := do
  let decoded ← Generated.transition.decode_reply bytes
  pure (decoded.map replyOf)

private theorem fromLE_concat (low high : BitVec 8) :
    BitVec.fromLEBytes [low, high] = high ++ low := by
  simp only [BitVec.fromLEBytes, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul]
  have empty : (0#0).setWidth 8 = 0#8 := by decide
  simp only [empty, BitVec.zero_shiftLeft, BitVec.or_zero, BitVec.setWidth_eq]
  rw [BitVec.or_comm (high.setWidth 16), ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or,
    BitVec.setWidth_eq]

private theorem rustFromLE (low high : U8) :
    (core.num.U16.from_le_bytes (Array.make 2#usize [low, high])).val =
      Wire.littleEndian low.val high.val := by
  simp only [core.num.U16.from_le_bytes, Array.make_val, List.map_cons, List.map_nil]
  change (BitVec.fromLEBytes [low.bv, high.bv]).toNat =
    Wire.littleEndian low.bv.toNat high.bv.toNat
  rw [fromLE_concat]
  simp only [BitVec.toNat_append, Wire.littleEndian]
  rw [← Nat.shiftLeft_add_eq_or_of_lt low.bv.isLt]
  simp only [Nat.shiftLeft_eq, Nat.reducePow]
  omega

private def lowByte (n : U16) : U8 := ⟨n.bv.setWidth 8⟩

private def highByte (n : U16) : U8 := ⟨(n.bv >>> 8).setWidth 8⟩

private theorem toLE_bytes (n : U16) :
    (core.num.U16.to_le_bytes n).val = [lowByte n, highByte n] := by
  simp [core.num.U16.to_le_bytes, BitVec.toLEBytes, lowByte, highByte]

private theorem lowByte_val (n : U16) : (lowByte n).val = n.val % 256 := by
  change (n.bv.setWidth 8).toNat = n.bv.toNat % 256
  simp [BitVec.toNat_setWidth]

private theorem highByte_val (n : U16) : (highByte n).val = n.val / 256 := by
  have bound : n.bv.toNat < 65536 := n.bv.isLt
  change ((n.bv >>> 8).setWidth 8).toNat = n.bv.toNat / 256
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.reducePow]
  omega

attribute [local simp] Generated.transition.RREQ Generated.transition.RREP
attribute [local simp] Slice.index_usize UScalar.eq_equiv UScalar.lt_equiv UScalar.le_equiv

private theorem validId (node : U8) :
    Generated.transition.valid_id node = .ok (decide (Wire.validNode node.val)) := by
  by_cases low : 65 ≤ node.val <;> by_cases high : node.val ≤ 90 <;>
    simp [Generated.transition.valid_id, Wire.validNode, low, high]

theorem rust_decode_request_correct (bytes : Slice U8) :
    rustDecodeRequest bytes = .ok (Wire.decodeRequest (bytesOf bytes)) := by
  unfold rustDecodeRequest bytesOf
  generalize h : bytes.val = raw
  rcases raw with _ | ⟨tag, _ | ⟨origin, _ | ⟨dest, _ | ⟨seqLow, _ | ⟨seqHigh,
    _ | ⟨idLow, _ | ⟨idHigh, _ | ⟨hops, _ | ⟨extra, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp [Generated.transition.decode_request, h, bind_ok, Pure.pure, Wire.decodeRequest]
  by_cases tagOK : tag.val = 1 <;> by_cases originValid : Wire.validNode origin.val <;>
    by_cases destValid : Wire.validNode dest.val <;>
    simp [tagOK, validId, originValid, destValid, requestOf, rustFromLE, lift, Pure.pure]

theorem rust_decode_reply_correct (bytes : Slice U8) :
    rustDecodeReply bytes = .ok (Wire.decodeReply (bytesOf bytes)) := by
  unfold rustDecodeReply bytesOf
  generalize h : bytes.val = raw
  rcases raw with _ | ⟨tag, _ | ⟨dest, _ | ⟨seqLow, _ | ⟨seqHigh,
    _ | ⟨origin, _ | ⟨hops, _ | ⟨extra, rest⟩⟩⟩⟩⟩⟩⟩
  all_goals simp [Generated.transition.decode_reply, h, bind_ok, Pure.pure, Wire.decodeReply]
  by_cases tagOK : tag.val = 2 <;> by_cases destValid : Wire.validNode dest.val <;>
    by_cases originValid : Wire.validNode origin.val <;>
    simp [tagOK, validId, destValid, originValid, replyOf, rustFromLE, lift, Pure.pure]

private def encodedBytes {n : Usize} (bytes : Aeneas.Std.Array U8 n) : List Nat :=
  bytes.val.map (fun byte : U8 => byte.val)

theorem rust_encode_request_correct (request : Generated.transition.Request) :
    (do let bytes ← Generated.transition.encode_request request; pure (encodedBytes bytes)) =
      .ok (Wire.encodeRequest (requestOf request)) := by
  simp [Generated.transition.encode_request, encodedBytes, Wire.encodeRequest, requestOf,
    lift, Pure.pure, Array.index_usize, Array.make_val, toLE_bytes, lowByte_val, highByte_val]

theorem rust_encode_reply_correct (reply : Generated.transition.Reply) :
    (do let bytes ← Generated.transition.encode_reply reply; pure (encodedBytes bytes)) =
      .ok (Wire.encodeReply (replyOf reply)) := by
  simp [Generated.transition.encode_reply, encodedBytes, Wire.encodeReply, replyOf,
    lift, Pure.pure, Array.index_usize, Array.make_val, toLE_bytes, lowByte_val, highByte_val]

end Aodv
