import Flooding.Generated.Funs
import Flooding.Connection

open Aeneas Aeneas.Std

namespace Flooding

private def modelByte (x : U8) : UInt8 := UInt8.ofBitVec x.bv
private def modelVersion (x : U32) : UInt32 := UInt32.ofBitVec x.bv
def modelBytes (x : Slice U8) : List UInt8 := x.val.map modelByte

private def modelSnapshot (x : Generated.wire.Snapshot) : Wire.Snapshot :=
  ⟨modelByte x.origin, modelVersion x.version, modelBytes x.value⟩

private def modelAccepted (x : Generated.wire.Accepted) : Wire.Snapshot × List UInt8 :=
  (modelSnapshot x.snapshot, modelBytes x.broadcast)

theorem rust_newer_correct (current : Option U32) (incoming : U32) :
    Generated.wire.is_newer current incoming =
      .ok (decide (Wire.newer (current.map modelVersion) (modelVersion incoming))) := by
  cases current <;> first
    | rfl
    | fail "Rust version gate differs from the Lean specification"

@[simp] private theorem modelByte_toNat (x : U8) : (modelByte x).toNat = x.val := rfl

@[simp] private theorem modelVersion_toNat (x : U32) :
    (modelVersion x).toNat = x.val := rfl

@[simp] private theorem modelTag (x : U8) : modelByte x = 2 ↔ x = 2#u8 := by
  change UInt8.ofBitVec x.bv = UInt8.ofBitVec (2#u8 : U8).bv ↔ _
  rw [UInt8.ofBitVec.injEq, U8.eq_equiv_bv_eq]

private theorem le_concat (a b c d : BitVec 8) :
    BitVec.fromLEBytes [a, b, c, d] = (((d ++ c) ++ b) ++ a) := by
  simp only [BitVec.fromLEBytes, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul]
  have hzero : (0#0).setWidth 8 = 0#8 := by decide
  simp only [hzero, BitVec.zero_shiftLeft, BitVec.or_zero, BitVec.setWidth_eq]
  rw [BitVec.or_comm (c.setWidth 16), ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or,
    BitVec.setWidth_eq]
  rw [BitVec.or_comm (b.setWidth 24), ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or,
    BitVec.setWidth_eq]
  rw [BitVec.or_comm (a.setWidth 32), ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or,
    BitVec.setWidth_eq]

private theorem modelFromLE (a b c d : U8) :
    modelVersion (core.num.U32.from_le_bytes (Array.make 4#usize [a, b, c, d])) =
      Wire.fromLE (modelByte a) (modelByte b) (modelByte c) (modelByte d) := by
  apply UInt32.toNat_inj.1
  simp only [core.num.U32.from_le_bytes, modelVersion, UInt32.toNat_ofBitVec, Array.make_val]
  change (BitVec.fromLEBytes [a.bv, b.bv, c.bv, d.bv]).toNat = _
  rw [le_concat]
  simp only [BitVec.toNat_append, Wire.fromLE, UInt32.toNat_ofNat', modelByte, UInt8.toNat_ofBitVec]
  rw [← Nat.shiftLeft_add_eq_or_of_lt a.bv.isLt, ← Nat.shiftLeft_add_eq_or_of_lt b.bv.isLt,
    ← Nat.shiftLeft_add_eq_or_of_lt c.bv.isLt]
  simp only [Nat.shiftLeft_eq, Nat.reducePow]
  omega

attribute [local simp] Generated.wire.HEADER Generated.wire.UPDATE Generated.wire.MAX_FRAME_LEN
attribute [local simp] Slice.index_usize UScalar.lt_equiv UScalar.eq_equiv

private theorem decodeShort (bytes : Slice U8) (short : bytes.val.length < 6) :
    Generated.wire.decode bytes = .ok none := by
  have shortLength : bytes.len < 6#usize := by simpa [Slice.length] using short
  rw [Generated.wire.decode, Generated.wire.HEADER, if_pos shortLength]

theorem rust_decode_correct (bytes : Slice U8) :
    (do let x ← Generated.wire.decode bytes; pure (x.map modelSnapshot)) =
      .ok (Wire.decode (modelBytes bytes)) := by
  unfold modelBytes
  generalize h : bytes.val = raw
  rcases raw with _ | ⟨tag, _ | ⟨origin, _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩⟩⟩
  all_goals try
    have short : bytes.val.length < 6 := by simp [h]
    rw [decodeShort bytes short]
    simp [Bind.bind, Pure.pure, Wire.decode]
  have hmin : ¬ tail.length + 1 + 1 + 1 + 1 + 1 + 1 < 6 := by omega
  have hprefix : 6 ≤ tail.length + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  by_cases hlength : tail.length ≤ 32
  · have hmax : ¬ 38 < tail.length + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    have hmax' : ¬ 38 ≤ tail.length + 1 + 1 + 1 + 1 + 1 := by omega
    have hlo' : origin.val < 65 ↔ ¬ 65 ≤ origin.val := by omega
    have hhi' : 90 < origin.val ↔ ¬ origin.val ≤ 90 := by omega
    by_cases htag : tag.val = 2 <;>
      by_cases hlo : 65 ≤ origin.val <;>
      by_cases hhi : origin.val ≤ 90 <;>
      simp [Generated.wire.decode, Bind.bind, Pure.pure, Wire.decode, Wire.Snapshot.Valid,
        core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice,
        core.slice.index.SliceIndexRangeFromUsizeSlice.index, modelSnapshot, modelBytes,
        modelFromLE, Slice.drop, lift, h, hmin, hprefix, hmax, hmax', hlength, htag,
        hlo', hhi', hlo, hhi]
  · have hmax : 38 < tail.length + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    have hmax' : 38 ≤ tail.length + 1 + 1 + 1 + 1 + 1 := by omega
    simp [Generated.wire.decode, Bind.bind, Pure.pure, Wire.decode, Wire.Snapshot.Valid,
      h, hmin, hmax, hmax', hlength]

theorem rust_handle_frame_correct (current : Option U32) (bytes : Slice U8) :
    (do let x ← Generated.wire.handle_frame current bytes; pure (x.map modelAccepted)) =
      .ok (Wire.handle (current.map modelVersion) (modelBytes bytes)) := by
  have hd := rust_decode_correct bytes
  cases h : Generated.wire.decode bytes with
  | ret decoded =>
    cases decoded with
    | none =>
      have hn : Wire.decode (modelBytes bytes) = none := by
        simpa [h, Bind.bind, Pure.pure] using hd.symm
      simp [Generated.wire.handle_frame, h, Bind.bind, Pure.pure, Wire.handle, hn]
    | some snapshot =>
      have hs : Wire.decode (modelBytes bytes) = some (modelSnapshot snapshot) := by
        simpa [h, Bind.bind, Pure.pure] using hd.symm
      by_cases newer : Wire.newer (current.map modelVersion) (modelVersion snapshot.version) <;>
        simp [Generated.wire.handle_frame, h, Bind.bind, Pure.pure, rust_newer_correct, Wire.handle,
          hs, modelSnapshot, modelAccepted, newer]
  | vis effect continuation => simp only [h, Bind.bind, bind_vis, vis_not_ok] at hd
  | div => simp only [h, Bind.bind, bind_div, div_not_ok] at hd

private def currentVersion (current : Option Wire.Snapshot) : Option U32 :=
  current.map (fun snapshot => ⟨snapshot.version.toBitVec⟩)

def rustFrame (current : Option Wire.Snapshot) (bytes : Slice U8) :
    Result (Option Wire.Snapshot × Option (Wire.Snapshot × List UInt8)) := do
  let accepted ← Generated.wire.handle_frame (currentVersion current) bytes
  pure (Wire.applyDecision current (accepted.map modelAccepted))

theorem rustFrame_correct (current : Option Wire.Snapshot) (bytes : Slice U8) :
    rustFrame current bytes = .ok (Wire.applyFrame current (modelBytes bytes)) := by
  have href := rust_handle_frame_correct (currentVersion current) bytes
  have hversion : (currentVersion current).map modelVersion =
      current.map Wire.Snapshot.version := by
    cases current <;> rfl
  rw [hversion] at href
  unfold rustFrame Wire.applyFrame
  cases h : Generated.wire.handle_frame (currentVersion current) bytes with
  | ret accepted => simp [h, Bind.bind, Pure.pure] at href ⊢; rw [href]
  | vis effect continuation => simp only [h, Bind.bind, bind_vis, vis_not_ok] at href
  | div => simp only [h, Bind.bind, bind_div, div_not_ok] at href

end Flooding
