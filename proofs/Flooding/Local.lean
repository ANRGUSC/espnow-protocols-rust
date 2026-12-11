import Flooding.Generated.Funs
import Flooding.Connection

open Aeneas Aeneas.Std

namespace Flooding

private def modelByte (x : U8) : UInt8 := UInt8.ofBitVec x.bv
private def modelVersion (x : U32) : UInt32 := UInt32.ofBitVec x.bv
private def modelBytes (x : Slice U8) : List UInt8 := x.val.map modelByte

private def modelSnapshot (x : Generated.wire.Snapshot) : Wire.Snapshot :=
  ⟨modelByte x.origin, modelVersion x.version, modelBytes x.value⟩

private def modelAccepted (x : Generated.wire.Accepted) : Wire.Snapshot × List UInt8 :=
  (modelSnapshot x.snapshot, modelBytes x.broadcast)

theorem rust_newer_correct (current : Option U32) (incoming : U32) :
    Generated.wire.is_newer current incoming =
      .ok (decide (Wire.newer (current.map modelVersion) (modelVersion incoming))) := by
  cases current <;> rfl

@[simp] private theorem modelByte_toNat (x : U8) : (modelByte x).toNat = x.val := rfl

@[simp] private theorem modelVersion_toNat (x : U32) :
    (modelVersion x).toNat = x.val := rfl

@[simp] private theorem modelTag (x : U8) : modelByte x = 2 ↔ x = 2#u8 := by
  cases x
  simp [modelByte, UScalar.eq_iff]

private theorem le_concat (a b c d : BitVec 8) :
    BitVec.fromLEBytes [a, b, c, d] = (((d ++ c) ++ b) ++ a) := by
  simp only [BitVec.fromLEBytes]
  bv_decide

private theorem modelFromLE (a b c d : U8) :
    modelVersion (core.num.U32.from_le_bytes (Array.make 4#usize [a, b, c, d])) =
      Wire.fromLE (modelByte a) (modelByte b) (modelByte c) (modelByte d) := by
  apply UInt32.toNat_inj.1
  simp [core.num.U32.from_le_bytes, modelVersion, modelByte, Wire.fromLE, le_concat,
    BitVec.toNat_append]
  omega

private theorem maxLength :
    (Generated.wire.HEADER + Generated.wire.MAX_VALUE_LEN : Result Usize) =
      .ok 38#usize := by
  simp only [Generated.wire.HEADER, Generated.wire.MAX_VALUE_LEN]
  decide

attribute [local simp] Generated.wire.HEADER Generated.wire.UPDATE
attribute [local simp] Slice.index_usize UScalar.lt_equiv

theorem rust_decode_correct (bytes : Slice U8) :
    (do let x ← Generated.wire.decode bytes; pure (x.map modelSnapshot)) =
      .ok (Wire.decode (modelBytes bytes)) := by
  unfold modelBytes
  generalize h : bytes.val = raw
  rcases raw with _ | ⟨tag, _ | ⟨origin, _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩⟩⟩
  all_goals try solve
    | simp [Generated.wire.decode, h, Wire.decode]
  have hmin : ¬ (tag :: origin :: a :: b :: c :: d :: tail).length < 6 := by simp
  by_cases hlength : tail.length ≤ 32
  · have hmax : ¬ 38 < (tag :: origin :: a :: b :: c :: d :: tail).length := by
      simp
      omega
    by_cases htag : tag = 2#u8 <;>
      by_cases hlo : origin.val < 65 <;>
      by_cases hhi : 90 < origin.val <;>
      simp_all [Generated.wire.decode, maxLength, Wire.decode, Wire.Snapshot.Valid,
        core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice,
        core.slice.index.SliceIndexRangeFromUsizeSlice.index, modelSnapshot, modelBytes,
        modelFromLE, Nat.not_lt]
  · have hmax : 38 < (tag :: origin :: a :: b :: c :: d :: tail).length := by
      simp
      omega
    simp [Generated.wire.decode, maxLength, Wire.decode, Wire.Snapshot.Valid, h, hmin,
      hmax, hlength]

theorem rust_handle_frame_correct (current : Option U32) (bytes : Slice U8) :
    (do let x ← Generated.wire.handle_frame current bytes; pure (x.map modelAccepted)) =
      .ok (Wire.handle (current.map modelVersion) (modelBytes bytes)) := by
  have hd := rust_decode_correct bytes
  cases h : Generated.wire.decode bytes with
  | ok decoded =>
    cases decoded with
    | none =>
      have hn : Wire.decode (modelBytes bytes) = none := by simpa [h] using hd.symm
      simp [Generated.wire.handle_frame, h, Wire.handle, hn]
    | some snapshot =>
      have hs : Wire.decode (modelBytes bytes) = some (modelSnapshot snapshot) := by
        simpa [h] using hd.symm
      simp [Generated.wire.handle_frame, h, rust_newer_correct, Wire.handle, hs,
        modelSnapshot, modelAccepted]
  | fail error => simp [h] at hd
  | div => simp [h] at hd

end Flooding
