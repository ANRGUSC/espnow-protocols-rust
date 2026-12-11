import Flooding.Generated.Funs
import Flooding.Spec

namespace Flooding

open Aeneas Aeneas.Std

/-- The production Rust header encoder returns the exact six bytes of the
independent wire specification. This covers every origin and version. -/
theorem wire_header_exact (origin : Aeneas.Std.U8) (version : Aeneas.Std.U32) :
    ∃ header, Generated.wire.header origin version = .ok header ∧
      header.val.map (fun b => UInt8.ofNat b.val) =
        Wire.encode ⟨UInt8.ofNat origin.val, UInt32.ofNat version.val, []⟩ := by
  let w0 : BitVec 32 := version.bv
  let w1 : BitVec 24 := (w0 >>> 8).setWidth 24
  let w2 : BitVec 16 := (w1 >>> 8).setWidth 16
  let w3 : BitVec 8 := (w2 >>> 8).setWidth 8
  let b0 : Aeneas.Std.U8 := ⟨w0.setWidth 8⟩
  let b1 : Aeneas.Std.U8 := ⟨w1.setWidth 8⟩
  let b2 : Aeneas.Std.U8 := ⟨w2.setWidth 8⟩
  let b3 : Aeneas.Std.U8 := ⟨w3.setWidth 8⟩
  have hbytes : (core.num.U32.to_le_bytes version).val = [b0, b1, b2, b3] := by
    simp [core.num.U32.to_le_bytes, BitVec.toLEBytes, b0, b1, b2, b3, w0, w1, w2, w3]
  refine ⟨Aeneas.Std.Array.make 6#usize [2#u8, origin, b0, b1, b2, b3], ?_, ?_⟩
  · simp [Generated.wire.header, Generated.wire.UPDATE, lift, Bind.bind, Array.index_usize, hbytes]
  · have bound : version.val < 4294967296 := version.bv.isLt
    have hbits : w0.toNat < 4294967296 := bound
    have h : UInt8.ofNat b0.val = UInt8.ofNat version.val ∧
        UInt8.ofNat b1.val = UInt8.ofNat (version.val / 256) ∧
        UInt8.ofNat b2.val = UInt8.ofNat (version.val / 65536) ∧
        UInt8.ofNat b3.val = UInt8.ofNat (version.val / 16777216) := by
      change UInt8.ofNat (w0.setWidth 8).toNat = UInt8.ofNat w0.toNat ∧
        UInt8.ofNat (w1.setWidth 8).toNat = UInt8.ofNat (w0.toNat / 256) ∧
        UInt8.ofNat (w2.setWidth 8).toNat = UInt8.ofNat (w0.toNat / 65536) ∧
        UInt8.ofNat (w3.setWidth 8).toNat = UInt8.ofNat (w0.toNat / 16777216)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.1 <;>
        simp only [UInt8.toNat_ofNat', w1, w2, w3, BitVec.toNat_setWidth,
          BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] <;>
        omega
    simp [Wire.encode, UInt32.toNat_ofNat', Nat.mod_eq_of_lt bound, h.1, h.2.1, h.2.2.1, h.2.2.2]

end Flooding
