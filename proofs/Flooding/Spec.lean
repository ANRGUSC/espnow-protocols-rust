import Init

namespace Flooding.Wire

structure Snapshot where
  origin : UInt8
  version : UInt32
  value : List UInt8
  deriving DecidableEq, Repr

def Snapshot.Valid (snapshot : Snapshot) : Prop :=
  65 ≤ snapshot.origin.toNat ∧ snapshot.origin.toNat ≤ 90 ∧ snapshot.value.length ≤ 32

instance (snapshot : Snapshot) : Decidable snapshot.Valid := by
  unfold Snapshot.Valid
  infer_instance

def fromLE (a b c d : UInt8) : UInt32 :=
  UInt32.ofNat (a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat)

def encode (snapshot : Snapshot) : List UInt8 :=
  let n := snapshot.version.toNat
  [2, snapshot.origin, UInt8.ofNat n, UInt8.ofNat (n / 256),
    UInt8.ofNat (n / 65536), UInt8.ofNat (n / 16777216)] ++ snapshot.value

def decode : List UInt8 → Option Snapshot
  | tag :: origin :: a :: b :: c :: d :: value =>
      let snapshot : Snapshot := ⟨origin, fromLE a b c d, value⟩
      if tag = 2 ∧ snapshot.Valid then some snapshot else none
  | _ => none

def newer (current : Option UInt32) (incoming : UInt32) : Prop :=
  match current with
  | none => True
  | some version => version.toNat < incoming.toNat

instance (current : Option UInt32) (incoming : UInt32) : Decidable (newer current incoming) := by
  cases current <;> unfold newer <;> infer_instance

def handle (current : Option UInt32) (frame : List UInt8) : Option (Snapshot × List UInt8) :=
  match decode frame with
  | some snapshot =>
      if newer current snapshot.version then some (snapshot, frame) else none
  | none => none

theorem fromLE_encode (version : UInt32) :
    fromLE (UInt8.ofNat version.toNat) (UInt8.ofNat (version.toNat / 256))
      (UInt8.ofNat (version.toNat / 65536)) (UInt8.ofNat (version.toNat / 16777216)) =
      version := by
  apply UInt32.toNat_inj.1
  have bound := version.toNat_lt
  simp only [fromLE, UInt32.toNat_ofNat', UInt8.toNat_ofNat']
  omega

theorem decode_encode (snapshot : Snapshot) (valid : snapshot.Valid) :
    decode (encode snapshot) = some snapshot := by
  cases snapshot with
  | mk origin version value =>
    simp only [encode, List.cons_append, List.nil_append, decode, fromLE_encode]
    exact if_pos ⟨trivial, valid⟩

theorem encode_example :
    encode ⟨65, 0x01020304, [0xAA]⟩ = [0x02, 0x41, 0x04, 0x03, 0x02, 0x01, 0xAA] := by
  decide

end Flooding.Wire
