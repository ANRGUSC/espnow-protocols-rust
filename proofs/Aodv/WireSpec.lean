import Init

namespace Aodv.Wire

structure Request where
  origin : Nat
  dest : Nat
  seq : Nat
  id : Nat
  hops : Nat
  deriving DecidableEq, Repr

structure Reply where
  dest : Nat
  seq : Nat
  origin : Nat
  hops : Nat
  deriving DecidableEq, Repr

def validNode (node : Nat) : Prop := 65 ≤ node ∧ node ≤ 90

instance (node : Nat) : Decidable (validNode node) :=
  inferInstanceAs (Decidable (65 ≤ node ∧ node ≤ 90))

def littleEndian (low high : Nat) : Nat := low + 256 * high

def decodeRequest : List Nat → Option Request
  | [tag, origin, dest, seqLow, seqHigh, idLow, idHigh, hops] =>
      if tag = 1 ∧ validNode origin ∧ validNode dest then
        some ⟨origin, dest, littleEndian seqLow seqHigh, littleEndian idLow idHigh, hops⟩
      else none
  | _ => none

def decodeReply : List Nat → Option Reply
  | [tag, dest, seqLow, seqHigh, origin, hops] =>
      if tag = 2 ∧ validNode dest ∧ validNode origin then
        some ⟨dest, littleEndian seqLow seqHigh, origin, hops⟩
      else none
  | _ => none

def encodeRequest (r : Request) : List Nat :=
  [1, r.origin, r.dest, r.seq % 256, r.seq / 256, r.id % 256, r.id / 256, r.hops]

def encodeReply (r : Reply) : List Nat :=
  [2, r.dest, r.seq % 256, r.seq / 256, r.origin, r.hops]

theorem littleEndian_split (n : Nat) : littleEndian (n % 256) (n / 256) = n := by
  simp only [littleEndian]
  omega

theorem request_roundtrip (r : Request) (origin : validNode r.origin) (dest : validNode r.dest) :
    decodeRequest (encodeRequest r) = some r := by
  cases r
  simp [decodeRequest, encodeRequest, origin, dest, littleEndian_split]

theorem reply_roundtrip (r : Reply) (dest : validNode r.dest) (origin : validNode r.origin) :
    decodeReply (encodeReply r) = some r := by
  cases r
  simp [decodeReply, encodeReply, origin, dest, littleEndian_split]

theorem request_exact {input : List Nat} {r : Request} :
    decodeRequest input = some r ↔
      ∃ seqLow seqHigh idLow idHigh,
        input = [1, r.origin, r.dest, seqLow, seqHigh, idLow, idHigh, r.hops] ∧
        validNode r.origin ∧ validNode r.dest ∧
        r.seq = littleEndian seqLow seqHigh ∧ r.id = littleEndian idLow idHigh := by
  constructor
  · intro observed
    rcases input with _ | ⟨tag, _ | ⟨origin, _ | ⟨dest, _ | ⟨seqLow, _ | ⟨seqHigh,
      _ | ⟨idLow, _ | ⟨idHigh, _ | ⟨hops, _ | ⟨extra, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals simp [decodeRequest] at observed
    obtain ⟨⟨rfl, originValid, destValid⟩, rfl⟩ := observed
    exact ⟨seqLow, seqHigh, idLow, idHigh, rfl, originValid, destValid, rfl, rfl⟩
  · rintro ⟨_, _, _, _, rfl, originValid, destValid, seq, id⟩
    cases r
    simp_all [decodeRequest]

theorem reply_exact {input : List Nat} {r : Reply} :
    decodeReply input = some r ↔
      ∃ seqLow seqHigh,
        input = [2, r.dest, seqLow, seqHigh, r.origin, r.hops] ∧
        validNode r.dest ∧ validNode r.origin ∧ r.seq = littleEndian seqLow seqHigh := by
  constructor
  · intro observed
    rcases input with _ | ⟨tag, _ | ⟨dest, _ | ⟨seqLow, _ | ⟨seqHigh,
      _ | ⟨origin, _ | ⟨hops, _ | ⟨extra, rest⟩⟩⟩⟩⟩⟩⟩
    all_goals simp [decodeReply] at observed
    obtain ⟨⟨rfl, destValid, originValid⟩, rfl⟩ := observed
    exact ⟨seqLow, seqHigh, rfl, destValid, originValid, rfl⟩
  · rintro ⟨_, _, rfl, destValid, originValid, seq⟩
    cases r
    simp_all [decodeReply]

end Aodv.Wire
