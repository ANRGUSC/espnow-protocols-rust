import Aodv.Local

namespace Aodv

structure RequestCache where
  slots : Fin 32 → Option RequestIdentity
  cursor : Fin 32

def RequestCache.empty : RequestCache := ⟨fun _ => none, 0⟩

def RequestCache.contains (cache : RequestCache) (key : RequestIdentity) : Prop :=
  ∃ slot, cache.slots slot = some key

noncomputable def RequestCache.remember (cache : RequestCache) (key : RequestIdentity) :
    RequestCache × Bool :=
  open Classical in
  if cache.contains key then (cache, false)
  else
    (⟨fun slot => if slot = cache.cursor then some key else cache.slots slot,
      ⟨seenSlot cache.cursor.val, seen_slot_in_bounds _⟩⟩, true)

theorem cache_suppresses_duplicate {cache : RequestCache} {key : RequestIdentity}
    (present : cache.contains key) : cache.remember key = (cache, false) := by
  simp [RequestCache.remember, present]

theorem cache_inserts_and_advances {cache : RequestCache} {key : RequestIdentity}
    (novel : ¬ cache.contains key) :
    (cache.remember key).2 = true ∧
      (cache.remember key).1.slots cache.cursor = some key ∧
      (cache.remember key).1.cursor.val = (cache.cursor.val + 1) % 32 := by
  simp [RequestCache.remember, novel, seen_slot_modulo cache.cursor.isLt]

theorem cache_retains_other_slots (cache : RequestCache) (key : RequestIdentity) (slot : Fin 32)
    (other : slot ≠ cache.cursor) :
    (cache.remember key).1.slots slot = cache.slots slot := by
  by_cases present : cache.contains key <;>
    simp [RequestCache.remember, present, other]

theorem cache_contents_after_insert {cache : RequestCache} {key : RequestIdentity}
    (novel : ¬ cache.contains key) (candidate : RequestIdentity) :
    (cache.remember key).1.contains candidate ↔
      candidate = key ∨ ∃ slot, slot ≠ cache.cursor ∧ cache.slots slot = some candidate := by
  simp only [RequestCache.contains, RequestCache.remember, if_neg novel]
  constructor
  · rintro ⟨slot, member⟩
    by_cases cursor : slot = cache.cursor
    · exact .inl (Option.some.inj (by simpa [cursor] using member)).symm
    · exact .inr ⟨slot, cursor, by simpa [cursor] using member⟩
  · rintro (rfl | ⟨slot, cursor, member⟩)
    · exact ⟨cache.cursor, by simp⟩
    · exact ⟨slot, by simpa [cursor] using member⟩

end Aodv
