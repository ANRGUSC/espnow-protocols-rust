import CoapConfirmable.Spec

namespace CoapConfirmable

/-- One receiver, peer and message ID during a protected lifetime. Each supplied
arrival records whether a duplicate-cache slot is available. Loss omits arrivals. -/
def replay (seen : Bool) : List Bool → Bool × Nat
  | [] => (seen, 0)
  | room :: rest =>
      let effect := firstEffect seen room
      let (final, effects) := replay (seen || effect) rest
      (final, effects + effect.toNat)

theorem retained_entry_blocks_effect (arrivals : List Bool) :
    (replay true arrivals).2 = 0 := by
  induction arrivals with
  | nil => rfl
  | cons room rest ih => simpa [replay, firstEffect, Bool.toNat] using ih

theorem effect_once (seen : Bool) (arrivals : List Bool) :
    (replay seen arrivals).2 ≤ 1 := by
  induction arrivals generalizing seen with
  | nil => simp [replay]
  | cons room rest ih =>
      cases effect : firstEffect seen room
      · simpa [replay, effect, Bool.toNat] using ih seen
      · simp [replay, effect, retained_entry_blocks_effect, Bool.toNat]

theorem lost_ack_retry_has_effect_once : replay false [true, true] = (true, 1) := by decide

theorem full_cache_keeps_no_effect : replay false [false, false] = (false, 0) := by decide

end CoapConfirmable
