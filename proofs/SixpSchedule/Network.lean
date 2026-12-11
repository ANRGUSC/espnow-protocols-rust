import SixpSchedule.Spec

namespace SixpSchedule

theorem sameCell_eq {offer confirmed : Cell} (h : sameCell offer confirmed) : offer = confirmed := by
  rcases offer with ⟨offerSlot, offerChannel⟩
  rcases confirmed with ⟨slot, channel⟩
  rcases h with ⟨hslot, hchannel⟩
  change offerSlot = slot at hslot
  change offerChannel = channel at hchannel
  cases hslot
  cases hchannel
  rfl

theorem completed_cells_complementary {tx rx : Cell}
    (history : Exchange (some tx) (some rx)) : tx = rx := by
  cases history with
  | receiveConfirmation prior agreed => exact sameCell_eq agreed

theorem lost_confirmation_can_leave_one_sided (cell : Cell) : Exchange (some cell) none :=
  .sendConfirmation cell

end SixpSchedule
