import SixpSchedule.Local
import SixpSchedule.Network

open Aeneas Aeneas.Std

namespace SixpSchedule

theorem rust_completed_cells_complementary (offerSlot offerChannel confirmSlot confirmChannel : U8)
    (accepted : Generated.transition.matching_confirm
      offerSlot offerChannel confirmSlot confirmChannel = .ok true) :
    let offer : Cell := ⟨offerSlot.val, offerChannel.val⟩
    let confirmed : Cell := ⟨confirmSlot.val, confirmChannel.val⟩
    Exchange (some offer) (some confirmed) ∧ offer = confirmed := by
  have matchCell : sameCell ⟨offerSlot.val, offerChannel.val⟩ ⟨confirmSlot.val, confirmChannel.val⟩ := by
    rw [rust_matches_confirm_correct] at accepted
    by_cases hslot : offerSlot = confirmSlot
    · have hchannel : offerChannel = confirmChannel := by simpa [hslot] using accepted
      exact ⟨congrArg (fun x : U8 => x.val) hslot, congrArg (fun x : U8 => x.val) hchannel⟩
    · simp [hslot] at accepted
  let history : Exchange (some ⟨offerSlot.val, offerChannel.val⟩)
      (some ⟨confirmSlot.val, confirmChannel.val⟩) :=
    .receiveConfirmation (.sendConfirmation _) matchCell
  exact ⟨history, completed_cells_complementary history⟩

end SixpSchedule
