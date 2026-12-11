import PagedDissemination.Local
import PagedDissemination.Network

open Aeneas Aeneas.Std

namespace PagedDissemination

structure Receipt where
  version : Nat
  present : U8
  count : U8
  actual : U16
  expected : U16

def observe (receipt : Receipt) : PageCheck :=
  ⟨receipt.version, receipt.present.val, receipt.count.val, receipt.actual.val, receipt.expected.val⟩

-- Receipts are indexed by required page position by the staging wrapper.
-- Each receipt comes from that page under the same retained manifest.
theorem rust_staged_certificate_covers_manifest (version : Nat) (count mask : U8) (receipts : List Receipt)
    (stagedMask : Generated.transition.all_pages_ready mask count = .ok true)
    (slots : receipts.length = count.val)
    (validated : ∀ receipt ∈ receipts, version = receipt.version ∧
      Generated.transition.page_ready receipt.present receipt.count receipt.actual receipt.expected = .ok true) :
    full mask.val count.val = true ∧ receipts.length = count.val ∧ ∀ receipt ∈ receipts,
      version = receipt.version ∧ full receipt.present.val receipt.count.val = true ∧
      receipt.actual.val = receipt.expected.val := by
  rw [rust_all_pages_ready_correct] at stagedMask
  refine ⟨Result.ok_injective stagedMask, slots, ?_⟩
  intro receipt found
  obtain ⟨same, check⟩ := validated receipt found
  rw [rust_page_ready_correct] at check
  exact ⟨same, (page_ready_exact _ _ _ _).mp (Result.ok_injective check)⟩

end PagedDissemination
