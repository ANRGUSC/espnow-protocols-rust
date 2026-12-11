import PagedDissemination.Spec

namespace PagedDissemination

structure PageCheck where
  version : Nat
  present : Nat
  count : Nat
  crc : Nat
  expected : Nat

-- Ordered certificate positions are page slots from one receiver and one manifest.
def checked (version : Nat) (check : PageCheck) : Bool :=
  version == check.version && pageReady check.present check.count check.crc check.expected

def staged (version count : Nat) (pages : List PageCheck) : Bool :=
  count > 0 && count ≤ 4 && pages.length == count && pages.all (checked version)

theorem staged_certificate_covers_manifest (version count : Nat) (pages : List PageCheck)
    (complete : staged version count pages = true) :
    pages.length = count ∧ ∀ page ∈ pages,
      version = page.version ∧ full page.present page.count = true ∧ page.crc = page.expected := by
  simp only [staged, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at complete
  refine ⟨complete.1.2, ?_⟩
  intro page member
  have verified := complete.2 page member
  simpa [checked, pageReady] using verified

theorem missing_page_cannot_stage : staged 7 2 [⟨7,1,1,42,42⟩] = false := by decide

end PagedDissemination
