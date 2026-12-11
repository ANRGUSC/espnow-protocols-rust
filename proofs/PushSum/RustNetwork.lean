import PushSum.Local
import PushSum.Network

open Aeneas Aeneas.Std

namespace PushSum

inductive RustStep : Ledger → Ledger → Prop where
  | push (rest pending : Nat) (value : U32) (kept sent : Nat)
      (ran : rustSplit value = .ok (kept, sent)) :
      RustStep ⟨rest + value.val, pending⟩ ⟨rest + kept, pending + sent⟩
  | receipt (held remaining share : Nat) : RustStep ⟨held, remaining + share⟩ ⟨held + share, remaining⟩
  | noReceipt (ledger : Ledger) : RustStep ledger ledger

theorem rust_step_refines (move : RustStep before after) : Step before after := by
  cases move with
  | push rest pending value kept sent ran =>
      rw [rust_split_correct] at ran
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ran).symm
      exact .push rest pending value.val
  | receipt => exact .receipt _ _ _
  | noReceipt => exact .noReceipt _

inductive RustHistory : Ledger → Ledger → Prop where
  | start (ledger : Ledger) : RustHistory ledger ledger
  | extend : RustHistory first before → RustStep before after → RustHistory first after

theorem rust_history_conserves (trace : RustHistory first last) : last.total = first.total := by
  apply history_conserves
  induction trace with
  | start => exact .start _
  | extend _ move ih => exact .extend ih (rust_step_refines move)

end PushSum
