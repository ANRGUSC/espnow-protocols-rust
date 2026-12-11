import PushSum.Spec

namespace PushSum

structure Ledger where
  held : Nat
  pending : Nat
  deriving DecidableEq

def Ledger.total (ledger : Ledger) : Nat := ledger.held + ledger.pending

-- Measure one coordinate at a time: sum units or weight units. A receipt
-- consumes the uniquely identified pending share, as required by the trace contract.
inductive Step : Ledger → Ledger → Prop where
  | push (rest pending value : Nat) :
      Step ⟨rest + value, pending⟩ ⟨rest + (split value).1, pending + (split value).2⟩
  | receipt (held remaining share : Nat) : Step ⟨held, remaining + share⟩ ⟨held + share, remaining⟩
  | noReceipt (ledger : Ledger) : Step ledger ledger

inductive History : Ledger → Ledger → Prop where
  | start (ledger : Ledger) : History ledger ledger
  | extend : History first before → Step before after → History first after

theorem history_conserves {first last : Ledger} (trace : History first last) : last.total = first.total := by
  induction trace with
  | start => rfl
  | @extend before after trace move ih =>
      have preserved : after.total = before.total := by
        cases move with
        | push rest pending value =>
            have split := split_conserves value
            simp only [Ledger.total]
            omega
        | receipt held remaining share => simp only [Ledger.total]; omega
        | noReceipt => rfl
      exact preserved.trans ih

theorem loss_changes_node_held_mass : History ⟨401, 0⟩ ⟨201, 200⟩ := by
  exact .extend (.start _) (.push 0 0 401)

end PushSum
