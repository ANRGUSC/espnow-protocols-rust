import SprayAndWait.Spec

namespace SprayAndWait

structure Ledger where
  held : Nat
  outstanding : Nat
  deriving DecidableEq

def credits (state : Ledger) : Nat := state.held + state.outstanding

inductive Event
  | reserve (holderCount : Nat)
  | accept (grant : Nat)
  | reserveDirect
  | delivered
  | replayOrLoss

/-- Finite accounting for one fresh message. Authentic accepts consume
distinct outstanding reservations. Retransmission or loss is silent. -/
def reserve (state : Ledger) (holding grant : Nat) : Ledger :=
  if 1 < holding ∧ holding ≤ state.held then
    ⟨state.held - grant, state.outstanding + grant⟩
  else state

def step (state : Ledger) : Event → Ledger
  | .reserve holding => reserve state holding (grantHalf holding)
  | .accept grant =>
      if grant ≤ state.outstanding then ⟨state.held + grant, state.outstanding - grant⟩ else state
  | .reserveDirect =>
      if 0 < state.held then ⟨state.held - 1, state.outstanding + 1⟩ else state
  | .delivered => ⟨state.held, state.outstanding - 1⟩
  | .replayOrLoss => state

def replay (initial : Ledger) : List Event → Ledger
  | [] => initial
  | event :: rest => replay (step initial event) rest

theorem step_cannot_mint (state : Ledger) (event : Event) :
    credits (step state event) ≤ credits state := by
  cases event with
  | reserve holding =>
      by_cases h : 1 < holding ∧ holding ≤ state.held
      · have bound : grantHalf holding ≤ holding := Nat.div_le_self _ _
        simp [step, reserve, h, credits] <;> omega
      · simp [step, reserve, h]
  | accept grant =>
      by_cases h : grant ≤ state.outstanding
      · simp only [step, h, if_true, credits]
        omega
      · simp [step, h]
  | reserveDirect =>
      by_cases h : 0 < state.held
      · simp only [step, h, if_true, credits]
        omega
      · simp [step, h]
  | delivered => simp [step, credits]
  | replayOrLoss => simp [step]

theorem credits_never_exceed_initial (initial : Ledger) (events : List Event) :
    credits (replay initial events) ≤ credits initial := by
  induction events generalizing initial with
  | nil => simp [replay]
  | cons event rest ih => exact Nat.le_trans (ih (step initial event)) (step_cannot_mint initial event)

theorem replayed_grant_does_not_mint :
    replay ⟨7, 0⟩ [.reserve 7, .accept 3, .replayOrLoss, .reserve 4] = ⟨5, 2⟩ := by decide

theorem lost_grant_can_remain_outstanding :
    replay ⟨7, 0⟩ [.reserve 7, .replayOrLoss] = ⟨4, 3⟩ := by decide

end SprayAndWait
