import Std

namespace BcpCollection

structure Candidate where
  node : Nat
  score : Int
  deriving DecidableEq, Repr

def improves (highest challenger : Int) : Bool := decide (highest < challenger)

def better (current candidate : Candidate) : Candidate :=
  if improves current.score candidate.score then candidate else current

def scan (current : Candidate) (candidates : List Candidate) : Candidate :=
  candidates.foldl better current

def wait : Candidate := ⟨0, 0⟩

structure Ledger where
  injected : Nat
  queued : Nat
  pending : Nat
  delivered : Nat
  dropped : Nat
  deriving DecidableEq, Repr

def initial : Ledger := ⟨0, 0, 0, 0, 0⟩

def conserved (state : Ledger) : Prop :=
  state.injected = state.queued + state.pending + state.delivered + state.dropped

inductive Move : Ledger → Ledger → Prop
  | injection (state : Ledger) : Move state { state with injected := state.injected + 1, queued := state.queued + 1 }
  | send (state : Ledger) : 0 < state.queued →
      Move state { state with queued := state.queued - 1, pending := state.pending + 1 }
  | accepted (state : Ledger) : 0 < state.pending →
      Move state { state with pending := state.pending - 1, queued := state.queued + 1 }
  | delivery (state : Ledger) : 0 < state.pending →
      Move state { state with pending := state.pending - 1, delivered := state.delivered + 1 }
  | loss (state : Ledger) : 0 < state.pending →
      Move state { state with pending := state.pending - 1, dropped := state.dropped + 1 }
  | overflow (state : Ledger) :
      Move state { state with injected := state.injected + 1, dropped := state.dropped + 1 }
  | duplicate (state : Ledger) : Move state state

end BcpCollection
