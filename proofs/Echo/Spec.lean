import Init

namespace Echo

abbrev Node := Nat
abbrev Frame := List Nat

inductive Reception where
  | ignore | join | reject | acceptEcho | acceptReject
  deriving DecidableEq, Repr

def reception (id : Node) (joined fromParent configured awaiting : Bool)
    (peer : Node) (bytes : Frame) : Reception :=
  match bytes with
  | [kind, sender] =>
      if !configured then .ignore
      else if kind = 1 ∧ sender = 0 then
        if id ≠ 65 ∧ joined = false then .join
        else if fromParent then .ignore
        else .reject
      else if sender = peer ∧ awaiting = true then
        if kind = 2 then .acceptEcho else if kind = 3 then .acceptReject else .ignore
      else .ignore
  | _ => .ignore

structure State where
  id : Node
  neighbors : List Node
  joined : Bool := false
  parent : Option Node := none
  pending : List Node := []
  children : List Node := []
  complete : Bool := false
  deriving DecidableEq, Repr

inductive Action where
  | send (to : Node) (bytes : Frame)
  | report
  deriving DecidableEq, Repr

def finish (s : State) : State × List Action :=
  if s.pending.isEmpty && !s.complete then
    ({s with complete := true}, [s.parent.elim .report (fun to => .send to [2, s.id])])
  else
    (s, [])

def join (s : State) (parent : Option Node) : State × List Action :=
  let pending := s.neighbors.filter (fun to => parent != some to)
  let (next, tail) := finish {s with joined := true, parent, pending}
  (next, (pending.map fun to => .send to [1, 0]) ++ tail)

def resolve (s : State) (peer : Node) (child : Bool) : State × List Action :=
  let pending := s.pending.filter (· != peer)
  let children := if child then s.children ++ [peer] else s.children
  finish {s with pending, children}

def applyReception (s : State) (peer : Node) : Reception → State × List Action
  | .ignore => (s, [])
  | .join => join s (some peer)
  | .reject => (s, [.send peer [3, s.id]])
  | .acceptEcho => resolve s peer true
  | .acceptReject => resolve s peer false

def receive (s : State) (peer : Node) (bytes : Frame) : State × List Action :=
  applyReception s peer
    (reception s.id s.joined (s.parent == some peer) (s.neighbors.contains peer)
      (s.pending.contains peer) peer bytes)

def timer (s : State) (token : Nat) : State × List Action :=
  if s.id = 65 ∧ s.joined = false ∧ token = 0 then join s none else (s, [])

theorem parent_explore_ignored (s : State) (peer : Node)
    (joined : s.joined = true) (parent : s.parent = some peer) :
    receive s peer [1, 0] = (s, []) := by
  simp [receive, reception, joined, parent, applyReception]

theorem finish_silent_with_pending (s : State) (pending : s.pending ≠ []) :
    finish s = (s, []) := by
  cases h : s.pending with
  | nil => exact False.elim (pending h)
  | cons head tail => simp [finish, h]

theorem finish_silent_after_completion (s : State) (complete : s.complete = true) :
    finish s = (s, []) := by
  simp [finish, complete]

theorem resolve_consumes_sender (s : State) (peer : Node) (child : Bool) :
    peer ∉ (resolve s peer child).1.pending := by
  simp only [resolve, finish]
  split <;> simp

theorem receive_preserves_joined_parent (s : State) (peer : Node) (bytes : Frame)
    (joined : s.joined = true) : (receive s peer bytes).1.parent = s.parent := by
  unfold receive
  generalize h : reception _ _ _ _ _ _ _ = result
  cases result <;> simp [applyReception, resolve, finish]
  · unfold reception at h
    split at h <;> simp [joined] at h
    all_goals (repeat (first | contradiction | split at h))
  all_goals split <;> rfl

end Echo
