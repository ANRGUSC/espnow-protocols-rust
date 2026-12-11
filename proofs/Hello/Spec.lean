import Init

namespace Hello

def startDelay (id : Nat) : Option Nat :=
  if id = 65 then some 1000 else none

def repeatDelay (id token : Nat) : Option Nat :=
  if id = 65 ∧ token = 0 then some 2000 else none

def wire : List Nat := 1 :: 104 :: 105 :: List.replicate 14 0

def payload : List Nat → Option (List Nat)
  | tag :: body => if tag = 1 ∧ body.length = 16 then some body else none
  | [] => none

def terminator (b : Nat) : Bool := b == 0

def visible (body : List Nat) : List Nat :=
  body.takeWhile fun b => !terminator b

theorem start_delay_spec (id delay : Nat) :
    startDelay id = some delay ↔ id = 65 ∧ delay = 1000 := by
  by_cases h : id = 65 <;> simp [startDelay, h, eq_comm]

theorem repeat_delay_spec (id token delay : Nat) :
    repeatDelay id token = some delay ↔ id = 65 ∧ token = 0 ∧ delay = 2000 := by
  by_cases h : id = 65 ∧ token = 0
  · simp [repeatDelay, h, eq_comm]
  · simp [repeatDelay, h]
    omega

theorem payload_spec (bytes body : List Nat) :
    payload bytes = some body ↔ bytes = 1 :: body ∧ body.length = 16 := by
  cases bytes with
  | nil => simp [payload]
  | cons tag tail =>
    by_cases h : tag = 1 ∧ tail.length = 16
    · simp [payload, h]
      intro e
      simpa [← e] using h.2
    · simp [payload, h]
      intro tagEq tailEq bodyLen
      exact h ⟨tagEq, tailEq ▸ bodyLen⟩

theorem terminator_spec (b : Nat) : terminator b = true ↔ b = 0 := by
  simp [terminator]

theorem visible_stops_at_first_nul (front tail : List Nat) (noNul : 0 ∉ front) :
    visible (front ++ 0 :: tail) = front := by
  induction front with
  | nil => simp [visible, terminator]
  | cons b rest ih =>
    have bNonzero : b ≠ 0 := by
      intro h
      exact noNul (h ▸ List.mem_cons_self)
    have restNonzero : 0 ∉ rest := fun h => noNul (List.mem_cons_of_mem _ h)
    simp [visible, terminator, bNonzero] at ih ⊢
    exact ih restNonzero

theorem visible_without_nul (body : List Nat) (noNul : 0 ∉ body) : visible body = body := by
  induction body with
  | nil => rfl
  | cons b rest ih =>
    have bNonzero : b ≠ 0 := by
      intro h
      exact noNul (h ▸ List.mem_cons_self)
    have restNonzero : 0 ∉ rest := fun h => noNul (List.mem_cons_of_mem _ h)
    simp [visible, terminator, bNonzero] at ih ⊢
    exact ih restNonzero

theorem wire_size : wire.length = 17 := rfl

theorem wire_visible : (payload wire).map visible = some [104, 105] := rfl

end Hello
