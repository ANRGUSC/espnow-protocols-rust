import Init

namespace Echo.Network

universe u

inductive Reply where
  | echo
  | reject

/-- A summary of one finite prefix. `reply a b` is the first response consumed by `a`
from `b`. `joinAt` is relevant only for joined nodes. -/
structure Run (Node : Type u) where
  root : Node
  edge : Node → Node → Prop
  historyLength : Nat
  joined : Node → Prop
  joinAt : Node → Nat
  parent : Node → Option Node
  complete : Node → Prop
  reply : Node → Node → Option Reply

variable {Node : Type u}

/-- Local and causal obligations on a finite prefix. A response must originate at
an earlier send within this run for `echo_cause` and `reject_cause` to hold. -/
structure Run.Valid (run : Run Node) : Prop where
  symmetric : ∀ {a b}, run.edge a b → run.edge b a
  join_in_prefix : ∀ {a}, run.joined a → run.joinAt a < run.historyLength
  root_parent : run.parent run.root = none
  joined_parent : ∀ {a}, run.joined a → a ≠ run.root → ∃ b, run.parent a = some b
  parent_cause : ∀ {a b}, run.parent a = some b →
    run.joined a ∧ run.edge a b ∧ run.joined b ∧ run.joinAt b < run.joinAt a
  complete_iff : ∀ {a}, run.complete a ↔ run.joined a ∧
    ∀ b, run.edge a b → run.parent a ≠ some b → ∃ result, run.reply a b = some result
  echo_cause : ∀ {a b}, run.reply a b = some .echo →
    run.complete b ∧ run.parent b = some a
  reject_cause : ∀ {a b}, run.reply a b = some .reject →
    (run.joined b ∨ b = run.root) ∧ run.parent b ≠ some a

inductive Reachable (edge : Node → Node → Prop) (root : Node) : Node → Prop where
  | here : Reachable edge root root
  | next {a b} : Reachable edge root a → edge a b → Reachable edge root b

/-- One or more links from child to parent. -/
inductive Ancestor (run : Run Node) : Node → Node → Prop where
  | parent {a b} : run.parent a = some b → Ancestor run a b
  | through {a b c} : run.parent a = some b → Ancestor run b c → Ancestor run a c

variable {run : Run Node}

theorem ancestor_earlier (valid : run.Valid) {a b : Node} (path : Ancestor run a b) :
    run.joinAt b < run.joinAt a := by
  induction path with
  | parent edge => exact (valid.parent_cause edge).2.2.2
  | through edge _ earlier => exact Nat.lt_trans earlier (valid.parent_cause edge).2.2.2

theorem parent_acyclic (valid : run.Valid) (a : Node) : ¬ Ancestor run a a :=
  fun cycle => Nat.lt_irrefl _ (ancestor_earlier valid cycle)

theorem joined_has_root (valid : run.Valid) {a : Node} (joined : run.joined a) :
    a = run.root ∨ Ancestor run a run.root := by
  suffices go : ∀ time a, run.joinAt a = time → run.joined a →
      a = run.root ∨ Ancestor run a run.root from go _ a rfl joined
  intro time
  induction time using Nat.strongRecOn with
  | ind time smaller =>
    intro a atTime joined
    by_cases isRoot : a = run.root
    · exact Or.inl isRoot
    · obtain ⟨b, parent⟩ := valid.joined_parent joined isRoot
      have cause := valid.parent_cause parent
      have earlier : run.joinAt b < time := atTime ▸ cause.2.2.2
      rcases smaller _ earlier b rfl cause.2.2.1 with rfl | path
      · exact Or.inr (.parent parent)
      · exact Or.inr (.through parent path)

theorem joined_is_reachable (valid : run.Valid) {a : Node} (joined : run.joined a) :
    Reachable run.edge run.root a := by
  rcases joined_has_root valid joined with rfl | path
  · exact .here
  · suffices reversePath : ∀ {a b}, Ancestor run a b → Reachable run.edge run.root b →
        Reachable run.edge run.root a from reversePath path .here
    intro a b path
    induction path with
    | parent parent =>
      intro reached
      exact .next reached (valid.symmetric (valid.parent_cause parent).2.1)
    | through parent _ link =>
      intro reached
      exact .next (link reached) (valid.symmetric (valid.parent_cause parent).2.1)

/-- Recorded children are real children that have completed their own waits. -/
theorem recorded_child_sound (valid : run.Valid) {a b : Node}
    (recorded : run.reply a b = some .echo) : run.complete b ∧ run.parent b = some a :=
  valid.echo_cause recorded

theorem completed_parent_records_child (valid : run.Valid) {a b : Node}
    (complete : run.complete a) (parent : run.parent b = some a) :
    run.reply a b = some .echo := by
  have childCause := valid.parent_cause parent
  have apart : run.parent a ≠ some b := by
    intro reverse
    exact Nat.lt_asymm childCause.2.2.2 (valid.parent_cause reverse).2.2.2
  obtain ⟨reply, consumed⟩ := (valid.complete_iff.mp complete).2 b
    (valid.symmetric childCause.2.1) apart
  cases reply with
  | echo => exact consumed
  | reject => exact ((valid.reject_cause consumed).2 parent).elim

private theorem all_joined_complete (valid : run.Valid) (rootComplete : run.complete run.root)
    {a : Node} (joined : run.joined a) : run.complete a := by
  rcases joined_has_root valid joined with rfl | path
  · exact rootComplete
  · suffices completePath : ∀ {a b}, Ancestor run a b → run.complete b → run.complete a from
      completePath path rootComplete
    intro a b path
    induction path with
    | parent parent =>
      intro complete
      exact (recorded_child_sound valid (completed_parent_records_child valid complete parent)).1
    | through parent _ link =>
      intro complete
      exact (recorded_child_sound valid (completed_parent_records_child valid (link complete) parent)).1

private theorem neighbor_joined (valid : run.Valid) (rootJoined : run.joined run.root)
    {a b : Node} (complete : run.complete a) (edge : run.edge a b) : run.joined b := by
  by_cases parent : run.parent a = some b
  · exact (valid.parent_cause parent).2.2.1
  · obtain ⟨reply, consumed⟩ := (valid.complete_iff.mp complete).2 b edge parent
    cases reply with
    | echo => exact (valid.complete_iff.mp (valid.echo_cause consumed).1).1
    | reject =>
      rcases (valid.reject_cause consumed).1 with joined | rfl
      · exact joined
      · exact rootJoined

/-- Safety with arbitrary loss, duplication and order, under authentic causal delivery.
The root's report certifies participation and completion throughout its configured component. -/
theorem root_completion_sound (valid : run.Valid) (rootComplete : run.complete run.root)
    {a : Node} (connected : Reachable run.edge run.root a) : run.joined a ∧ run.complete a := by
  have rootJoined := (valid.complete_iff.mp rootComplete).1
  induction connected with
  | here => exact ⟨rootJoined, rootComplete⟩
  | next _ edge done =>
    have joined := neighbor_joined valid rootJoined done.2 edge
    exact ⟨joined, all_joined_complete valid rootComplete joined⟩

/-- Delivery obligations at the end of a finite prefix. Every outgoing exploration
has reached its destination, required cross-edge rejects have been consumed, and
each echo sent by a completed child has been consumed by its parent. -/
structure DeliveryClosed (run : Run Node) : Prop where
  started : run.joined run.root
  explore : ∀ {a b}, run.joined a → run.edge a b → run.parent a ≠ some b → run.joined b
  reject : ∀ {a b}, run.joined a → run.edge a b → run.parent a ≠ some b →
    run.parent b ≠ some a → run.reply a b = some .reject
  echo : ∀ {a b}, run.complete b → run.parent b = some a → run.reply a b = some .echo

theorem delivery_covers_component (valid : run.Valid) (delivery : DeliveryClosed run)
    {a : Node} (connected : Reachable run.edge run.root a) : run.joined a := by
  induction connected with
  | here => exact delivery.started
  | @next a b _ edge joined =>
    by_cases parent : run.parent a = some b
    · exact (valid.parent_cause parent).2.2.1
    · exact delivery.explore joined edge parent

private theorem delivery_completes_joined (valid : run.Valid) (delivery : DeliveryClosed run)
    {a : Node} (joined : run.joined a) : run.complete a := by
  suffices go : ∀ fuel a, run.historyLength - run.joinAt a = fuel → run.joined a →
      run.complete a from go _ a rfl joined
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel smaller =>
    intro a atFuel joined
    apply valid.complete_iff.mpr
    refine ⟨joined, ?_⟩
    intro b edge notParent
    by_cases child : run.parent b = some a
    · have cause := valid.parent_cause child
      have childJoined := cause.1
      have childInPrefix := valid.join_in_prefix childJoined
      have childLater := cause.2.2.2
      have less : run.historyLength - run.joinAt b < fuel := by omega
      have childComplete := smaller _ less b rfl childJoined
      exact ⟨.echo, delivery.echo childComplete child⟩
    · exact ⟨.reject, delivery.reject joined edge notParent child⟩

/-- Conditional progress for any fixed configured component, including an isolated root.
No premise grants successful delivery of an echo before its sender has completed. -/
theorem delivery_closed_completes_component (valid : run.Valid) (delivery : DeliveryClosed run)
    {a : Node} (connected : Reachable run.edge run.root a) : run.joined a ∧ run.complete a := by
  have joined := delivery_covers_component valid delivery connected
  exact ⟨joined, delivery_completes_joined valid delivery joined⟩

theorem delivery_closed_completes_root (valid : run.Valid) (delivery : DeliveryClosed run) :
    run.complete run.root := (delivery_closed_completes_component valid delivery .here).2

/-- `false` is A and `true` is its only neighbor B. A's Explore reaches B,
which completes immediately. The parameter controls whether B's Echo reaches A. -/
private def twoNode (echoDelivered : Bool) : Run Bool where
  root := false
  edge := (· ≠ ·)
  historyLength := 3
  joined := fun _ => True
  joinAt := fun b => if b then 1 else 0
  parent := fun b => if b then some false else none
  complete := fun b => b = true ∨ echoDelivered = true
  reply := fun a b => if !a && b && echoDelivered then some .echo else none

private theorem twoNode_valid (echoDelivered : Bool) : (twoNode echoDelivered).Valid where
  symmetric := fun edge same => edge same.symm
  join_in_prefix := by intro a _; cases a <;> simp [twoNode]
  root_parent := rfl
  joined_parent := by intro a _ notRoot; cases a <;> simp_all [twoNode]
  parent_cause := by intro a b h; cases a <;> cases b <;> simp_all [twoNode]
  complete_iff := by
    intro a
    cases a <;> cases echoDelivered <;> simp [twoNode]
    all_goals first
      | (intro all; exact all true (by decide))
      | (intro b edge; cases b <;> simp_all)
  echo_cause := by intro a b h; cases a <;> cases b <;> cases echoDelivered <;> simp_all [twoNode]
  reject_cause := by intro a b h; cases a <;> cases b <;> cases echoDelivered <;> simp_all [twoNode]

/-- A genuine Echo may be lost after the leaf completes, so unconditional root
completion is false even on a connected graph of two nodes. -/
theorem lost_reply_counterexample :
    ∃ run : Run Bool, run.Valid ∧ Reachable run.edge run.root true ∧ run.joined run.root ∧
      run.complete true ∧ ¬ run.complete run.root ∧ ¬ DeliveryClosed run := by
  refine ⟨twoNode false, twoNode_valid false, .next .here (by simp [twoNode]),
    trivial, Or.inl rfl, by simp [twoNode], ?_⟩
  intro delivery
  have delivered := delivery.echo (a := false) (b := true) (Or.inl rfl) rfl
  cases delivered

theorem delivered_reply_positive_example :
    ∃ run : Run Bool, run.Valid ∧ DeliveryClosed run ∧ run.complete run.root := by
  refine ⟨twoNode true, twoNode_valid true, ?_, Or.inr rfl⟩
  refine ⟨trivial, fun _ _ _ => trivial, ?_, ?_⟩
  · intro a b _ edge notParent notChild
    cases a <;> cases b <;> simp_all [twoNode]
  · intro a b _ parent
    cases a <;> cases b <;> simp_all [twoNode]

end Echo.Network
