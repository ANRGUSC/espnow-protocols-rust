import Init

namespace Flooding

universe u

/-- A decoded update. The payload type can include wire data such as the origin. -/
structure Snapshot (Payload : Type u) where
  version : Nat
  payload : Payload

/-- The next snapshot and the optional single broadcast request. -/
abbrev Transition (Payload : Type u) :=
  Option (Snapshot Payload) → Option (Snapshot Payload) →
    Option (Snapshot Payload) × Option (Snapshot Payload)

variable {Payload : Type u} {n : Nat}

/-- Publications and decoded receptions obey the same strict version rule.
Rejected inputs are represented by `none`. -/
def advance : Transition Payload
  | current, none => (current, none)
  | none, some incoming => (some incoming, some incoming)
  | some current, some incoming =>
    if current.version < incoming.version then
      (some incoming, some incoming)
    else
      (some current, none)

def Reached (current : Option (Snapshot Payload)) (version : Nat) : Prop :=
  ∃ snapshot, current = some snapshot ∧ version ≤ snapshot.version

private theorem advance_source
    (current incoming : Option (Snapshot Payload)) :
    (advance current incoming).1 = current ∨ (advance current incoming).1 = incoming := by
  cases incoming with
  | none => exact Or.inl rfl
  | some update =>
    cases current with
    | none => exact Or.inr rfl
    | some snapshot =>
      by_cases h : snapshot.version < update.version <;> simp [advance, h]

private theorem advance_preserves_reached
    (current incoming : Option (Snapshot Payload)) (version : Nat)
    (h : Reached current version) : Reached (advance current incoming).1 version := by
  obtain ⟨previous, rfl, hle⟩ := h
  cases incoming with
  | none => exact ⟨previous, rfl, hle⟩
  | some update =>
    by_cases hnew : previous.version < update.version
    · exact ⟨update, by simp [advance, hnew], Nat.le_trans hle (Nat.le_of_lt hnew)⟩
    · exact ⟨previous, by simp [advance, hnew], hle⟩

private theorem advance_reaches_incoming (current : Option (Snapshot Payload))
    (incoming : Snapshot Payload) :
    Reached (advance current (some incoming)).1 incoming.version := by
  cases current with
  | none => exact ⟨incoming, rfl, Nat.le_refl _⟩
  | some previous =>
    by_cases hnew : previous.version < incoming.version
    · exact ⟨incoming, by simp [advance, hnew], Nat.le_refl _⟩
    · exact ⟨previous, by simp [advance, hnew], Nat.le_of_not_lt hnew⟩

private theorem advance_broadcast
    (current incoming : Option (Snapshot Payload)) (sent : Snapshot Payload)
    (h : (advance current incoming).2 = some sent) :
    (advance current incoming).1 = some sent ∧ ¬ Reached current sent.version := by
  cases incoming with
  | none => simp [advance] at h
  | some update =>
    cases current with
    | none =>
      simp [advance] at h
      subst sent
      simp [advance, Reached]
    | some previous =>
      by_cases hnew : previous.version < update.version
      · simp [advance, hnew] at h
        subst sent
        simp [advance, hnew, Reached, Nat.not_le_of_lt hnew]
      · simp [advance, hnew] at h

/-- Already decoded publication or reception at one node in a fixed roster. -/
structure Event (n : Nat) (Payload : Type u) where
  node : Fin n
  input : Option (Snapshot Payload)

abbrev Network (n : Nat) (Payload : Type u) := Fin n → Option (Snapshot Payload)

def next (step : Transition Payload) (state : Network n Payload)
    (event : Event n Payload) : Network n Payload :=
  fun i => if i = event.node then (step (state i) event.input).1 else state i

def finish (step : Transition Payload) (state : Network n Payload) :
    List (Event n Payload) → Network n Payload
  | [] => state
  | event :: rest => finish step (next step state event) rest

/-- Keep one sender in this list for each broadcast of the chosen version. -/
def senders (step : Transition Payload) (version : Nat) (state : Network n Payload) :
    List (Event n Payload) → List (Fin n)
  | [] => []
  | event :: rest =>
    let tail := senders step version (next step state event) rest
    match (step (state event.node) event.input).2 with
    | none => tail
    | some request => if request.version = version then event.node :: tail else tail

private theorem next_preserves_reached (state : Network n Payload)
    (event : Event n Payload) (node : Fin n) (version : Nat)
    (h : Reached (state node) version) : Reached (next advance state event node) version := by
  unfold next
  split
  · exact advance_preserves_reached _ _ _ h
  · exact h

private theorem reached_not_mem_senders (version : Nat)
    (node : Fin n) (events : List (Event n Payload)) (state : Network n Payload)
    (h : Reached (state node) version) :
    node ∉ senders advance version state events := by
  induction events generalizing state with
  | nil => simp [senders]
  | cons event rest ih =>
    have htail := ih (next advance state event)
      (next_preserves_reached state event node version h)
    simp only [senders]
    split
    · exact htail
    · rename_i sent hsent
      split
      · rename_i hversion
        simp only [List.mem_cons, not_or]
        refine ⟨?_, htail⟩
        intro hnode
        have blocked := (advance_broadcast _ _ _ hsent).2
        rw [← hnode, hversion] at blocked
        exact blocked h
      · exact htail

private theorem senders_nodup (version : Nat) (events : List (Event n Payload))
    (state : Network n Payload) : (senders advance version state events).Nodup := by
  induction events generalizing state with
  | nil => exact List.nodup_nil
  | cons event rest ih =>
    simp only [senders]
    split
    · exact ih _
    · rename_i sent hsent
      split
      · rename_i hversion
        have hreached : Reached (next advance state event event.node) version := by
          refine ⟨sent, ?_, by omega⟩
          simp only [next]
          exact (advance_broadcast _ _ _ hsent).1
        exact List.nodup_cons.mpr
          ⟨reached_not_mem_senders version event.node rest _ hreached, ih _⟩
      · exact ih _

/-- Arbitrary finite publication/reception schedules contribute at most one
request per node for a given version. Each node retains its state. -/
theorem broadcast_bound (step : Transition Payload)
    (implements : ∀ current incoming, step current incoming = advance current incoming)
    (version : Nat) (state : Network n Payload) (events : List (Event n Payload)) :
    (senders step version state events).length ≤ n := by
  have heq : step = advance := funext fun current => funext fun incoming =>
    implements current incoming
  subst step
  have h := (senders_nodup version events state).length_le_of_subset
    (l₂ := List.finRange n) (by intro node _; exact List.mem_finRange node)
  simpa using h

/-- All observable states obey an invariant that holds for both the initial
snapshots and every accepted input. The invariant may relate versions to payloads. -/
theorem finish_valid (step : Transition Payload)
    (implements : ∀ current incoming, step current incoming = advance current incoming)
    (predicate : Snapshot Payload → Prop)
    (state : Network n Payload) (events : List (Event n Payload))
    (initial : ∀ node snapshot, state node = some snapshot → predicate snapshot)
    (inputs : ∀ event ∈ events, ∀ snapshot, event.input = some snapshot → predicate snapshot)
    (node : Fin n) (snapshot : Snapshot Payload)
    (installed : finish step state events node = some snapshot) :
    predicate snapshot := by
  have heq : step = advance := funext fun current => funext fun incoming =>
    implements current incoming
  subst step
  induction events generalizing state with
  | nil => exact initial node snapshot installed
  | cons event rest ih =>
    apply ih (next advance state event) ?_ ?_ installed
    · intro i value h
      by_cases hi : i = event.node
      · rw [next, if_pos hi] at h
        rcases advance_source (state i) event.input with hprev | hinput
        · exact initial i value (hprev ▸ h)
        · exact inputs event (by simp) value (hinput ▸ h)
      · exact initial i value (by simpa [next, hi] using h)
    · intro e hmem
      exact inputs e (List.mem_cons_of_mem event hmem)

/-- Given a unique intended payload per version, two nodes at the same version
retain the same payload even if they process different schedules of inputs. -/
theorem agreement (step : Transition Payload)
    (implements : ∀ current incoming, step current incoming = advance current incoming)
    (valueFor : Nat → Payload) (state : Network n Payload) (events : List (Event n Payload))
    (initial : ∀ node snapshot, state node = some snapshot → snapshot.payload = valueFor snapshot.version)
    (inputs : ∀ event ∈ events, ∀ snapshot, event.input = some snapshot →
      snapshot.payload = valueFor snapshot.version)
    (a b : Fin n) (x y : Snapshot Payload)
    (ha : finish step state events a = some x) (hb : finish step state events b = some y)
    (sameVersion : x.version = y.version) : x.payload = y.payload := by
  have hx := finish_valid step implements (fun s => s.payload = valueFor s.version)
    state events initial inputs a x ha
  have hy := finish_valid step implements (fun s => s.payload = valueFor s.version)
    state events initial inputs b y hb
  rw [hx, hy, sameVersion]

private theorem finish_preserves_reached (version : Nat) (node : Fin n)
    (events : List (Event n Payload)) (state : Network n Payload)
    (h : Reached (state node) version) : Reached (finish advance state events node) version := by
  induction events generalizing state with
  | nil => exact h
  | cons event rest ih =>
    exact ih _ (next_preserves_reached state event node version h)

/-- Delivery is conditional on an actual input at the destination. Packets can
arrive in arbitrary order and a later receipt cannot undo reaching a version. -/
theorem reaches_delivered_version (step : Transition Payload)
    (implements : ∀ current incoming, step current incoming = advance current incoming)
    (state : Network n Payload) (events : List (Event n Payload)) (node : Fin n)
    (delivered : Snapshot Payload) (delivery : Event n Payload)
    (occurs : delivery ∈ events) (target : delivery.node = node)
    (packet : delivery.input = some delivered) :
    Reached (finish step state events node) delivered.version := by
  have heq : step = advance := funext fun current => funext fun incoming =>
    implements current incoming
  subst step
  induction events generalizing state with
  | nil => simp at occurs
  | cons event rest ih =>
    rcases List.mem_cons.mp occurs with h | h
    · subst event
      subst node
      refine finish_preserves_reached _ delivery.node rest (next advance state delivery) ?_
      simpa [next, packet] using advance_reaches_incoming (state delivery.node) delivered
    · exact ih _ h

/-- If the destination processes an update of the greatest version admitted by
the trace, it still stores that version at the end of the trace. -/
theorem installs_highest_delivered_version (step : Transition Payload)
    (implements : ∀ current incoming, step current incoming = advance current incoming)
    (state : Network n Payload) (events : List (Event n Payload)) (node : Fin n)
    (delivered : Snapshot Payload) (delivery : Event n Payload)
    (occurs : delivery ∈ events) (target : delivery.node = node)
    (packet : delivery.input = some delivered)
    (initialBound : ∀ i snapshot, state i = some snapshot → snapshot.version ≤ delivered.version)
    (inputBound : ∀ e ∈ events, ∀ snapshot, e.input = some snapshot →
      snapshot.version ≤ delivered.version) :
    ∃ snapshot, finish step state events node = some snapshot ∧ snapshot.version = delivered.version := by
  obtain ⟨snapshot, installed, lower⟩ :=
    reaches_delivered_version step implements state events node delivered delivery occurs target packet
  have upper := finish_valid step implements (fun s => s.version ≤ delivered.version)
    state events initialBound inputBound node snapshot installed
  exact ⟨snapshot, installed, Nat.le_antisymm upper lower⟩

/-- Every node converges once the trace delivers the same greatest version to
each node and each version identifies one payload. The theorem assumes actual
delivery at each node, which can follow from appropriate forwarding schedules. -/
theorem convergence_after_highest_delivery (step : Transition Payload)
    (implements : ∀ current incoming, step current incoming = advance current incoming)
    (state : Network n Payload) (events : List (Event n Payload))
    (version : Nat) (valueFor : Nat → Payload)
    (initial : ∀ node snapshot, state node = some snapshot →
      snapshot.version ≤ version ∧ snapshot.payload = valueFor snapshot.version)
    (inputs : ∀ event ∈ events, ∀ snapshot, event.input = some snapshot →
      snapshot.version ≤ version ∧ snapshot.payload = valueFor snapshot.version)
    (coverage : ∀ node, ∃ delivery ∈ events, ∃ snapshot,
      delivery.node = node ∧ delivery.input = some snapshot ∧ snapshot.version = version) :
    finish step state events = fun _ => some ⟨version, valueFor version⟩ := by
  funext node
  obtain ⟨delivery, occurs, sent, target, packet, hsent⟩ := coverage node
  obtain ⟨installed, hinstalled, hversion⟩ :=
    installs_highest_delivered_version step implements state events node sent delivery
      occurs target packet (fun i s h => hsent ▸ (initial i s h).1)
      (fun e hin s h => hsent ▸ (inputs e hin s h).1)
  have hvalue := finish_valid step implements (fun s => s.payload = valueFor s.version)
    state events (fun i s h => (initial i s h).2)
    (fun e hin s h => (inputs e hin s h).2) node installed hinstalled
  rw [hinstalled]
  cases installed
  simp_all

private def choose (earlier later : Option (Snapshot Payload)) : Option (Snapshot Payload) :=
  (advance earlier later).1

private theorem choose_assoc (a b c : Option (Snapshot Payload)) :
    choose (choose a b) c = choose a (choose b c) := by
  cases a <;> cases b <;> cases c <;> simp [choose, advance]
  all_goals grind

/-- Find the earliest snapshot among those with greatest version. -/
def firstMaximum : List (Snapshot Payload) → Option (Snapshot Payload)
  | [] => none
  | candidate :: rest => choose (some candidate) (firstMaximum rest)

private theorem fold_choose (initial : Option (Snapshot Payload)) (updates : List (Snapshot Payload)) :
    updates.foldl (fun current update => choose current (some update)) initial =
      choose initial (firstMaximum updates) := by
  induction updates generalizing initial with
  | nil => rfl
  | cons update rest ih =>
    rw [List.foldl_cons, ih, choose_assoc]
    rfl

/-- The sequence of valid inputs processed by one node. -/
def localInputs (node : Fin n) : List (Event n Payload) → List (Snapshot Payload)
  | [] => []
  | event :: rest =>
    if event.node = node then event.input.toList ++ localInputs node rest
    else localInputs node rest

private theorem finish_at_node (state : Network n Payload)
    (node : Fin n) (events : List (Event n Payload)) :
    finish advance state events node =
      (localInputs node events).foldl (fun current update => choose current (some update))
        (state node) := by
  induction events generalizing state with
  | nil => rfl
  | cons event rest ih =>
    simp only [finish, ih, localInputs]
    by_cases h : node = event.node
    · simp only [next, if_pos h, if_pos h.symm, List.foldl_append]
      cases event.input <;> simp [choose, advance]
    · have h' : event.node ≠ node := Ne.symm h
      simp [next, h, h']

/-- The final state matches the first occurrence of the maximum seen locally.
The beginning of the history contains any initial snapshot. -/
theorem maximum_version_history (step : Transition Payload)
    (implements : ∀ current incoming, step current incoming = advance current incoming)
    (state : Network n Payload) (events : List (Event n Payload)) (node : Fin n) :
    finish step state events node = firstMaximum ((state node).toList ++ localInputs node events) := by
  have heq : step = advance := funext fun current => funext fun incoming =>
    implements current incoming
  subst step
  rw [finish_at_node, fold_choose]
  cases h : state node with
  | none =>
    simp only [Option.toList_none, List.nil_append]
    cases firstMaximum (localInputs node events) <;> rfl
  | some snapshot => rfl

theorem firstMaximum_none (snapshots : List (Snapshot Payload)) :
    firstMaximum snapshots = none ↔ snapshots = [] := by
  cases snapshots with
  | nil => simp [firstMaximum]
  | cons candidate rest =>
    cases h : firstMaximum rest <;> simp [firstMaximum, h, choose, advance]
    all_goals split <;> simp

/-- The returned snapshot has the maximum version, and `find?` confirms that
its exact value belongs to the earliest occurrence of that version. -/
theorem firstMaximum_spec (snapshots : List (Snapshot Payload)) (winner : Snapshot Payload)
    (h : firstMaximum snapshots = some winner) :
    (∀ snapshot ∈ snapshots, snapshot.version ≤ winner.version) ∧
      snapshots.find? (fun snapshot => snapshot.version == winner.version) = some winner := by
  induction snapshots generalizing winner with
  | nil => simp [firstMaximum] at h
  | cons candidate rest ih =>
    cases hrest : firstMaximum rest with
    | none =>
      have hempty := (firstMaximum_none rest).mp hrest
      subst rest
      simp [firstMaximum, choose, advance] at h
      subst winner
      simp
    | some later =>
      obtain ⟨bounded, first⟩ := ih later hrest
      by_cases hnew : candidate.version < later.version
      · simp [firstMaximum, hrest, choose, advance, hnew] at h
        subst winner
        constructor
        · intro snapshot hm
          rcases List.mem_cons.mp hm with rfl | hin
          · exact Nat.le_of_lt hnew
          · exact bounded _ hin
        · simpa [List.find?_cons, Nat.ne_of_lt hnew] using first
      · simp [firstMaximum, hrest, choose, advance, hnew] at h
        subst winner
        constructor
        · intro snapshot hm
          rcases List.mem_cons.mp hm with rfl | hin
          · exact Nat.le_refl _
          · exact Nat.le_trans (bounded _ hin) (Nat.le_of_not_lt hnew)
        · simp

end Flooding
