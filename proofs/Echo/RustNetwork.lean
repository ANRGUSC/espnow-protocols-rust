import Echo.Delivery
import Echo.RustTrace

open Aeneas Aeneas.Std

namespace Echo

structure RustEvent where
  node : U8
  input : RustInput

def RustEvent.model (event : RustEvent) : Causal.Event :=
  ⟨event.node.val, event.input.model⟩

structure RustLog where
  neighbors : Node → List Node
  events : List RustEvent
  symmetric : ∀ {a b}, b ∈ neighbors a → a ∈ neighbors b

def RustLog.model (log : RustLog) : Causal.Log :=
  ⟨log.neighbors, log.events.map RustEvent.model, log.symmetric⟩

def rustInbox (events : List RustEvent) (node : Node) : List RustInput :=
  events.filterMap fun event => if event.node.val = node then some event.input else none

theorem rust_inbox_correct (events : List RustEvent) (node : Node) :
    (rustInbox events node).map RustInput.model = Causal.inbox (events.map RustEvent.model) node := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
    simp only [rustInbox, Causal.inbox, List.map_cons, List.filterMap_cons, RustEvent.model] at ih ⊢
    by_cases here : event.node.val = node <;> simp [here, ih]

def RustLog.snapshot (log : RustLog) (time : Nat) (id : U8) : Result (State × List Action) :=
  rustReplay {id := id.val, neighbors := log.neighbors id.val} id
    (rustInbox (log.events.take time) id.val)

theorem rust_snapshot_correct (log : RustLog) (time : Nat) (id : U8) :
    log.snapshot time id =
      .ok (Trace.perform {id := id.val, neighbors := log.neighbors id.val}
        (Causal.inbox (log.model.events.take time) id.val)) := by
  unfold RustLog.snapshot
  rw [rust_replay_correct _ _ _ (by rfl), rust_inbox_correct]
  simp [RustLog.model]

/-- Each delivery refers to an earlier Rust-linked send with the same sender,
recipient and bytes. Multiple deliveries can refer to one send. -/
def RustLog.Authentic (log : RustLog) : Prop :=
  ∀ {time node peer bytes}, log.events[time]? = some ⟨node, .receive peer bytes⟩ →
    ∃ earlier input before priorActions after actions,
      earlier < time ∧ log.events[earlier]? = some ⟨peer, input⟩ ∧
      log.snapshot earlier peer = .ok (before, priorActions) ∧
      rustStep before peer input = .ok (after, actions) ∧
      .send node.val (frameOf bytes) ∈ actions

theorem rust_authentic_refines (log : RustLog) (authentic : log.Authentic) : log.model.Authentic := by
  intro time node peer bytes atTime
  change (log.events.map RustEvent.model)[time]? = _ at atTime
  rw [List.getElem?_map] at atTime
  cases recorded : log.events[time]? with
  | none => simp [recorded] at atTime
  | some event =>
    rcases event with ⟨receiver, input⟩
    cases input with
    | timer token => simp [recorded, RustEvent.model, RustInput.model] at atTime
    | receive sender frame =>
      simp [recorded, RustEvent.model, RustInput.model] at atTime
      obtain ⟨rfl, rfl, rfl⟩ := atTime
      obtain ⟨earlier, input, before, priorActions, after, actions, order, earlierEvent,
        prior, step, sent⟩ := authentic recorded
      rw [rust_snapshot_correct] at prior
      injection prior with pair
      have beforeState : Causal.snapshot log.model earlier sender.val = before :=
        congrArg Prod.fst pair
      have id : sender.val = before.id := by
        rw [← beforeState, Causal.snapshot_id]
      rw [rust_step_correct before sender input id] at step
      injection step with pair
      have effects : (Trace.step before input.model).2 = actions := congrArg Prod.snd pair
      refine ⟨earlier, input.model, order, ?_, ?_⟩
      · change (log.events.map RustEvent.model)[earlier]? = _
        simp [earlierEvent, RustEvent.model]
      · rwa [beforeState, effects]

noncomputable def RustLog.run (log : RustLog) : Network.Run Node :=
  Causal.summary log.model (Execution.reply log.model)

theorem rust_log_valid (log : RustLog) (authentic : log.Authentic) : log.run.Valid where
  symmetric := log.symmetric
  join_in_prefix := fun joined => (Causal.join_time_first log.model _ joined).1
  root_parent := Causal.root_parent log.model
  joined_parent := Causal.joined_nonroot_parent log.model
  parent_cause := Causal.parent_cause log.model (rust_authentic_refines log authentic)
  complete_iff := Execution.complete_iff log.model
  echo_cause := Execution.echo_cause log.model (rust_authentic_refines log authentic)
  reject_cause := Execution.reject_cause log.model (rust_authentic_refines log authentic)
    (Causal.root_parent log.model)

theorem rust_network_parent_acyclic (log : RustLog) (authentic : log.Authentic) (node : Node) :
    ¬ Network.Ancestor log.run node node :=
  Network.parent_acyclic (rust_log_valid log authentic) node

theorem rust_network_joined_has_root (log : RustLog) (authentic : log.Authentic)
    {node : Node} (joined : log.run.joined node) :
    node = log.run.root ∨ Network.Ancestor log.run node log.run.root :=
  Network.joined_has_root (rust_log_valid log authentic) joined

theorem rust_network_recorded_child (log : RustLog) (authentic : log.Authentic)
    {node child : Node} (recorded : log.run.reply node child = some .echo) :
    log.run.complete child ∧ log.run.parent child = some node :=
  Network.recorded_child_sound (rust_log_valid log authentic) recorded

theorem rust_network_child_set_sound (log : RustLog) (authentic : log.Authentic)
    {node child : Node} (recorded : child ∈ (Causal.final log.model node).children) :
    log.run.complete child ∧ log.run.parent child = some node :=
  rust_network_recorded_child log authentic
    ((Execution.final_child_iff log.model node child).mp recorded)

theorem rust_network_root_completion_sound (log : RustLog) (authentic : log.Authentic)
    (rootComplete : log.run.complete log.run.root) {node : Node}
    (reachable : Network.Reachable log.run.edge log.run.root node) :
    log.run.joined node ∧ log.run.complete node :=
  Network.root_completion_sound (rust_log_valid log authentic) rootComplete reachable

theorem rust_network_report_sound (log : RustLog) (authentic : log.Authentic)
    {time : Nat} {id : U8} {input : RustInput} {before after : State} {prior actions : List Action}
    (recorded : log.events[time]? = some ⟨id, input⟩)
    (snapshot : log.snapshot time id = .ok (before, prior))
    (step : rustStep before id input = .ok (after, actions)) (reported : .report ∈ actions)
    {node : Node} (reachable : Network.Reachable log.run.edge log.run.root node) :
    id.val = log.run.root ∧ log.run.joined node ∧ log.run.complete node := by
  have modelEvent : log.model.events[time]? = some ⟨id.val, input.model⟩ := by
    change (log.events.map RustEvent.model)[time]? = _
    simp [recorded, RustEvent.model]
  have bound : time < log.model.events.length := by
    by_cases inLog : time < log.model.events.length
    · exact inLog
    · simp [List.getElem?_eq_none (Nat.le_of_not_gt inLog)] at modelEvent
  rw [rust_snapshot_correct] at snapshot
  injection snapshot with pair
  have beforeState : Causal.snapshot log.model time id.val = before := congrArg Prod.fst pair
  have sameId : id.val = before.id := by rw [← beforeState, Causal.snapshot_id]
  rw [rust_step_correct before id input sameId] at step
  injection step with pair
  have effects : (Trace.step before input.model).2 = actions := congrArg Prod.snd pair
  have modelReport : Action.report ∈ (Trace.step (Causal.snapshot log.model time id.val) input.model).2 := by
    rwa [beforeState, effects]
  obtain ⟨root, complete⟩ := Execution.observed_report_is_root log.model bound modelEvent modelReport
  exact ⟨root, rust_network_root_completion_sound log authentic complete reachable⟩

theorem rust_network_delivery_completes (log : RustLog) (authentic : log.Authentic)
    (delivery : Network.DeliveryClosed log.run) {node : Node}
    (reachable : Network.Reachable log.run.edge log.run.root node) :
    log.run.joined node ∧ log.run.complete node :=
  Network.delivery_closed_completes_component (rust_log_valid log authentic) delivery reachable

theorem rust_network_serviced_completes (log : RustLog) (authentic : log.Authentic)
    (serviced : Delivery.Serviced log.model) {node : Node}
    (reachable : Network.Reachable log.run.edge log.run.root node) :
    log.run.joined node ∧ log.run.complete node :=
  rust_network_delivery_completes log authentic
    (Delivery.serviced_delivery_closed log.model (rust_authentic_refines log authentic) serviced)
    reachable

end Echo
