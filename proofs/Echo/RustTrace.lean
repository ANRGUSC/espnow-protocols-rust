import Echo.Local
import Echo.Trace

open Aeneas Aeneas.Std

namespace Echo

inductive RustInput where
  | receive (peer : U8) (bytes : Slice U8)
  | timer (token : U8)

def RustInput.model : RustInput → Trace.Input
  | .receive peer bytes => .receive peer.val (frameOf bytes)
  | .timer token => .timer token.val

def rustStep (s : State) (id : U8) : RustInput → Result (State × List Action)
  | .receive peer bytes => rustReception s id peer bytes
  | .timer token => do
    let start ← Generated.core_1.starts id s.joined token
    pure (if start then join s none else (s, []))

theorem rust_step_correct (s : State) (id : U8) (input : RustInput) (id_eq : id.val = s.id) :
    rustStep s id input = .ok (Trace.step s input.model) := by
  cases input with
  | receive peer bytes => exact rust_reception_step_correct s id peer bytes id_eq
  | timer token =>
    simp [rustStep, RustInput.model, Trace.step, timer, rust_starts_correct, id_eq,
      Bind.bind, Pure.pure]

def rustReplay (s : State) (id : U8) : List RustInput → Result (State × List Action)
  | [] => .ok (s, [])
  | input :: rest => do
    let (next, actions) ← rustStep s id input
    let (final, suffix) ← rustReplay next id rest
    pure (final, actions ++ suffix)

theorem rust_replay_correct (s : State) (id : U8) (inputs : List RustInput) (id_eq : id.val = s.id) :
    rustReplay s id inputs = .ok (Trace.perform s (inputs.map RustInput.model)) := by
  induction inputs generalizing s with
  | nil => rfl
  | cons input rest ih =>
    have next_id : id.val = (Trace.step s input.model).1.id := by
      rw [Trace.step_id, id_eq]
    simp [rustReplay, rust_step_correct s id input id_eq,
      ih (Trace.step s input.model).1 next_id, Trace.perform, Bind.bind, Pure.pure]

theorem rust_replay_terminal_at_most_once (s : State) (id : U8) (inputs : List RustInput)
    (id_eq : id.val = s.id) :
    ∃ final actions, rustReplay s id inputs = .ok (final, actions) ∧
      (actions.filter Trace.terminal).length ≤ 1 := by
  exact ⟨_, _, rust_replay_correct s id inputs id_eq,
    Trace.trace_terminal_at_most_once s (inputs.map RustInput.model)⟩

theorem rust_replay_joined_parent (s : State) (id : U8) (inputs : List RustInput)
    (id_eq : id.val = s.id) (joined : s.joined = true) :
    ∃ final actions, rustReplay s id inputs = .ok (final, actions) ∧
      final.joined = true ∧ final.parent = s.parent := by
  exact ⟨_, _, rust_replay_correct s id inputs id_eq,
    Trace.trace_joined_parent s (inputs.map RustInput.model) joined⟩

end Echo
