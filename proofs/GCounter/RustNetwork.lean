import GCounter.Local
import GCounter.Network

open Aeneas Aeneas.Std

namespace GCounter

def rustReplay (current : U32) : List U32 → Result U32
  | [] => .ok current
  | offered :: rest => do
      let next ← Generated.transition.merge_word current offered
      rustReplay next rest

theorem rust_replay_correct (current : U32) (inputs : List U32) :
    ∃ final, rustReplay current inputs = .ok final ∧
      final.val = replay current.val (inputs.map (·.val)) := by
  induction inputs generalizing current with
  | nil => exact ⟨current, rfl, rfl⟩
  | cons offered rest ih =>
      obtain ⟨final, ran, value⟩ := ih (choose current offered)
      refine ⟨final, ?_, ?_⟩
      · simp [rustReplay, rust_merge_word_correct, bind_ok, ran]
      · simpa only [List.map_cons, replay, choose_value] using value

theorem rust_convergence_after_final_delivery (current limit : U32) (inputs : List U32)
    (seed : current.val ≤ limit.val) (authentic : ∀ x ∈ inputs.map (·.val), x ≤ limit.val)
    (covered : current.val = limit.val ∨ limit.val ∈ inputs.map (·.val)) :
    ∃ final, rustReplay current inputs = .ok final ∧ final.val = limit.val := by
  obtain ⟨final, ran, value⟩ := rust_replay_correct current inputs
  exact ⟨final, ran, value.trans (convergence_after_final_delivery seed authentic covered)⟩

theorem rust_replicas_agree_after_final_delivery (limit : U32) (start : Fin n → U32)
    (inputs : Fin n → List U32)
    (seed : ∀ node, (start node).val ≤ limit.val)
    (authentic : ∀ node, ∀ x ∈ (inputs node).map (·.val), x ≤ limit.val)
    (covered : ∀ node, (start node).val = limit.val ∨ limit.val ∈ (inputs node).map (·.val)) :
    ∀ node, ∃ final, rustReplay (start node) (inputs node) = .ok final ∧ final.val = limit.val := by
  intro node
  exact rust_convergence_after_final_delivery _ _ _ (seed node) (authentic node) (covered node)

end GCounter
