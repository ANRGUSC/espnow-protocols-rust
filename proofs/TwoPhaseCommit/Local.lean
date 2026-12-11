import TwoPhaseCommit.Generated.Funs
import TwoPhaseCommit.Spec

open Aeneas Aeneas.Std

namespace TwoPhaseCommit

open Generated.transition

set_option maxHeartbeats 2000000

abbrev RustState := Generated.transition.State

def stateOf (s : RustState) : TwoPhaseCommit.State :=
  ⟨s.started, s.p, s.q, s.r, s.decision⟩

def rustState (s : TwoPhaseCommit.State) : RustState :=
  ⟨s.started, s.p, s.q, s.r, s.decision⟩

@[simp] theorem state_roundtrip (s : TwoPhaseCommit.State) : stateOf (rustState s) = s := by
  cases s
  rfl

theorem rust_fresh_correct :
    Generated.transition.State.fresh = .ok (rustState TwoPhaseCommit.fresh) := rfl

private def planOf : Generated.transition.Plan → TwoPhaseCommit.Plan
  | .Idle => .idle
  | .Prepare => .prepare
  | .Vote yes => .vote yes
  | .Decide yes => .decide yes
  | .Report yes => .report yes

def observe (result : Result (RustState × Generated.transition.Plan)) :
    Result (TwoPhaseCommit.State × TwoPhaseCommit.Plan) := do
  let out ← result
  pure (stateOf out.1, planOf out.2)

@[simp] private theorem observe_ok (s : RustState) (plan : Generated.transition.Plan) :
    observe (.ok (s, plan)) = .ok (stateOf s, planOf plan) := by
  simp [observe, Pure.pure]

private def packFrame : TwoPhaseCommit.Frame → Generated.transition.Frame
  | .prepare => .Prepare
  | .vote yes => .Vote yes
  | .decision yes => .Decision yes

private def frameOf : Generated.transition.Frame → TwoPhaseCommit.Frame
  | .Prepare => .prepare
  | .Vote yes => .vote yes
  | .Decision yes => .decision yes

@[simp] private theorem frame_roundtrip : frameOf ∘ packFrame = id := by
  funext f
  cases f <;> rfl

def bytesOf (bytes : Slice U8) : List Nat := bytes.val.map (·.val)

attribute [local simp] COORDINATOR P Q R START PREPARE VOTE DECISION
attribute [local simp] Slice.index_usize UScalar.lt_equiv UScalar.eq_equiv

theorem rust_decode_correct (bytes : Slice U8) :
    Generated.transition.decode bytes =
      .ok ((TwoPhaseCommit.decode (bytesOf bytes)).map packFrame) := by
  unfold bytesOf
  generalize h : bytes.val = raw
  rcases raw with _ | ⟨tag, _ | ⟨value, _ | ⟨extra, tail⟩⟩⟩
  all_goals simp [Generated.transition.decode, h, bind_ok, TwoPhaseCommit.decode]
  all_goals try omega
  all_goals
    by_cases v0 : value.val = 0
    · by_cases t1 : tag.val = 1
      · simp_all [packFrame]
      · by_cases t2 : tag.val = 2
        · simp_all [packFrame]
        · by_cases t3 : tag.val = 3 <;> simp_all [packFrame]
    · by_cases v1 : value.val = 1
      · by_cases t2 : tag.val = 2
        · simp_all [packFrame]
        · by_cases t3 : tag.val = 3 <;> simp_all [packFrame]
      · have large : 1 < value.val := by omega
        have tooLarge : ¬ value.val ≤ 1 := by omega
        simp [v0, large, tooLarge]

theorem rust_finish_correct (s : RustState) :
    observe (Generated.transition.finish s) = .ok (TwoPhaseCommit.finish (stateOf s)) := by
  first
  | rcases s with ⟨started, p, q, r, decision⟩
    rcases p with _ | (_ | _) <;> rcases q with _ | (_ | _) <;> rcases r with _ | (_ | _) <;>
      simp [Generated.transition.finish, TwoPhaseCommit.finish, stateOf, planOf]
    done
  | fail "Rust commit rule differs from the Lean specification"

theorem rust_record_vote_correct (s : RustState) (sender : U8) (yes : Bool) :
    observe (Generated.transition.record_vote s sender yes) =
      .ok (recordVote (stateOf s) sender.val yes) := by
  cases started : s.started <;> cases decided : s.decision <;>
    simp [Generated.transition.record_vote, recordVote, started, decided, stateOf, planOf,
      core.option.Option.is_none, core.option.Option.is_some]
  by_cases hp : sender.val = 80
  · cases slot : s.p <;>
      simp [hp, slot, rust_finish_correct, stateOf, planOf, started, decided]
  · by_cases hq : sender.val = 81
    · cases slot : s.q <;>
        simp [hq, slot, rust_finish_correct, stateOf, planOf, started, decided]
    · by_cases hr : sender.val = 82
      · cases slot : s.r <;>
          simp [hr, slot, rust_finish_correct, stateOf, planOf, started, decided]
      · simp [hp, hq, hr, stateOf, planOf, started, decided]

theorem rust_receive_correct (id : U8) (willing : Bool) (s : RustState) (sender : U8)
    (frame : Option Generated.transition.Frame) :
    observe (Generated.transition.receive id willing s sender frame) =
      .ok (TwoPhaseCommit.receive id.val willing (stateOf s) sender.val (frame.map frameOf)) := by
  by_cases isCoordinator : id.val = 67
  · rcases frame with _ | (_ | yes | yes) <;>
      simp [Generated.transition.receive, TwoPhaseCommit.receive, isCoordinator, participant, frameOf, planOf,
        rust_record_vote_correct]
  · by_cases isP : id.val = 80 <;> by_cases isQ : id.val = 81 <;> by_cases isR : id.val = 82 <;>
      simp_all [Generated.transition.receive, participant, TwoPhaseCommit.receive]
    all_goals
      rcases frame with _ | (_ | yes | (_ | _)) <;>
        by_cases source : sender.val = 67 <;> cases started : s.started <;>
        cases decision : s.decision <;>
        simp [frameOf, planOf, stateOf, core.option.Option.is_none, *]
    all_goals cases willing <;> simp_all [stateOf, planOf]

theorem rust_frame_correct (id : U8) (willing : Bool) (s : RustState) (sender : U8)
    (bytes : Slice U8) :
    observe (Generated.transition.on_frame id willing s sender bytes) =
      .ok (onFrame id.val willing (stateOf s) sender.val (bytesOf bytes)) := by
  simp [Generated.transition.on_frame, rust_decode_correct, rust_receive_correct, onFrame]

theorem rust_timer_correct (id : U8) (s : RustState) (token : U8) :
    observe (Generated.transition.on_timer id s token) = .ok (onTimer id.val (stateOf s) token.val) := by
  by_cases h : id.val = 67 <;> by_cases tick : token.val = 0 <;> cases started : s.started <;>
    simp [Generated.transition.on_timer, onTimer, stateOf, planOf, *]

private def encoded (bytes : Aeneas.Std.Array U8 2#usize) : List Nat :=
  bytes.val.map fun byte : U8 => byte.val

theorem rust_prepare_frame_exact :
    (do let bytes ← Generated.transition.prepare_frame; pure (encoded bytes)) = .ok [1, 0] := by
  simp [Generated.transition.prepare_frame, encoded, Pure.pure, Array.make_val]

theorem rust_vote_frame_exact (yes : Bool) :
    (do let bytes ← Generated.transition.vote_frame yes; pure (encoded bytes)) =
      .ok [2, if yes then 1 else 0] := by
  cases yes <;> simp [Generated.transition.vote_frame, encoded, Pure.pure, Array.make_val]

theorem rust_decision_frame_exact (yes : Bool) :
    (do let bytes ← Generated.transition.decision_frame yes; pure (encoded bytes)) =
      .ok [3, if yes then 1 else 0] := by
  cases yes <;> simp [Generated.transition.decision_frame, encoded, Pure.pure, Array.make_val]

end TwoPhaseCommit
