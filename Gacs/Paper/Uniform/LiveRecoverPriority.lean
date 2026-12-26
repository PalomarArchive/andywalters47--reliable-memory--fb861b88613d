module

public import Gacs.Paper.Uniform.LiveRecoverResidual

/-! §19.1. Trials execute in reverse order so the last successful update has the least error count. All original syndromes and the unchanged received word survive every update. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Tree
open Gacs.Strong (Word)
open Twelve RS Parity
variable {d n t k m i j : ℕ}
set_option synthInstance.maxSize 1024

namespace Tape
variable {x : Trace} {y : Fin n → Wire.Row d} {r : ℕ} {rs : List ℕ}

def attempt (r : ℕ) :=
  join (.localOp proposed (guess r))
    (.join (challenge 8) (.localOp contender pick))

def Invariant (d n : ℕ) (x : Trace) (t : ℕ) (y : Fin n → Wire.Row d) (rs : List ℕ) :=
  Status d n x t y ∧ slot d n x t contender = Wire.first 4 y (Wire.measurements 4 y) rs

theorem preserves (p : Executes d n x t (attempt r)) (a : Status d n x t y) :
    Status d n x (atEnd d n t (attempt r)) y := by
  refine ⟨(p.frozen memReceived ⟨(by decide : received ≠ proposed),challengeOff memReceived (by decide),
    (by decide : received ≠ contender)⟩).trans
    a.1,fun i j h => ?_⟩
  have diff : moment j ≠ proposed ∧ moment j ≠ passed ∧ moment j ≠ contender := by
    have v : 99 ≤ (moment j).val := Nat.le_add_right _ _
    have lo : proposed.val < 99 ∧ passed.val < 99 ∧ contender.val < 99 := by decide
    exact ⟨fun e => (not_lt.mpr v) (e.symm ▸ lo.1),fun e => (not_lt.mpr v) (e.symm ▸ lo.2.1),
      fun e => (not_lt.mpr v) (e.symm ▸ lo.2.2)⟩
  exact (congrFun (p.frozen (savedMoment j)
    ⟨diff.1,challengeOff (savedMoment j) diff.2.1,diff.2.2⟩) i).trans (a.2 i j h)

theorem update (p : Executes d n x t (attempt r)) (h : r ≤ 4) (a : Invariant d n x t y rs) :
    Invariant d n x (atEnd d n t (attempt r)) y (r::rs) := by
  refine ⟨preserves p a.1,?_⟩
  obtain ⟨trial,rest⟩ := p.both
  obtain ⟨check,select⟩ := rest.both
  have values : slot d n x (atEnd d n t (.localOp proposed (guess r))) proposed =
      Wire.trial r (Wire.measurements 4 y) y := by
    funext i
    exact (trial.applied (by have := (guessBill h).2;omega) i).trans
      ((a.1.2 i).guess_eq h (congrFun a.1.1 i))
  have same := (check.frozen memProposed (challengeOff memProposed (by decide))).trans values
  have prev := (check.frozen memContender (challengeOff memContender (by decide))).trans
    ((trial.frozen memContender (by exact (by decide : contender ≠ proposed))).trans a.2)
  rw [attempt,afterJoin,afterJoin]
  funext i
  exact (select.applied (by have := pickBill.2;omega) i).trans
    (chosen (rs:=rs) (tested check values i) (congrFun same i) (congrFun prev i))

def compete : List ℕ → Tape
  | [] => .localOp contender (.leaf received)
  | r::rs => .join (compete rs) (attempt r)

theorem compete_eq (p : Executes d n x t (compete rs)) (a : Status d n x t y)
    (small : ∀ r ∈ rs, r ≤ 4) : Invariant d n x (atEnd d n t (compete rs)) y rs := by
  induction rs with
  | nil =>
    rw [compete] at *
    refine ⟨⟨(p.frozen memReceived (by exact (by decide : received ≠ contender))).trans a.1,
      fun i j h => ?_⟩,?_⟩
    · have diff : moment j ≠ contender := by
        intro e
        have q : 99+j%8=98 := congrArg Subtype.val e;omega
      exact (congrFun (p.frozen (savedMoment j) diff) i).trans (a.2 i j h)
    funext i
    exact (p.applied (by decide) i).trans (congrFun a.1 i)
  | cons r rs ih =>
    rw [compete,afterJoin]
    exact update p.both.2 (small _ List.mem_cons_self)
      (ih p.both.1 (fun j e => small j (List.mem_cons_of_mem _ e)))

end Tape

end Gacs.Paper.Uniform.Live.Recover.Tree

