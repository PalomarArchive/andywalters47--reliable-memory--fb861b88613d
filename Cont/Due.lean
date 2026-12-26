module

public import Gacs.Paper.Control.Request

/-! The cost of the Grow timer up to its due value. Small file: no import of the stage. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control Gap15
noncomputable section

def dueCost (w : Counter growDelay) : ℕ := if w.val = 1 then 0 else if w.val = 0 then growDelay+1 else w.val

theorem dueCost_le (w : Counter growDelay) : dueCost w ≤ growDelay+1 := by
  have := w.isLt
  unfold dueCost
  split_ifs <;> omega

theorem dueCost_step (w : Counter growDelay) (h : w.val ≠ 1) :
    dueCost (waitStep true w).2 = 0 ∨ dueCost (waitStep true w).2 < dueCost w := by
  have big : 1 < growDelay := by decide
  have := w.isLt
  by_cases z : w.val = 0
  · right
    have e : (waitStep true w).2 = loaded growDelay := by simp [waitStep,z]
    have l : dueCost (loaded growDelay) = growDelay := by
      have v : (loaded growDelay).val = growDelay := rfl
      unfold dueCost
      rw [v,ite_eq_right big.ne',ite_eq_right (by omega)]
    have r : dueCost w = growDelay+1 := by
      unfold dueCost
      rw [ite_eq_right h,ite_eq_left z]
    rw [e,l,r]
    exact Nat.lt_succ_self _
  · by_cases two : w.val = 2
    · left
      simp [waitStep,two,dueCost]
    · right
      simp only [waitStep,Bool.not_true,Bool.false_or,z,h,decide_false,Bool.false_eq_true,ite_false,dueCost]
      split_ifs <;> omega

end
end Gacs.Paper.SteadyBirth
