module

public import Gacs.Paper.S14.Direction

/-! A bound on predecessor chains of the corrected
Freeze. Charge both persistent marks during the coolTime
delay and horizontal moves, allowing an initial zero
counter. Use with D15.1 tests for actual paths. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)

def elapsedClear (w : Counter coolTime) :=
  if w.val = 0 then 1 else coolTime+2-w.val

def coldRank (z : Pin) (w : Counter coolTime) :=
  (height z - 1)*(coolTime+2) + elapsedClear w

/-- One additional unit per distance level is
reserved for the horizontal link. The maximum cost
of a nonzero mark is reach·(coolTime+2)−1. -/
theorem rank_range (z : Pin) (w : Counter coolTime) :
    0 < coldRank z w ∧ coldRank z w < reach*(coolTime+2) := by
  have p := w.isLt
  have l := z.property
  rw [Set.mem_Icc] at l
  unfold coldRank elapsedClear height
  simp only [reach,delta,coolTime] at p l ⊢
  split <;> omega

/-- A surviving silent mark came from the same
cell with the same value and a smaller cost. -/
theorem silent_cost (z : Pin) (w : Counter coolTime)
    (h : (thaw none z w).1.val ≠ 0) :
    (thaw none z w).1 = z ∧ coldRank z w < coldRank z (thaw none z w).2 := by
  have f : w.val ≠ 1 := by
    intro e
    simp [thaw,fires,e,blank] at h
  simp only [thaw,fires,ite_eq_right f,true_and,coldRank,elapsedClear]
  apply Nat.add_lt_add_left
  have b := w.isLt
  simp only [waitStep,Bool.not_true,Bool.false_or,decide_eq_true_eq,loaded]
  by_cases a : w.val = 0
  · simp only [ite_eq_left a]; norm_num [coolTime]
  · simp only [ite_eq_right a,ite_eq_right f,ite_eq_right (show w.val - 1 ≠ 0 by omega)]
    norm_num [coolTime] at b ⊢; omega

/-- Each step away from a nonzero sibling mark
requires enough extra cost for a vertical predecessor
and a horizontal link, regardless of timer phase. -/
theorem copy_cost (x y : Pin) (v w : Counter coolTime) (d : x.val ≠ 0)
    (h : height y = height x + 1) : coldRank x v + 2 ≤ coldRank y w := by
  have p : 0 < height x := by unfold height; omega
  have a := v.isLt
  have b := w.isLt
  unfold coldRank elapsedClear
  rw [h]
  simp only [coolTime] at a b ⊢
  split_ifs <;> omega

/-- Every surviving nonzero pointer after a
correct Freeze is born at an exposure or has a
predecessor of lower cost. Sibling transfer also
strictly lowers the remaining horizontal distance
when tracing backward. -/
theorem first_source {s : Level} (u : Input (Cell s))
    (w : Counter coolTime) (v : Bool → Counter coolTime)
    (h : (signedFreeze u w).1.val ≠ 0) :
    let b := signedFreeze u w
    (∃ j, exposed u j) ∨
    (u.center.frozen.val ≠ 0 ∧ b.1 = u.center.frozen ∧
      coldRank u.center.frozen w < coldRank b.1 b.2) ∨
    (∃ j, paired u j ∧ (u.side j).frozen.val ≠ 0 ∧
      height b.1 = height (u.side j).frozen + 1 ∧
      coldRank (u.side j).frozen (v j) + 2 ≤ coldRank b.1 b.2) := by
  by_cases e : ∃ j, exposed u j
  · exact Or.inl e
  rcases signed_source u w (fun j q => e ⟨j,q.1⟩) with k|⟨j,m,g,t,_⟩
  · rw [k] at h
    obtain ⟨p,b⟩ := silent_cost _ _ h
    rw [p] at h
    dsimp only
    rw [k]
    exact Or.inr (Or.inl ⟨h,p,p.symm ▸ b⟩)
  · exact Or.inr (Or.inr ⟨j,m,g,t,copy_cost _ _ _ _ g t⟩)

end
end Gacs.Paper.Fourteen
