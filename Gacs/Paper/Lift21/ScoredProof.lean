module

public import Gacs.Paper.Lift21.Scored

/-! The iterated score uses the original physical horizon. Its doubled ceiling stays inside the same logarithmic allowance. -/

@[expose] public section

namespace Gacs.Paper.Lift21
open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

theorem priced : PriceGoal := by
  intro N L f n c hc pos weak cap
  have hr : (10:ℝ) ≤ f.R := by exact_mod_cast (le_trans (by decide : 10 ≤ 23) f.large)
  have hd : 17 * Real.log f.R ≤ rate c f + 1 := by linarith [(rate_bounds c f hc).2.2]
  have size : (5/4:ℝ)^(gains L).card ≤ 10 * (f.R:ℝ)^((n+1)+1) :=
    (expansion L pos weak).trans (by unfold Q at cap; exact_mod_cast cap)
  apply Nat.le_floor
  have e := Real.log_le_log (by positivity) size
  rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity),Real.log_pow] at e
  push_cast at e ⊢
  have a : (1:ℝ)/5 ≤ Real.log (5/4) := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (5:ℝ)/4)]
  have b := Real.log_le_log (by norm_num) hr
  have l := Real.log_nonneg (show 1 ≤ (f.R:ℝ) by linarith)
  linarith [mul_le_mul_of_nonneg_left a (show 0 ≤ ((gains L).card:ℝ) by positivity),
    mul_le_mul_of_nonneg_right hd (show 0 ≤ (n:ℝ)+1+1 by positivity),
    mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) l]

theorem scored : ScoreGoal := by
  intro b c m u n x F w H p a e o
  let N := rounds b.plan n
  let T (i : Fin (N+1)) := {z : Visit // a.tag w i.val z ∧ z.date ≤ openAt b.plan n i.val}
  obtain ⟨z,v,h⟩ := a.initial w o (seeded m u n x e)
  let first : T 0 := ⟨z,v,h⟩
  have step (i : Fin N) (q : T i.castSucc) :
      ∃ y : T i.succ, scoredStep m u n x F w a.score p i q.val y.val := by
    obtain ⟨r,d⟩ := fits_time u n F w (i := i) q.property.2
    obtain ⟨z',tag,_,k⟩ := a.forward w o i q.val q.property.1 d
    exact ⟨⟨z',tag,k.1.trans r⟩,k⟩
  choose next ok using step
  let path := Fin.induction (motive := T) first next
  let L (i : Fin (N+1)) := a.score w i.val (path i).val
  have moves (i : Fin N) :
      scoredStep m u n x F w a.score p i (path i.castSucc).val (path i.succ).val := by
    unfold path
    rw [Fin.induction_succ]
    exact ok i _
  refine ⟨L,fun i => a.pos w o _ _ (path i).property.1,fun i =>
    (moves i).2.1,a.cap w o _ _ (path (Fin.last N)).property.1,?_⟩
  intro i
  exact (moves i).2.2.imp_right (paid_read n m u x p o e)

end
end Gacs.Paper.Lift21

