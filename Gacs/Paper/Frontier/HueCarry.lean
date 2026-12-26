module

public import Gacs.Paper.Frontier.HueChain

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace FirstHue
open Control Stage
set_option maxHeartbeats 820000

/-- §21.12 on the original observation interval. All ordinary arm
descents are paid inside the guard. Only the colour of genuinely new
origins remains to be derived from lower machine control. -/
theorem carry : CarryGoal := by
  intro p δ r j big init quick ink y inside x t d near recent seen
  have bound : |x-r.x| ≤ 2*Lift21.big p.plan r.n := by
    change |x-y| < Lift21.big p.plan r.n at near
    unfold Lift21.inK at inside
    rw [abs_lt] at near
    rw [abs_le]
    omega
  have dist (k : ℤ) (h : 2 ≤ k) : |x-r.x| ≤ k*Lift21.big p.plan r.n :=
    bound.trans (mul_le_mul_of_nonneg_right h (by unfold Lift21.big; positivity))
  have date : byStart r t := recent.1
  obtain ⟨on,eq⟩ := (j.display.mp seen)
  obtain ⟨u,ut,born,_,_,same⟩ := episode r big init (dist 198 (by decide)) date on
  have early : u < ((188:ℕ):Time)*(16*j.s.low) := by
    have h : u < ((3000+1:ℕ):Time)*j.s.low :=
      ut.trans_lt (recent.1.trans_lt (cap _ _))
    rw [←mul_assoc]
    exact h.trans_le (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  have color := chase r big init quick ink (k:=188)
    (by norm_num; have := dist 66 (by decide);omega) (ut.trans date) early born
  subst d
  constructor
  · funext i
    have zero : i = 0 := Subsingleton.elim _ _
    rw [zero]
    exact (p.color j.n _).trans (same.trans color)
  change decide ((j.data x t).kind = .member) = false
  apply decide_eq_false
  intro h
  have g := (quiet r big init x (dist 2400 (by decide)) t date on
    (by change (j.data x t).kind.live; rw [h];decide)).1
  exact Kind.noConfusion (g.symm.trans h)

end FirstHue

end
end Gacs.Paper.Frontier
