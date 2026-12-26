module

public import Gacs.Paper.Time19.RepairGoal

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
  {lo hi t v w q r z a u : Time} {pivot : ℕ}

theorem beginAfter (e : j.Task) : e.u ≤ afterStorm e := le_self_add

theorem startBudget (e : j.Task) (room : 400000000 ≤ j.s.plan.R) :
    afterStorm e + (lead j.s:Time)*j.s.high ≤ e.u+j.s.next.low := by
  have width := spare j.s room
  have large : 400000000*j.s.Q ≤ hiFactor j.s.plan.R j.s.n :=
    (Nat.mul_le_mul_right _ room).trans
      ((Nat.le_add_left _ _).trans (period_factors j.s.plan.large j.s.n).2.ge)
  have sizes : 2*(61000000+lead j.s) ≤ hiFactor j.s.plan.R j.s.n := by
    unfold lead
    omega
  have bound : 2*(61000000+↑(lead j.s):Time)*j.s.high ≤ j.s.next.high := by
    have h := Nat.mul_le_mul_right (Eleven.upper j.s.plan.R j.s.n) sizes
    rw [mul_comm (hiFactor _ _)] at h
    change _ ≤ (Eleven.upper j.s.plan.R (j.s.n+1):Time)
    rw [Eleven.upper]
    unfold Level.high
    exact_mod_cast h
  have ratio := (limits j.s.next).2.2.2.2
  unfold afterStorm
  rw [add_assoc,←add_mul]
  apply add_le_add_right
  rw [mul_assoc] at bound
  rw [←NNReal.coe_le_coe] at bound ratio ⊢
  simp only [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_ofNat] at bound ratio ⊢
  linarith only [bound,ratio,NNReal.coe_nonneg j.s.next.low]

theorem ageBudget (e : j.Task) (room : 400000000 ≤ j.s.plan.R) :
    afterStorm e + 2*j.s.high < e.u+j.s.next.low := by
  have large : 2 < lead j.s := by unfold lead;omega
  have good := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  exact lt_of_lt_of_le (add_lt_add_right
    (mul_lt_mul_of_pos_right (by exact_mod_cast large) good) _) (startBudget e room)

theorem stormBound (g : Goal) {j : Stage (installed g) g.val} (e : j.Task)
    (early : EarlyHit g e) {y : Time} (hit : smudge j.s j.L j.h e.x e.a y) :
    y+60000000*j.s.high < afterStorm e := by
  obtain ⟨t,ut,ta,z,l,r,bad⟩ := early
  have room := room_of_width j.s (Assembly.receiver.room g)
  have scale : 6*j.s.high ≤ j.s.next.high :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (6:Time) ≤ 56000001) zero_le)
      (le_add_self.trans (anchor_room _ room))
  have au := (Twenty.first j.r j.h e.event).1
  have start := (au.trans_lt ut).trans_le (le_self_add : t ≤ t+2*j.s.next.high)
  have last : t ≤ e.a+3*j.s.next.high := ta.trans
    (add_le_add_right (scale.trans (le_mul_of_one_le_left' (by norm_num))) e.a)
  have storm : smudge j.s j.L j.h e.x e.a t :=
    ⟨z,insideNarrow room l r,⟨start,last⟩,bad⟩
  have close := (abs_lt.mp (Twenty.brief (s:=j.s) j.r j.h e.openAt hit storm)).2
  unfold afterStorm
  rw [←NNReal.coe_le_coe] at ta au
  rw [←NNReal.coe_lt_coe]
  simp only [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_ofNat] at ta ⊢
  linarith only [close,ta,au,NNReal.coe_nonneg j.s.high]

end
end Gacs.Paper.Frontier.Time19
