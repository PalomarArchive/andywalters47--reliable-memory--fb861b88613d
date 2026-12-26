module

public import Gacs.Paper.Time19.StampGoal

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

open Stage.WindowCost Stage.WindowCost.LiveWindow FinishSpan
variable {b d y : Time} {n i k : ℕ}

theorem spare (s : Level) (room : 400000000 ≤ s.plan.R) :
    160000000000000000 ≤ s.Q :=
  (Nat.pow_le_pow_left room 2).trans
    (Nat.pow_le_pow_right (show 1 ≤ s.plan.R by omega) (show 2 ≤ s.n+2 by omega))

def shiftBack (s : Level) := 60000000*s.high

theorem twoDates (room : 400000000 ≤ j.s.plan.R)
    (guard : Twenty.guarded j.r j.h o a false) (l : a ≤ v)
    (gap : v+shiftBack j.s = w) (last : w ≤ a+2*j.s.next.high) :
    Nineteen.reserve j.s j.L j.h o v ∨ Nineteen.reserve j.s j.L j.h o w := by
  by_cases clear : Nineteen.reserve j.s j.L j.h o v
  · exact .inl clear
  unfold Nineteen.reserve at clear
  push Not at clear
  obtain ⟨r,low,high,y,site,hit⟩ := clear
  have order := (le_self_add.trans gap.le : v ≤ w)
  have wet : smudge j.s j.L j.h o a r :=
    ⟨y,site,gate_inside room l (order.trans last) le_rfl le_self_add le_rfl le_self_add low high,hit⟩
  right
  rintro q left _right ⟨z,atZ,bad⟩
  have wet' : smudge j.s j.L j.h o a q :=
    ⟨z,atZ,gate_inside room (l.trans order) last le_rfl le_self_add le_rfl le_self_add left _right,bad⟩
  have short := (abs_lt.mp (Twenty.brief j.r j.h guard wet' wet)).2
  have good := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  unfold shiftBack at gap
  rw [← NNReal.coe_le_coe] at high
  rw [← NNReal.coe_lt_coe] at left good
  have realGap := congrArg NNReal.toReal gap
  simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_zero] at realGap left high good
  linarith only [short,realGap,left,high,good]

theorem highWindow (s : Level) (room : 400000000 ≤ s.plan.R) :
    s.next.high + 900070000000*s.high ≤ s.next.low + (WindowCost.allowance s:Time)*s.high := by
  obtain ⟨cost,limit,slack⟩ := sizes s room
  have q := spare s room
  have rate : 71*hiFactor s.plan.R s.n + 900070000000000000 ≤ 1000000*WindowCost.allowance s := by
    unfold WindowCost.allowance
    omega
  have budget := Nat.mul_le_mul_right (Eleven.upper s.plan.R s.n) rate
  rw [Nat.add_mul,mul_assoc,mul_assoc,mul_comm (hiFactor _ _) _] at budget
  change 71*Eleven.upper s.plan.R (s.n+1)+900070000000000000*Eleven.upper s.plan.R s.n ≤
      1000000*(WindowCost.allowance s*Eleven.upper s.plan.R s.n) at budget
  have close := s.plan.tight (s.n+1)
  have bound : Eleven.upper s.plan.R (s.n+1) + 900070000000*upper s.plan.R s.n ≤
      Eleven.lower s.plan.R (s.n+1) + WindowCost.allowance s*upper s.plan.R s.n := by omega
  unfold Level.high Level.low Level.next
  exact_mod_cast bound

end
end Gacs.Paper.Frontier.Time19
