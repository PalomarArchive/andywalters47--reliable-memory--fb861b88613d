module

public import Gacs.Paper.Time19.EarlyHitGoal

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

theorem funded (e : j.Task) (init : j.startBirth) (room : 400000000 ≤ j.s.plan.R) :
    3*j.s.high ≤ e.u := by
  by_contra! early
  have small : e.u ≤ 300000000002*j.s.high :=
    early.le.trans (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  have hit (i : ℕ) (on : i < j.s.Q) :
      ∃ x t, hitAt j.s j.L j.h e.x e.a false x t ∧
      100*|x-Nineteen.place j.s e.x i| ≤ 9*(j.s.next.B:ℤ) := by
    by_contra fail
    apply j.early_stamp init room e.before.1.2.2 on _ small
    intro x near t time _ bad
    have lo := (Twenty.first j.r j.h e.event).1
    have hi := e.event.2.2.1.1.le.trans e.event.2.2.2
    have recent : e.u < t + 56000001*j.s.high := early.trans_le
      ((mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 56000001) zero_le).trans le_add_self)
    exact fail ⟨x,t,⟨Nineteen.test_interior on near,gate_inside room lo hi le_rfl le_self_add
      le_rfl le_self_add recent time,bad⟩,near⟩
  have sz := spare j.s room
  obtain ⟨x,t,left,l⟩ := hit 0 (by omega)
  obtain ⟨y,q,right,r⟩ := hit (j.s.Q-1) (by omega)
  have close := (Twenty.grouped (s:=j.s) j.r j.h e.openAt left right (by
    have hi := Ten.in_I.mp left.1
    have lo := Ten.in_I.mp right.1
    simp only [Bool.false_eq_true, ite_false] at lo hi
    rw [abs_lt]
    omega)).1
  have big : 500*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have pos : 0 < (j.s.B:ℤ) := by exact_mod_cast (limits j.s).2.1
  unfold Nineteen.place at l r
  rw [(limits j.s).1,Nat.cast_mul,abs_eq_max_neg] at l r
  rw [Nat.cast_sub (by omega : 1 ≤ j.s.Q),Nat.cast_one,sub_mul,one_mul] at r
  rw [Nat.cast_zero,zero_mul] at l
  rw [abs_lt] at close
  omega

theorem splitLong (s : Level) : 6*s.high ≤ Fifteen.splitT Fifteen.paidIsland s.high := by
  rw [Fifteen.splitT,tau,←mul_assoc,show Fifteen.splitN Fifteen.paidIsland = 19668 by decide,
    show p₂ = 2838 by rfl]
  exact mul_le_mul_of_nonneg_right (by norm_num) zero_le

end
end Gacs.Paper.Frontier.Time19
