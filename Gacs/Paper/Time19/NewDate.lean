module

public import Gacs.Paper.Time19.OldDate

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

def settleDelay (s : Level) := 900060000004*s.high

theorem settledInTime (s : Level) (room : 400000000 ≤ s.plan.R) :
    settleDelay s ≤ (WindowCost.allowance s:Time)*s.high := by
  have q := spare s room
  have cost := (WindowCost.sizes s room).1
  have bound : 900060000004 ≤ WindowCost.allowance s := by
    unfold WindowCost.allowance
    omega
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound) zero_le

theorem lowDomain (h : LiveWindow j o lo b t (j.s.Q/2))
    (room : 400000000 ≤ j.s.plan.R)
    (date : w ∈ Set.Icc b t)
    (later : w+settleDelay j.s ≤ t)
    (all : ∀ u ∈ Set.Icc w t, ∀ i < j.s.Q, lowAt j o u i)
    (on : n < j.s.Q) (reset : atPitch j o w n = 0) :
    ∀ y ∈ Set.Icc w (w+settleDelay j.s), members j.r j.h o y ∧ lowRow j.r j.h o y := by
  have mem (y : Time) (l : w ≤ y) (r : y ≤ t) :=
    LiveWindow.regular (h.alive _ ⟨date.1.trans l,r⟩).1 (.inr (all y ⟨l,r⟩))
  have width := spare j.s room
  have c : j.s.Q / 2 < j.s.Q := by omega
  have m := mem _ le_rfl date.2
  have near := pitch_distance (s:=j.s) (n:=j.s.Q/2) m.2.1 on _ c (by omega) (by omega)
  intro y d
  have endAt := d.2.trans later
  refine ⟨mem y d.1 endAt,?_⟩
  have age := j.body_drift (h.run _ c date.1 d.1 endAt) (n:=900060000004)
    (by simpa only [settleDelay,Nat.cast_ofNat] using d.2) (by
      intro a time
      have f := all a ⟨time.1,time.2.trans endAt⟩ _ c
      change (stateRow j.r j.h o a (j.s.Q/2)).age.val < j.s.U-1
      have big := headroom j.s
      unfold lowAt atPitch at f
      omega)
  change (stateRow j.r j.h o y (j.s.Q/2)).age.val ≤
    (stateRow j.r j.h o w (j.s.Q/2)).age.val + _ + _ at age
  change 4*(stateRow j.r j.h o y (j.s.Q/2)).age.val ≤ 3*j.s.Q
  unfold atPitch at reset
  omega

theorem newDate (h : LiveWindow j o lo b t (j.s.Q/2))
    (room : 400000000 ≤ j.s.plan.R)
    (guard : Twenty.guarded j.r j.h o a false)
    (start : a ≤ b) (last : t ≤ a+2*j.s.next.high)
    (date : w ∈ Set.Icc b t)
    (later : w+settleDelay j.s ≤ t)
    (all : ∀ u ∈ Set.Icc w t, ∀ i < j.s.Q, lowAt j o u i)
    (on : n < j.s.Q) (reset : atPitch j o w n = 0) :
    ∃ y, w+settleSpan j.s < y ∧ y ≤ w+settleDelay j.s ∧
      candidate j.r j.h o y ∧ patient j.r j.h o y := by
  have low := lowDomain h room date later all on reset
  have pair : w+900000000004*j.s.high+shiftBack j.s = w+settleDelay j.s := by
    unfold shiftBack settleDelay
    ring
  have dry : ∃ y ∈ Set.Icc (w+900000000004*j.s.high) (w+settleDelay j.s), Nineteen.reserve j.s j.L j.h o y := by
    have gap := (le_self_add.trans pair.le : w+900000000004*j.s.high ≤ w+settleDelay j.s)
    rcases twoDates room guard ((start.trans date.1).trans le_self_add) pair
      (later.trans last) with x|x
    · exact ⟨_,⟨le_rfl,gap⟩,x⟩
    exact ⟨_,⟨gap,le_rfl⟩,x⟩
  obtain ⟨y,⟨wy,yw⟩,safe⟩ := dry
  obtain ⟨r,ry,yr,out,_,_⟩ := LiveWindow.stamp safe
    (low y ⟨le_self_add.trans wy,yw⟩).1
  have pay : w+settleSpan j.s < r := by
    apply lt_of_add_lt_add_right (show w+settleSpan j.s+j.s.high < r+j.s.high from ?_)
    refine lt_of_le_of_lt (le_trans ?_ wy) yr
    rw [add_assoc]
    refine add_le_add le_rfl ((add_le_add (settle_cap j.s) le_rfl).trans ?_)
    rw [←add_one_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  refine ⟨r,pay,ry.trans yw,out,?_⟩
  intro k kr rk
  exact low k ⟨le_of_add_le_add_right (pay.le.trans rk),kr.trans (ry.trans yw)⟩

end
end Gacs.Paper.Frontier.Time19
