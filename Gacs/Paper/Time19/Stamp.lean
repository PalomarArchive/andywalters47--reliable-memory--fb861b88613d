module

public import Gacs.Paper.Time19.NewDate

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

theorem horizon (room : 400000000 ≤ j.s.plan.R)
    (lower : u+j.s.next.low ≤ b) (upper : t ≤ u+2*j.s.next.high)
    (anchor : b < z+j.s.high)
    (lag : w+(WindowCost.allowance j.s:Time)*j.s.high < t) :
    w+settleDelay j.s ≤ z+j.s.next.high := by
  have price := highWindow j.s room
  have good := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  unfold settleDelay
  rw [← NNReal.coe_le_coe] at lower upper price ⊢
  rw [← NNReal.coe_lt_coe] at anchor lag good
  simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast,NNReal.coe_zero]
    at lower upper price good anchor lag ⊢
  linarith only [lower,upper,price,anchor,lag,good]

theorem stamp : Stamp := by
  intro D δ j o a u lo b t h room guard au lower upper alarm
  have start := au.trans (le_self_add.trans lower)
  obtain ⟨v,dv,old,near⟩ := oldStage h alarm
  obtain ⟨y,dy,dry,m,high⟩ := oldDate h room guard start upper dv old near
  obtain ⟨w,dw,all,i,on,reset⟩ := h.lastReset alarm
  have lag := h.lag room alarm dw on reset
  have time := (add_le_add_right (settledInTime j.s room) w).trans_lt lag
  have vw : v < w := by
    by_contra! le
    exact old v ⟨dv.1,le_rfl⟩ i on (all v ⟨le,dv.2⟩ i on)
  obtain ⟨z,zy,edge,recorded,mz,center⟩ := LiveWindow.stamp dry m
  have hz : highRow j.r j.h o z := by
    change 4*j.s.U ≤ 4*(stateRow j.r j.h o z (j.s.Q/2)).age.val + 3*j.s.Q
    rw [center _ ⟨le_rfl,zy⟩]
    exact high
  obtain ⟨r,pay,rw,out,fit⟩ := newDate h room guard start upper dw time.le all on reset
  have order := zy.trans (dy.2.trans (vw.le.trans (le_self_add.trans pay.le)))
  have fits := horizon (j:=j) room lower (upper.trans (add_le_add_left au _))
    (dy.1.trans_lt edge) lag
  obtain ⟨c,zc,cr,word,_⟩ := first_packet j.gridline recorded (.inr ⟨mz,hz⟩)
    order (rw.trans fits) out fit
  have later : y < c := by
    by_contra! early
    apply word.2.1.now.2.not_high
    change 4*j.s.U ≤ 4*(stateRow j.r j.h o c (j.s.Q/2)).age.val + 3*j.s.Q
    rw [center _ ⟨zc,early⟩]
    exact high
  exact ⟨c,⟨dy.1.trans_lt later,cr.trans_lt (rw.trans_lt time)⟩,word⟩

end
end Gacs.Paper.Frontier.Time19
