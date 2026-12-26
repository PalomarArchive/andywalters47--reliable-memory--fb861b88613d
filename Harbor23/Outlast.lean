module

public import Harbor23.WingVote23
public import Recall22.Window
public import Gacs.Paper.Frontier.WorkBandReentry
public import Gacs.Paper.Gap15.RimProtect

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Wings
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.WindowCost Stage.Pending
open Gacs.Paper.Uniform Live Live.Parity Live.Access Template
open WorkBand WorkBand.Cycle
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o x : ℤ} {c D v u a : Time} {bit : Bool}

theorem tailTime (s : Level) (room : Lift21.wideEnough ≤ s.plan.R)
    (upper : v ≤ c+s.next.high+10000000000000000000000*halfRead s) (lower : c+s.next.low ≤ D) :
    v ≤ D+(WindowCost.allowance s:Time)*s.high := by
  have cap := Residual.scaled s
  have big := (by decide : 10^40 ≤ Lift21.wideEnough).trans room
  have pos : 0 < s.next.P := (Eleven.lengths s.plan (s.n+1)).2.2.1
  have r : 10^40*s.Q ≤ Residual.allot s := Nat.mul_le_mul_right _
    (big.trans (Nat.le_mul_of_pos_right _ pos))
  have k : Residual.allot s ≤ s.compute := by
    unfold Level.compute Residual.allot
    rw [mul_assoc s.plan.K,mul_assoc s.plan.K]
    exact Nat.le_mul_of_pos_left _ s.plan.positive
  have drift := mul_le_mul_of_nonneg_left (limits s).2.2.2.1 (show 0 ≤ (Residual.allot s:Time) from zero_le)
  have q := (stages s).1
  have n : (Residual.allot s:Time)+25*10000000000000000000000*(s.Q:Time) ≤ 25*(WindowCost.allowance s:Time) := by
    exact_mod_cast (show Residual.allot s+25*10000000000000000000000*s.Q ≤ 25*WindowCost.allowance s by
      unfold WindowCost.allowance; norm_num at r; omega)
  have charge := mul_le_mul_of_nonneg_right n (show 0 ≤ s.high from zero_le)
  unfold halfRead at upper
  rify at cap upper lower drift charge ⊢
  linarith only [cap,upper,lower,drift,charge]

theorem aliveBand (b : Stretch j o a D (j.s.Q/2))
    (paid : a+(lead j.s:Time)*j.s.high ≤ D)
    (dry : j.rimClear o a v) (safe : j.pitchGuard o a v)
    (bill : v ≤ D+(WindowCost.allowance j.s:Time)*j.s.high) :
    protectedPrefix j o D v := by
  intro t date alive
  by_contra hot
  have h : LiveWindow j o a D t (j.s.Q/2) :=
    ⟨b.strip,Doom.lateEnough paid,b.late,fun x m z l r => dry x m z l (r.trans date.2),
     fun i on w d => safe i on w ⟨d.1,d.2.trans date.2⟩,date.1,alive⟩
  obtain ⟨y,inside,alarm⟩ := h.firstAlarm b.room hot
  have active := h.shorten inside.1 inside.2
  obtain ⟨w,dw,_,i,on,zero⟩ := active.lastReset alarm
  have lag := active.lag b.room alarm dw on zero
  exact lag.not_ge ((inside.2.trans (date.2.trans bill)).trans (add_le_add_left dw.1 _))

end
end Gacs.Paper.Frontier.Cradle.Glass.Wings
