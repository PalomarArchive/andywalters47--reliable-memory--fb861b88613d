module

public import Gacs.Paper.Time19.Wide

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
open WorkBand.Cycle WorkBand.Loading

theorem stopEarly : StopEarly := by
  intro clock g j e h init hit p
  have room := room_of_width j.s (Assembly.receiver.room g)
  have cap := shorter e (clock g j init) (wideIsland j e (hitsIsland g e hit)) room
  intro v date live
  by_contra hot
  have life : LiveWindow j e.x (afterStorm e) h v (j.s.Q/2) :=
    ⟨p.strip,Doom.lateEnough p.paid,p.high,
     fun z m x l r => p.dry z m x l (r.trans date.2),
     fun i on w d => p.safe i on w ⟨d.1,d.2.trans date.2⟩,date.1,live⟩
  obtain ⟨y,inside,alarm⟩ := life.firstAlarm room hot
  have yt := inside.2.trans date.2
  have life' := life.shorten inside.1 inside.2
  obtain ⟨w,dw,_,i,on,reset⟩ := life'.lastReset alarm
  have late := life'.lag room alarm dw on reset
  have early := p.elapsed.trans dw.1
  have endAt := (late.trans_le yt).trans_le cap
  apply endAt.not_ge
  calc
    _ = e.u+(j.s.next.high+3*j.s.high) := by ring
    _ ≤ e.u+(j.s.next.high+900000000005*j.s.high) := by
      gcongr
      norm_num
    _ ≤ e.u+(j.s.next.low + (WindowCost.allowance j.s:Time)*j.s.high) :=
      add_le_add_right (WindowCost.fits j.s room) _
    _ ≤ _ := by rw [← add_assoc]; exact add_le_add_left early _
end
end Gacs.Paper.Frontier.Time19
