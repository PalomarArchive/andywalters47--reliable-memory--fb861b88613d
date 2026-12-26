module

public import Gacs.Paper.Time19.Stamp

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

open WorkBand.Cycle WorkBand.Loading

theorem liveTerminal (g : Goal) {j : Stage (installed g) g.val} (e : j.Task)
    (init : j.startBirth) (live : Occupied g e) :
    candidate j.r j.h e.x e.v := by
  have safe : protectedReads j.r j.h := fun _ _ =>
    Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover (Assembly.receiver.room g) init)
  obtain ⟨w,found,_⟩ := Nineteen.actual j.r j.h j.gridline live
  have result := found.2.2.1
  rw [terminal_date j.gridline safe e.openAt e.event found] at result
  exact result

theorem guardedEnd (payment : Stamp) (e : j.Task)
    (start : j.RimStrip e.x lo b (j.s.Q/2)) (mature : lo+2817*j.s.high < b)
    (high : ¬j.belowAt e.x (j.s.Q/2) b) (dry : j.rimClear e.x lo e.v)
    (safe : j.pitchGuard e.x lo e.v)
    (room : 400000000 ≤ j.s.plan.R)
    (lower : e.u+j.s.next.low ≤ b)
    (closed : ∀ c ∈ Set.Ioo b e.v, protectedPrefix j e.x b c → captures j.r j.h e.x c → False) :
    protectedPrefix j e.x b e.v := by
  intro v date live
  by_contra hot
  have h : LiveWindow j e.x lo b v (j.s.Q/2) :=
    ⟨start,mature,high,fun z m x l r => dry z m x l (r.trans date.2),
     fun i on w d => safe i on w ⟨d.1,d.2.trans date.2⟩,date.1,live⟩
  obtain ⟨y,inside,alarm⟩ := h.firstAlarm room hot
  have yt := inside.2.trans date.2
  obtain ⟨c,time,cap⟩ := payment j e.x e.a e.u lo b y (h.shorten inside.1 inside.2) room
    e.openAt (Twenty.first j.r j.h e.event).1 lower (yt.trans e.event.2.2.2) alarm
  exact closed c ⟨time.1,time.2.trans_le yt⟩
    (fun z pos _ => alarm.before z ⟨pos.1,pos.2.trans_lt time.2⟩) cap

end
end Gacs.Paper.Frontier.Time19
