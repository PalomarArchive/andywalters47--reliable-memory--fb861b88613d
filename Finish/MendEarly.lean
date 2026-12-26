module

public import Finish.Afterwards
public import Finish.Healed
public import Gacs.Paper.S17.ShoulderTerm

/-! CLAUDE_1, 23 December 2026. §§17.2, 20.2. A strike well before the summit is healed with the stored clock: the
schedule's own column pays the hypotheses. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Shelter
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Caller.Field Live.Access Template
open Cradle.Glass
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task} {k : ℕ} {d t w z T : Time}
variable {init : j.startBirth} {run : GTargets.actual} {o : Bool}

theorem mended_of_healed (h : (completed e).window.healed d) : mended e d := by
  obtain ⟨r,lo,hi,whole,R,clear,a,start,frame⟩ := h
  exact ⟨r,lo,hi,fun w hw => (whole w hw).cohort,R,clear,a,start,frame⟩

/-- **A strike well before the summit is healed.** -/
theorem mend_early (init : j.startBirth) (s : Six.Schedule (completed e).window) (first : captures j.r j.h e.x e.u)
    (hit : (completed e).window.impact d) (before : d+60000000*j.s.high < s.summit) : mended e d := by
  let W := (completed e).window
  have f := Gap15.affordable (size_ok g j)
  have up := s.above
  have opening : W.Opening := W.opening_of_capture first
  have young (w) (h : w ∈ Set.Icc e.u (d+60000000*j.s.high)) : j.beforeEndOn e.x s.pivot w :=
    up.young w ⟨h.1,h.2.trans_lt before⟩
  have dd : d ≤ d+60000000*j.s.high := le_self_add
  have dv : d+60000000*j.s.high < e.v := before.trans_le up.date.2
  have early (w) (h : w ∈ Set.Ico e.u d) : j.belowAtOn e.x s.pivot w :=
    (young w ⟨h.1,h.2.le.trans dd⟩).below
  obtain ⟨a,b,land,bd⟩ := W.patch_start f up.core opening ⟨hit.1.le,dd.trans dv.le⟩ early hit le_self_add
  have bv : b ≤ e.v := bd.trans (dd.trans dv.le)
  obtain ⟨u,origin,shield⟩ := up.shield
  have segment := land.survives f up.core origin shield (t:=d+60000000*j.s.high) ⟨bd.trans dd,dv.le⟩ le_rfl
    (fun w h => (young w ⟨h.1,h.2.le⟩).below)
  refine mended_of_healed (GTargets.heals_on g j init W (i:=s.pivot) (v:=d) (a:=a) (b:=b)
    ⟨⟨up.core,hit,land,opening,dv,
      W.pre_hit f up.core opening hit land bv (fun w h => early w ⟨h.1,h.2.trans_le bd⟩),
      W.after_impact hit le_rfl dv.le,fun w h => ⟨(segment w h).1,?_⟩⟩,young,.inl rfl,W.unspread_still rfl _,.inl rfl⟩)
  rcases le_total w b with wb|bw
  · exact (land.base w ⟨h.1,wb⟩).2
  exact (young w ⟨land.starts.trans bw,h.2⟩).below

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.mend_early
