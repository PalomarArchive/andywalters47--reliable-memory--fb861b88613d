module

public import Soundings23.Pin
public import Soundings23.Stripe

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Soundings
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {init : j.startBirth} {a : Row j e} {c w U : Time}

/-- Two missing cohorts before the summit lie in the single charged loss
interval. Each impact belongs to this very window. -/
theorem lostBand (p : j.RecoveryWindow) (s : Six.Schedule p) (high : U ≤ s.summit) :
    MailTime.Floor.LossBand g j p.y p.u U := by
  intro u du v dv lost missing
  obtain ⟨b,h,before,_⟩ := (s.above.measured u ⟨du.1,du.2.trans high⟩).2.2
    (fun m => lost m.cohort)
  obtain ⟨c,k,_,after⟩ := (s.above.measured v ⟨dv.1,dv.2.trans high⟩).2.2
    (fun m => missing m.cohort)
  have brief := (p.close_by h k.2).2
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  rify at before after brief pos ⊢
  linarith only [before,after,brief,pos]

theorem link (p : j.RecoveryWindow) (s : Six.Schedule p)
    (cap : captures j.r j.h p.y p.u) (base : p.a=p.u)
    (earlier : U ≤ s.summit) (endAt : p.v ≤ p.u+2*j.s.next.high) :
    linkedDates j.r j.h p.y p.u U := by
  apply MailTime.Floor.Soundings23.stripe g j p.guarded base.le _
    cap.1 (lostBand p s earlier)
  rw [base]
  exact earlier.trans (s.above.date.2.trans endAt)

end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings
