module

public import Passage22.Window

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
open Stage.Doom
open Spine Spine.Passage.Chain
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E : Time}
    {i k n m : ℕ} {e : j.New}

open Cradle.Glass.Onset (bulk)
variable {T : Time}

theorem Strip.reserve (f : Strip j o d w E) (early : w+20000000000*j.s.high ≤ h)
    (done : h ≤ E) : Nineteen.reserve j.s j.L j.h o h := by
  rintro y lo hi ⟨u,near,bad⟩
  have pos := Damage.positive j.s
  have floor := f.warm
  have margin : d+56000001*j.s.high ≤ h := by
    rify at pos floor early ⊢
    linarith only [pos,floor,early]
  have bound := lt_of_add_lt_add_right (margin.trans_lt lo)
  refine f.dry u ?_ y (bound.trans_le le_self_add) (hi.trans (add_le_add_left done _)) bad
  rw [Ten.in_I] at near
  simp only [Bool.false_eq_true,ite_false] at near
  unfold Stage.reach
  omega

/-- Find a settled candidate inside the first warm stretch. Only
local room for PaidBand is needed, with no extra J margin. -/
theorem Interval.candidateAt (f : Interval j o d w E u a i)
    :
    ∃ p, u ≤ p ∧ p < u+100000000000000000*j.s.high ∧
      candidate j.r j.h o p ∧ patient j.r j.h o p := by
  obtain ⟨W,lo,hi,no⟩ := f.window
  have start : w ≤ W := le_self_add.trans (f.early.trans lo)
  have warm := f.toStrip.warm.trans start
  have pos := Damage.positive j.s
  have horizon : W+3014000000000*j.s.high ≤ E := by
    have stop := f.room.trans f.done
    rify at pos hi stop ⊢
    linarith only [pos,hi,stop]
  have band : PaidBand (g:=g) j o W E :=
    ⟨(Damage.checked_from f.dry).later warm,f.row,Span.floor warm,
      fun _ date => f.spent _ ⟨start.trans date.1,date.2⟩,horizon,
      fun _ date _ mem => paid_if_no_exit no date mem⟩
  obtain ⟨r,left,right,row⟩ := band.patientCohort
  have ur := lo.trans (le_self_add.trans left)
  have rt : r ≤ W+3000000000000*j.s.high := le_self_add.trans right
  have within : r+900000000001*j.s.high < u+100000000000000000*j.s.high := by
    rify at pos hi rt ⊢
    linarith only [pos,hi,rt]
  have finish := within.le.trans f.room
  have reserve := f.toStrip.reserve (f.early.trans (ur.trans le_self_add))
    (finish.trans f.done)
  have dates (s) (date : s ∈ Set.Icc r (r+900000000001*j.s.high)) : s ∈ Set.Icc u a :=
    ⟨ur.trans date.1,date.2.trans finish⟩
  obtain ⟨p,range,recorded,full⟩ := Dusk.found row
    (fun _ date _ on => (f.warmAt _ (dates _ date) _ on).2) (bulk f.inside).site
    (fun _ date => f.lowAge (dates _ date) (date.2.trans within.le)) reserve
  exact ⟨p,ur.trans range.1,range.2.trans_lt within,recorded,full⟩


end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
