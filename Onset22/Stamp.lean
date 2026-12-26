module

public import Onset22.Count
public import Onset22.High

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Onset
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
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Stage.Doom

open Shoulder (Pick)
open Spine.Passage.Chain



/-- Find a settled candidate inside the first warm stretch. Only
local room for PaidBand is needed, with no extra J margin. -/
theorem Interval.candidateAt (f : Interval j e b z q u a i)
    (route : Spring.Route j e c X z x b) :
    ∃ p, u ≤ p ∧ p < u+100000000000000000*j.s.high ∧
      candidate j.r j.h e.x p ∧ patient j.r j.h e.x p := by
  obtain ⟨W,lo,hi,no⟩ := f.window
  have start : q+1 ≤ W := le_self_add.trans (f.early.trans lo)
  have warm := f.toStrip.warm.trans start
  have pos := Damage.positive j.s
  have horizon : W+3014000000000*j.s.high ≤ e.v := by
    have stop := f.room.trans f.done
    rify at pos hi stop ⊢
    linarith only [pos,hi,stop]
  have band : PaidBand (g:=g) j e.x W e.v :=
    ⟨(Damage.checked_from f.clear).later warm,(Strip.now e),Span.floor warm,
      fun _ date => f.spent _ ⟨start.trans date.1,date.2⟩,horizon,
      fun _ date _ mem => paid_if_no_exit no date mem⟩
  obtain ⟨r,left,right,row⟩ := band.patientCohort
  have ur := lo.trans (le_self_add.trans left)
  have rt : r ≤ W+3000000000000*j.s.high := le_self_add.trans right
  have within : r+900000000001*j.s.high < u+100000000000000000*j.s.high := by
    rify at pos hi rt ⊢
    linarith only [pos,hi,rt]
  have finish := within.le.trans f.room
  have reserve := route.reserve _ (f.toStrip.from_hit.trans (f.early.trans (ur.trans le_self_add)))
    (finish.trans f.done)
  have dates (s) (date : s ∈ Set.Icc r (r+900000000001*j.s.high)) : s ∈ Set.Icc u a :=
    ⟨ur.trans date.1,date.2.trans finish⟩
  obtain ⟨p,range,recorded,full⟩ := Dusk.found row
    (fun _ date _ on => (f.warmAt _ (dates _ date) _ on).2) (bulk f.inside).site
    (fun _ date => f.lowAge (dates _ date) (date.2.trans within.le)) reserve
  exact ⟨p,ur.trans range.1,range.2.trans_lt within,recorded,full⟩

theorem Interval.stamp (f : Interval j e b z q u a i)
    (route : Spring.Route j e c X z x b)
    (budget : u+100000000000000000*j.s.high ≤ b+j.s.next.high) :
    ∃ t, b ≤ t ∧ RecentStamp j e.x t e.v := by
  obtain ⟨p,up,endAt,cand,full⟩ := f.candidateAt route
  have bp := f.toStrip.from_owner.trans (f.early.trans up)
  obtain ⟨t,bt,tp,recorded⟩ := relativeCapture route.owner bp (endAt.le.trans budget) cand full
  have recent := route.recent.trans (add_le_add_left (le_self_add.trans (route.gap.trans bt)) _)
  exact ⟨t,bt,recorded,tp.trans_lt (endAt.trans_le (f.room.trans f.done)),recent⟩

/-- The cold grid point and a later high cohort suffice. The upper
bound on the strike is absent, as is any deadline on q. -/
theorem Strip.from_cold (f : Strip j e b z q)
    (route : Spring.Route j e c X z x b)
    (cold : ¬fullHeat j e.x ⌈start j q⌉₊)
    (short : e.v ≤ b+j.s.next.high+129*Blank.cycleCost j)
    (late : start j q+1 ≤ a) (done : a ≤ e.v) (last : peak j e.x a) :
    ∃ t, b ≤ t ∧ RecentStamp j e.x t e.v := by
  obtain ⟨u,i,early,first,inside,low,all⟩ := f.cross cold late done last
  have path : Interval j e b z q u a i := ⟨f,early,first,inside,low,all,done,last⟩
  exact path.stamp route (path.expiry short)

/-- With an actual protected hot observation, this works all the
way to q ≤ b+7000M and does not assume any upper bound on z. -/
theorem Strip.stamp (f : Strip j e b z q)
    (route : Spring.Route j e c X z x b)
    (cold : ¬fullHeat j e.x ⌈start j q⌉₊)
    (short : e.v ≤ b+j.s.next.high+129*Blank.cycleCost j)
    (stock : q ≤ b+7000*halfRead j.s)
    (bill : Pace.Account j e.x (pitch j e.x i) b e.v) (site : i < j.s.Q)
    (span : b+10000000000000000*halfRead j.s ≤ s) (done : s ≤ e.v)
    (now : belonging j.A e.x (pitch j e.x i) s)
    (hot : Wake.scale j.s ≤ 4*Phase.phase j (pitch j e.x i) s) :
    ∃ t, b ≤ t ∧ RecentStamp j e.x t e.v := by
  obtain ⟨a,late,finish,last⟩ := f.high stock bill site span done now hot
  exact f.from_cold route cold short late finish last

end
end Gacs.Paper.Frontier.Cradle.Glass.Onset
