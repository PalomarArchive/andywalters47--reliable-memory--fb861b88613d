module

public import Passage22.Terminal
public import Passage22.Capture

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

theorem Strip.settle (f : Strip j o d w t)
    (early : w+20000000000*j.s.high ≤ p) (space : p+4*length j.s ≤ t)
    (entry : candidate j.r j.h o p) (cold : ¬Onset.fullHeat j o p) :
    ∃ v, p ≤ v ∧ v ≤ p+3*length j.s ∧ candidate j.r j.h o v ∧ patient j.r j.h o v := by
  have start : ¬Onset.fullHeat j o ⌈p⌉₊ := by
    obtain ⟨k,rfl⟩ := grid_candidate _ _ _ j.gridline entry
    simpa using cold
  obtain ⟨a,lo,hi,row,heat⟩ := f.peak (le_self_add.trans early) space
  have peak : Onset.peak j o a := by
    intro i inside
    have site := (Onset.bulk inside).site
    exact ⟨Sprout.stamped (row a ⟨le_rfl,le_self_add⟩) site,heat i site⟩
  have late : p+1 ≤ a := by
    have size := Span.wide j
    have unit := Shoulder.unit j
    rify at size unit lo ⊢
    linarith only [size,unit,lo]
  have done : a ≤ t :=
    hi.trans ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans space)
  obtain ⟨u,i,pu,ua,inside,low,all⟩ := f.cross early start late done peak
  have path : Interval j o d w t u a i := ⟨f,early.trans pu,ua,inside,low,all,done,peak⟩
  obtain ⟨v,uv,va,cand,settle⟩ := path.candidateAt
  exact ⟨v,pu.trans uv,va.le.trans (path.room.trans hi),cand,settle⟩

theorem Strip.after_departure (f : Strip j o d w t)
    (warm : w+20000000000*j.s.high ≤ a) (margin : b+4*length j.s ≤ t)
    (heat : hot j o a) (loss : Phase.HoldTest.departure j o a b) :
    ∃ c, w < c ∧ c < t ∧ captures j.r j.h o c := by
  obtain ⟨p,ap,pb,entry,anchor,cold⟩ := f.first warm (le_self_add.trans margin) heat loss
  have space := (add_le_add_left pb _).trans margin
  obtain ⟨v,pv,late,cand,full⟩ := f.settle (warm.trans ap.le) space entry cold
  have big := Stage.passage_room j.s (Assembly.receiver.room g)
  have pos := positive j
  have room : v ≤ p+j.s.next.high := by
    unfold length at late
    rify at late big pos ⊢
    linarith only [late,big,pos]
  have stop : v < t := by
    unfold length at late space
    rify at late space pos ⊢
    linarith only [late,space,pos]
  obtain ⟨c,pc,cv,stamp,_⟩ := Nineteen.first_packet j.gridline entry anchor pv room cand full
  exact ⟨c,((le_self_add.trans warm).trans_lt ap).trans_le pc,cv.trans_lt stop,stamp⟩

/-- An explicit terminal cohort suffices, at any endpoint. The upper
bound by two next dwells is needed only to obtain a recent stamp. -/
theorem Strip.capture (f : Strip j o d w t)
    (available : w+j.s.next.high ≤ t+1000000000000000000000000000000*halfRead j.s) :
    ∃ p, w < p ∧ p < t ∧ captures j.r j.h o p := by
  have big := Stage.passage_room j.s (Assembly.receiver.room g)
  have pos := positive j
  have space : w+4*length j.s ≤ t := by
    unfold length
    rify at available big pos ⊢
    linarith only [available,big,pos]
  obtain ⟨a,lo,hi,row,heat⟩ := f.peak le_rfl space
  have cost : 10000000000000000000000000000000*halfRead j.s ≤ a+j.s.next.high :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num) zero_le) (big.trans le_add_self)
  obtain ⟨b,date⟩ := exists_add_of_le cost
  rw [add_comm _ b] at date
  have margin : b+10*length j.s ≤ t := by
    unfold length at hi ⊢
    rify at hi available date pos ⊢
    linarith only [hi,available,date,pos]
  have wa : w ≤ a := le_self_add.trans lo
  have endAt : b ≤ t := le_self_add.trans margin
  by_cases loss : Phase.HoldTest.departure j o a b
  · have warm : w+20000000000*j.s.high ≤ a := by
      have size := Span.wide j
      have high := Damage.positive j.s
      rify at size lo high ⊢
      linarith only [size,lo,high]
    exact f.after_departure warm
      ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans margin) heat loss
  have held := (f.intact wa endAt row loss).held
  obtain ⟨p,early,late,stamp⟩ := j.passage_capture (Assembly.receiver.room g)
    (Sprout.funds j) (f.subdry wa endAt) date.symm held
  exact ⟨p,(wa.trans le_self_add).trans_lt early,late.trans_le endAt,stamp⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
