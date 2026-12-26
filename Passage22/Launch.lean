module

public import Passage22.Peak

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

theorem Strip.launch (f : Strip j o d w t) (wa : w ≤ a)
    (room : a+20000000000000*halfRead j.s ≤ t) :
    ∃ s, a ≤ s ∧ s ≤ a+20000000000000*halfRead j.s ∧ launchRow j o s := by
  have space : a+2*BreakCost j.s ≤ t := by
    rw [Span.cost_eq,←mul_assoc]
    norm_num
    exact room
  obtain ⟨W,lo,hi,_,s,start,stop,row⟩ := Span.launch f.init f.dry (f.warm.trans wa)
    (fun _ h => f.spent _ ⟨wa.trans h.1,h.2⟩) f.row space
  refine ⟨s,le_self_add.trans (lo.trans (le_self_add.trans start)),?_,row⟩
  have size := Span.wide j
  have pos := Damage.positive j.s
  rw [Span.cost_eq] at hi
  rify at size pos stop hi ⊢
  linarith only [size,pos,stop,hi]

/-- From any allowed starting date, reach a fully hot cohort even
if the first launch suffers losses. The terminal cohort is explicit. -/
theorem Strip.peak (f : Strip j o d w t) (wa : w ≤ a) (room : a+4*length j.s ≤ t) :
    ∃ z, a+10000000000000*halfRead j.s ≤ z ∧ z ≤ a+3*length j.s ∧
      launchRow j o z ∧ hot j o z := by
  have pos := positive j
  have cost : a+10000000000000*halfRead j.s+20000000000000*halfRead j.s ≤ t := by
    unfold length at room
    rify at pos room ⊢
    linarith only [pos,room]
  obtain ⟨s,lo,hi,row⟩ := f.launch (wa.trans le_self_add) cost
  have cap : s+3*length j.s ≤ t := by
    unfold length at room ⊢
    rify at pos room hi ⊢
    linarith only [pos,room,hi]
  by_cases ready : hot j o s
  · refine ⟨s,lo,?_,row,ready⟩
    unfold length
    rify at pos hi ⊢
    linarith only [pos,hi]
  have first : w+1000000000000*halfRead j.s ≤ s := by
    rify at wa pos lo ⊢
    linarith only [wa,pos,lo]
  have enter : Entry j o d w t s := ⟨⟨f,first,cap⟩,row,ready⟩
  have span : s+length j.s+20000000000000*halfRead j.s ≤ t := by
    unfold length at cap ⊢
    rify at pos cap ⊢
    linarith only [pos,cap]
  obtain ⟨z,sz,last,actual⟩ := f.launch ((le_self_add.trans first).trans le_self_add) span
  refine ⟨z,lo.trans (le_self_add.trans sz),?_,actual,enter.peak sz ?_ (actual _ ⟨le_rfl,le_self_add⟩)⟩
  · unfold length at last ⊢
    rify at pos last hi ⊢
    linarith only [pos,last,hi]
  unfold length at last ⊢
  rify at pos last ⊢
  linarith only [pos,last]

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
