module

public import Blackout22.Lane
public import Blackout22.Launch

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Blackout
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

open Spine.Passage
variable {T F : Time}
namespace Prefix
variable (f : Prefix j o c X z x b T q E)
include f

theorem corridor (start : q ≤ w) (stop : F ≤ E) (clear : Vacant j o w F) :
    Corridor j o w F := by
  have dry : j.clearBand o c F := fun x site r lo hi =>
    f.dry x site r lo (hi.trans (add_le_add_left stop _))
  exact ⟨(Damage.checked_from dry).later (f.cq.trans start), f.warm.trans start,
    fun t date => f.spent t ⟨start.trans date.1,date.2.trans stop⟩,clear⟩

/-- The sector visits come from the far columns even when a whole
terminal row cannot be used at the end of the clear prefix. -/
theorem sightings (start : q ≤ w) (stop : F ≤ E)
    (room : w+20000000000000*j.s.high ≤ F) (clear : Vacant j o w F) :
    Sightings j o (w+3014000000000*j.s.high) F := by
  refine (f.corridor start stop clear).carry X le_self_add ?_
  intro i on D side far
  have pos := Damage.positive j.s
  have space : w+14000000000000*j.s.high+4000000000*j.s.high ≤ F := by
    rify at room pos ⊢; linarith only [room,pos]
  obtain ⟨t,lo,hi,mem⟩ := f.visits on side far (start.trans le_self_add)
    (space.trans (stop.trans f.done))
  refine ⟨t,⟨?_,hi.trans space⟩,mem⟩
  rify at lo pos ⊢; linarith only [lo,pos]

/-- Only the initial service subinterval of the slot needs
payment after the sightings have been supplied. -/
theorem cohortAt (start : q ≤ w) (stop : F ≤ E)
    (room : w+20000000000000*j.s.high ≤ F) (clear : Vacant j o w F) :
    ∃ t, w ≤ t ∧ t+3*j.s.high ≤ F ∧
      ∀ v ∈ Set.Icc t (t+3*j.s.high), Nineteen.cohort j.r j.h o v := by
  have co := f.corridor start stop clear
  have first : w+3014000000000*j.s.high ≤ F :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans room
  have band : SightBand (g:=g) j o w F :=
    ⟨co.area,f.sightings start stop room clear,co.floor,co.spent,first,
      fun _ date _ here => paid clear ⟨date.1,date.2.trans first⟩ here⟩
  obtain ⟨v,beginAt,last,row⟩ := band.cohort
  exact ⟨v,le_self_add.trans beginAt,last.trans
    ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans first),row⟩

theorem cohort (init : j.startBirth) (start : q ≤ s)
    (room : s+10000000000000000*halfRead j.s ≤ E) :
    ∃ t, s ≤ t ∧ t+3*j.s.high ≤ E ∧
      ∀ v ∈ Set.Icc t (t+3*j.s.high), Nineteen.cohort j.r j.h o v := by
  obtain ⟨W,lo,hi,clear⟩ := f.launch init start room
  have sw := le_self_add.trans lo
  obtain ⟨t,beginAt,last,row⟩ := f.cohortAt (start.trans sw) hi le_rfl clear
  exact ⟨t,sw.trans beginAt,last.trans hi,row⟩

theorem capture (init : j.startBirth) (start : q ≤ s)
    (room : s+10000000000000000*halfRead j.s ≤ E)
    (available : q+j.s.next.high ≤ s+1000000000000000000000000000000*halfRead j.s) :
    ∃ p, q < p ∧ p < E ∧ captures j.r j.h o p := by
  obtain ⟨t,st,fee,row⟩ := f.cohort init start room
  have stop := le_self_add.trans fee
  have dry : j.clearBand o c t := fun x site r lo hi =>
    f.dry x site r lo (hi.trans (add_le_add_left stop _))
  have strip : Thrust.Strip j o c q t :=
    ⟨init,dry,f.cq,fun v date => f.spent v ⟨date.1,date.2.trans stop⟩,
      row t ⟨le_rfl,le_self_add⟩⟩
  obtain ⟨p,qp,pt,mark⟩ := strip.capture (available.trans (add_le_add_left st _))
  exact ⟨p,qp,pt.trans_le stop,mark⟩

end Prefix

end
end Gacs.Paper.Frontier.Cradle.Glass.Blackout
