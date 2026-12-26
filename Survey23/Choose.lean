module

public import Survey23.Paid
public import Reach22.Panel

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Home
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



open Spine Spine.Passage
variable {T : Time}

/-- The earlier terminal band starts at r or four trillion dwells later.
The last switch of a paid cohort has the entire required preceding row. -/
theorem choose (init : j.startBirth) (dry : j.clearBand o d T)
    (warm : d+10*j.s.high ≤ r) (spent : Spent (g:=g) j o r T)
    (seen : Sightings j o (r+12000000000000*j.s.high) T)
    (long : r+11000000000*halfRead j.s ≤ T) :
    ∃ h ∈ Set.Icc r (r+12000000000000*j.s.high), candidate j.r j.h o h ∧
      ∀ v ∈ Set.Icc (h-900000000000*j.s.high) h, cohort j.r j.h o v := by
  have pos := Damage.positive j.s
  have wide := Span.wide j
  have top : r+12000000000000*j.s.high ≤ T := by
    rify at long pos wide ⊢;linarith only [long,pos,wide]
  have done : r+(4000000000000*j.s.high+4000000000000*j.s.high)+3014000000000*j.s.high ≤ T := by
    apply le_trans _ top
    rify at pos ⊢;linarith only [pos]
  obtain ⟨a,⟨ra,late⟩,paid⟩ := paid_trial (L:=3014000000000*j.s.high) (jump:=4000000000000*j.s.high) init dry warm
    (by rify at pos ⊢;linarith only [pos]) (by rify at pos ⊢;linarith only [pos]) done
  have cost : a+3014000000000*j.s.high ≤ r+12000000000000*j.s.high := by
    rify at late pos ⊢;linarith only [late,pos]
  have band : Chain.SightBand (g:=g) j o a T := by
    refine ⟨(Damage.checked_from dry).later (warm.trans ra),?_,Span.floor (warm.trans ra),
      fun _ date => spent _ ⟨ra.trans date.1,date.2⟩,cost.trans top,paid⟩
    intro k on D side
    obtain ⟨t,date,mem⟩ := seen k on D side
    exact ⟨t,⟨cost.trans date.1,date.2⟩,mem⟩
  obtain ⟨u,au,stop,row⟩ := band.patientCohort
  let v := u+900000000001*j.s.high
  have av : v ≤ r+12000000000000*j.s.high :=
    stop.trans ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans cost)
  have reserve := Recall.reserve dry (t:=v) (by
    unfold v
    rify at warm ra au pos ⊢;linarith only [warm,ra,au,pos]) (av.trans top)
  obtain ⟨h,hv,near,hit⟩ :=
    Nineteen.cohort.latest (M:=j.M) (row v ⟨le_self_add,le_rfl⟩)
      j.ground.regular rfl rfl rfl j.ground.tests reserve
  have low : u+900000000000*j.s.high ≤ h := by
    unfold v at near
    rify at near ⊢;linarith only [near]
  refine ⟨h,⟨ra.trans (le_self_add.trans (au.trans (le_self_add.trans low))),hv.trans av⟩,hit,?_⟩
  intro y range
  have start : u ≤ h-900000000000*j.s.high := le_tsub_of_add_le_right low
  exact row y ⟨start.trans range.1,range.2.trans hv⟩
end
end Gacs.Paper.Frontier.Cradle.Glass.Home
