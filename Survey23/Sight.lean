module

public import Survey23.Wing
public import Survey23.Middle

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

/-- A single terminal member supplies observations in every sector at
dates after the small search interval. -/
theorem observe (init : j.startBirth) (dry : j.clearBand o d T)
    (warm : d+10*j.s.high ≤ r) (spent : Spent (g:=g) j o r T)
    (terminal : belonging j.A o x T)
    (long : r+11000000000*halfRead j.s ≤ T) :
    Sightings j o (r+12000000000000*j.s.high) T := by
  have area := (Damage.checked_from dry).later warm
  have floor := Span.floor warm
  obtain ⟨t,y,rt,top,mid,hit⟩ := to_mid area floor spent terminal long
  have pos := Damage.positive j.s
  have wide := Span.wide j
  have fit : 135000000000000*j.s.high ≤ t := by
    rify at rt pos wide ⊢;linarith only [rt,pos,wide,NNReal.coe_nonneg r]
  obtain ⟨w,eq⟩ := exists_add_of_le fit
  rw [add_comm] at eq
  have rw' : r+12000000000000*j.s.high+5000000000*halfRead j.s ≤ w := by
    rify at rt eq pos wide ⊢;linarith only [rt,eq,pos,wide]
  have rw : r ≤ w := le_self_add.trans (le_self_add.trans rw')
  have short : w+(45000000000000*j.s.high+45000000000000*j.s.high)+40000000000000*j.s.high ≤ t := by
    rify at pos eq ⊢;linarith only [pos,eq]
  obtain ⟨a,⟨wa,late⟩,paid⟩ := paid_trial (L:=40000000000000*j.s.high) (jump:=45000000000000*j.s.high) init dry (warm.trans rw)
    (by rify at pos ⊢;linarith only [pos]) (by rify at pos ⊢;linarith only [pos]) (short.trans top)
  obtain ⟨u,au,ut,seen⟩ := middle area floor spent (rw.trans wa) top
    ((add_le_add_left late _).trans short) (eq.le.trans (add_le_add_left wa _)) paid mid hit
  exact spread area floor spent le_self_add (rw'.trans (wa.trans au)) (ut.trans top) seen
end
end Gacs.Paper.Frontier.Cradle.Glass.Home
