module

public import Inlet23.After

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Inlet
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}

open Spine.Passage.Chain
variable {T : Time}

open Stage.Doom Spine Spine.Passage
variable {r : Soundings.Row j e}

/-- In Home.choose, once Sightings are paid, only the upper date
of their lower endpoint is needed. Keep the cohort directly. -/
theorem chooseRow (init : j.startBirth) (dry : j.clearBand o d T)
    (warm : d+10*j.s.high ≤ w) (spent : Spent (g:=g) j o w T)
    (seen : Sightings j o (w+12000000000000*j.s.high) T)
    (top : w+12000000000000*j.s.high ≤ T) :
    ∃ u ∈ Set.Icc w (w+12000000000000*j.s.high), cohort j.r j.h o u := by
  have pos := Damage.positive j.s
  have done : w+(4000000000000*j.s.high+4000000000000*j.s.high)+3014000000000*j.s.high ≤ T := by
    apply le_trans _ top
    rify at pos ⊢;linarith only [pos]
  obtain ⟨a,⟨ra,late⟩,paid⟩ := Home.paid_trial (L:=3014000000000*j.s.high) (jump:=4000000000000*j.s.high) init dry warm
    (by rify at pos ⊢;linarith only [pos]) (by rify at pos ⊢;linarith only [pos]) done
  have cost : a+3014000000000*j.s.high ≤ w+12000000000000*j.s.high := by
    rify at late pos ⊢;linarith only [late,pos]
  have band : Chain.SightBand (g:=g) j o a T := by
    refine ⟨(Damage.checked_from dry).later (warm.trans ra),?_,Span.floor (warm.trans ra),
      fun _ date => spent _ ⟨ra.trans date.1,date.2⟩,cost.trans top,paid⟩
    intro k on D side
    obtain ⟨t,date,mem⟩ := seen k on D side
    exact ⟨t,⟨cost.trans date.1,date.2⟩,mem⟩
  obtain ⟨u,au,stop,row⟩ := band.patientCohort

  refine ⟨u,⟨ra.trans (le_self_add.trans au),?_⟩,row u ⟨le_rfl,le_self_add⟩⟩
  rify at stop cost pos ⊢; linarith only [stop,cost,pos]

/-- Before the hit, pay all sector sightings within the local allowance. -/
theorem nearRow (init : j.startBirth) (r : Soundings.Row j e)
    (date : u+10000*j.s.high = r.z) (start : l+50000000000000*j.s.high = u)
    (floor : e.a+90000000000000*j.s.high ≤ u)
    (broad : Debit.Fjord.Broad j r.o u)
    (spent : Spent (g:=g) j r.o l (u+4*j.s.high)) :
    ∃ p ∈ Set.Icc (l+10000000000000*j.s.high) (u+4*j.s.high), cohort j.r j.h r.o p := by
  have pos := Damage.positive j.s
  let w := l+10000000000000*j.s.high
  let y := w+12000000000000*j.s.high
  have dry : j.clearBand r.o e.a (u+4*j.s.high) := by
    have paid := Shoal.beforeHit (r:=r) (a:=u+9980*j.s.high) (by
      rw [add_assoc,←add_mul];norm_num;exact date)
    intro i near t lo hi
    exact paid i near t lo (hi.trans (add_le_add_left (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 9980) zero_le) _) _))
  have warm : e.a+10*j.s.high ≤ w := by
    unfold w;rify at start floor pos ⊢;linarith only [start,floor,pos]
  have top : y ≤ u+4*j.s.high := by
    unfold y w;rify at start pos ⊢;linarith only [start,pos]
  have tail (s : Time) (ls : l ≤ s) : Spent (g:=g) j r.o s (u+4*j.s.high) :=
    fun t d => spent t ⟨ls.trans d.1,d.2⟩
  have seen : Sightings j r.o y (u+4*j.s.high) := by
    intro k site D side
    obtain ⟨m,_,sectorAt,km,mk,t,⟨lo,hi⟩,mem,_⟩ := broad k site D side
    have margin : e.a+10*j.s.high ≤ y := warm.trans le_self_add
    exact OneWing.wing (m:=5000) ((Damage.checked_from dry).later margin) (Span.floor margin)
      (tail _ (le_self_add.trans le_self_add)) t sectorAt side mk km
      (by unfold y w;rw [Nat.cast_ofNat];rify at lo start pos ⊢;linarith only [lo,start,pos]) hi mem
  obtain ⟨p,⟨left,right⟩,row⟩ := chooseRow init dry warm (tail _ le_self_add) seen top
  exact ⟨p,⟨left,right.trans top⟩,row⟩

/-- Retain the broad interval and the bound on every sender owner.
The first two date bounds are the reusable pre-hit alternative. -/
def Before (r : Soundings.Row j e) : Prop :=
  ∃ p, p+20*j.s.high ≤ r.z ∧ r.z ≤ p+2*halfRead j.s ∧ cohort j.r j.h r.o p ∧
    j.clearBand r.o e.a p ∧ ∃ l, l+10000000000000*j.s.high ≤ p ∧
      Spent (g:=g) j r.o l p ∧ ∀ X b, LastOwner (g:=g) j r.o X b r.T → b ≤ l

theorem beforeHit (init : j.startBirth) (r : Soundings.Row j e)
    (seen : r.z ≤ v) (hi : v ≤ r.z+24000000000*j.s.high) (byT : v ≤ r.T)
    (heat : Onset.fullHeat j r.o v) (row : cohort j.r j.h r.o a) :
    Before r := by
  have cost := r.cost
  have gap : e.a+j.s.next.high < e.v := e.late
  have H := Span.wide j
  have pos := Damage.positive j.s
  obtain ⟨u,eq⟩ := exists_add_of_le (show 10000*j.s.high ≤ r.z by
    rify at cost gap H pos ⊢;linarith only [cost,gap,H,pos,NNReal.coe_nonneg e.a])
  rw [add_comm] at eq
  have floor : e.a+90000000000000*j.s.high ≤ u := by
    rify at cost gap H pos eq ⊢;linarith only [cost,gap,H,pos,eq]
  obtain ⟨l,start⟩ := exists_add_of_le (show 50000000000000*j.s.high ≤ u by
    rify at floor pos ⊢;linarith only [floor,pos,NNReal.coe_nonneg e.a])
  rw [add_comm] at start
  have broad : Debit.Fjord.Broad j r.o u := by
    intro k site D side
    exact Debit.Peel.across init r site side
      (by rify at floor pos ⊢;linarith only [floor,pos]) eq.symm seen hi byT heat row
  obtain ⟨spent,owners⟩ := Debit.Fjord.stripFree init r eq.symm broad floor start.symm
  obtain ⟨p,⟨lo,top⟩,cohortAt⟩ := nearRow init r eq.symm start.symm floor broad spent
  refine ⟨p,?_,?_,cohortAt,?_,l,lo,fun t d => spent t ⟨d.1,d.2.trans top⟩,owners⟩
  · rify at pos eq top ⊢;linarith only [pos,eq,top]
  · rify at pos eq H lo start ⊢;linarith only [pos,eq,H,lo,start]
  have dry := Shoal.beforeHit (r:=r) (a:=u+9980*j.s.high) (by
    rw [add_assoc,←add_mul];norm_num;exact eq.symm)
  intro i near h left right
  exact dry i near h left (right.trans (add_le_add_left (by
    rify at pos top ⊢;linarith only [pos,top]) _))

/-- For any actual long launch, independently of Prior, obtain a patient
post-strike reading by that launch or a paid cohort just before the strike. -/
theorem choiceAt (init : j.startBirth) (r : Soundings.Row j e)
    (lo : r.z+10000000000000*halfRead j.s ≤ a) (before : a ≤ r.T)
    (entry : Thrust.launchRow j r.o a) (heat : Thrust.hot j r.o a) :
    Post r a ∨ Before r := by
  rcases afterHit init r lo before entry heat with h | ⟨v,seen,hi,byT,hot⟩
  · exact .inl h
  exact .inr (beforeHit init r seen hi byT hot (entry a ⟨le_rfl,le_self_add⟩))

end
end Gacs.Paper.Frontier.Cradle.Glass.Inlet
