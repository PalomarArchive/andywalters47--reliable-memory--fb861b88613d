module

public import Reach22.Meter

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Reach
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

open Spine Spine.Passage Spine.Passage.Chain

variable {E : Time} {D : Bool} {m : ℕ}


theorem atSide (j : MachineStage g) (o : ℤ) (D : Bool) (i : ℕ) :
    sector j.s o (pitch j o i) D ↔ i < j.s.Q ∧
      (if D then (i:ℤ)+200 ≤ Twelve.center j.s else Twelve.center j.s+200 ≤ (i:ℤ)) := by
  constructor
  · rintro ⟨p,eq,on,way⟩
    have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
    have same : (i:ℤ) = p := mul_right_cancel₀ pos.ne' (add_left_cancel eq)
    subst p
    exact ⟨by unfold innerAddr at on;omega,way⟩
  rintro ⟨on,way⟩
  exact ⟨i,rfl,by unfold innerAddr;omega,way⟩

theorem beside (j : MachineStage g) (o : ℤ) (neighbor : k=i+1 ∨ i=k+1) :
    ∃ dir, near j.A (pitch j o i) dir = pitch j o k ∧ (k:ℤ) = i+sign dir := by
  rcases neighbor with rfl|rfl
  · refine ⟨true,?_,by simp [sign]⟩
    rw [offsetPitch]
    simp only [pitch,Nineteen.place,sign,ite_true,Nat.cast_add,Nat.cast_one]
    ring
  refine ⟨false,?_,by simp [sign]⟩
  rw [offsetPitch]
  simp only [pitch,Nineteen.place,sign,Bool.false_eq_true,ite_false,Nat.cast_add,Nat.cast_one]
  ring

namespace Before
variable (f : Before j e c X z x b E)
include f

/-- The front tests move with the observed call. No fixed four-billion
front is used to cover the longer interval. -/
theorem lane (pick : StockEnd j e.x b E q n) (on : i < j.s.Q)
    (start : q+1 ≤ a) (order : a ≤ t) (stop : t ≤ E) (fee : t ≤ a+5000000000*j.s.high) :
    Lane (g:=g) j e.x (pitch j e.x i) a t := by
  have ba := pick.bq.trans (le_self_add.trans start)
  have warm : 2*j.s.high ≤ a :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans (f.floor.trans ba)
  have span : t ≤ a+reachSpan j.s := by
    refine fee.trans (add_le_add_right ?_ _)
    unfold reachSpan
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast
      (show 5000000000 ≤ 10000000*j.s.Q by have := stockWidth j;omega)) zero_le
  have area := (f.area.paid ba stop warm span).check i on (pitch j e.x i) (by simp)
  exact ⟨sightTests f.area f.floor ba order stop _ on,area.1,area.2,
    fun _ date => pick.stop _ ⟨start.trans date.1,date.2.trans stop⟩ _,
    fun _ date mem => f.paid (ba.trans date.1) (date.2.trans stop) mem,span⟩

/-- Move to either adjacent pitch inside the colony, including a
move toward a real tip. The adjacent pitch need not be inward. -/
theorem step (pick : StockEnd j e.x b E q n)
    (side : sector j.s e.x (pitch j e.x i) D) (on : k < j.s.Q)
    (neighbor : k=i+1 ∨ i=k+1) (start : q+1 ≤ a) (fee : a+5000000000*j.s.high ≤ t)
    (stop : t ≤ E) (home : belonging j.A e.x (pitch j e.x i) t) :
    ∃ v ∈ Set.Icc a t, belonging j.A e.x (pitch j e.x k) v := by
  obtain ⟨u,date⟩ := exists_add_of_le (le_add_self.trans fee)
  rw [add_comm] at date
  have au := le_of_add_le_add_right (fee.trans date.le)
  have ut : u ≤ t := le_self_add.trans date.ge
  have first := start.trans au
  have bound : t ≤ u+11000000000*j.s.high :=
    date.le.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have room : u+4000000000*j.s.high ≤ t :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans date.ge
  have site := ((atSide j e.x D i).mp side).1
  obtain ⟨dir,eq,next⟩ := beside j e.x neighbor
  have L := f.lane pick site first ut stop date.le
  have R := f.lane pick on first ut stop date.le
  rw [←eq] at R
  have tests := surveyOfCoverage (f.area.later (pick.bq.trans le_self_add))
    (f.floor.trans (pick.bq.trans le_self_add)) pick.stop site side first ut stop bound
  have inside (r) (_ : r ∈ Set.Icc u t) (here : belonging j.A e.x (pitch j e.x i) r) :
      ¬endCell dir (atCell j.A ⟨pitch j e.x i,r⟩).toHead := by
    unfold endCell
    rw [pitchIndex here]
    change (i:ℤ) ≠ Twelve.endAddr j.s dir
    cases dir <;> simp [Twelve.endAddr,sign] at next ⊢ <;> omega
  obtain ⟨v,lo,hi,mem,_⟩ := Spine.glimpse tests L R room home inside
  rw [eq] at mem
  exact ⟨v,⟨au.trans (le_self_add.trans lo),hi.trans room⟩,mem⟩

end Before
end
end Gacs.Paper.Frontier.Cradle.Glass.Reach
