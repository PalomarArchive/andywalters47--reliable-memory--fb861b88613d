module

public import Debit22.Count

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Debit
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


variable {m : ℕ} {S : Finset ℕ}

def NoLoss (j : MachineStage g) (o : ℤ) (t : Time) :=
  ∀ i u v, t ≤ u → u ≤ t+3014000000000*j.s.high → ¬Loss j o i u v

theorem NoLoss.clean (no : NoLoss j o w) : ¬ExitIn j o w := by
  rintro ⟨y,u,t,range,event⟩
  obtain ⟨i,site,rfl⟩ := Cradle.Splice.spot event.here
  exact no i u t range.1 range.2 ⟨site,event.called,event.here,event.gone,event.ending,event.doomed⟩

structure Launch (j : MachineStage g) (o : ℤ) (w a : Time) : Prop where
  start : w+6600000000*j.s.high ≤ a
  stop : a ≤ w+87000000000000*j.s.high
  first : ∀ v ∈ Set.Icc a (a+3*j.s.high), Nineteen.cohort j.r j.h o v
  quiet : ∀ i u v, a ≤ u → u ≤ a+10*j.s.high → ¬Loss j o i u v

namespace Survey
variable (f : Survey j e c X z x b q n)
include f

theorem findWindow (from₀ : q+1 ≤ w) (within : w ≤ b+66000000000000*halfRead j.s) :
    ∃ t, w ≤ t ∧ t ≤ w+84000000000000*j.s.high ∧ NoLoss j e.x t := by
  let start := fun k : ℕ => w+(k:Time)*(4000000000000*j.s.high)
  have size := Blank.room j
  have pos := Damage.positive j.s
  by_contra absent
  have count (k : ℕ) (bound : k ≤ 22) : ∃ S, Records j e.x b q (start k) S ∧ S.card = k := by
    induction k with
    | zero => exact ⟨∅,by intro i site; simp at site, rfl⟩
    | succ k ih =>
      obtain ⟨S,old,total⟩ := ih (by omega)
      have lo : w ≤ start k := le_self_add
      have hi : start k ≤ w+84000000000000*j.s.high := by
        have scale : (k:Time) ≤ 21 := by exact_mod_cast (show k ≤ 21 by omega)
        have charge := mul_le_mul_of_nonneg_right scale (show 0 ≤ 4000000000000*j.s.high from zero_le)
        unfold start
        rify at charge ⊢;linarith only [charge]
      have lost : ¬NoLoss j e.x (start k) := fun no => absent ⟨start k,lo,hi,no⟩
      unfold NoLoss at lost
      push Not at lost
      obtain ⟨i,u,v,first,last,event⟩ := lost
      have next : start (k+1) = start k+4000000000000*j.s.high := by
        unfold start;push_cast;ring
      have done : v ≤ start (k+1) := by
        have short : v < u+j.s.high := event.read.short
        rify at short last next pos ⊢;linarith only [short,last,next,pos]
      have late : u ≤ b+70000000000000*halfRead j.s := by
        rify at size pos last hi within ⊢
        linarith only [size,pos,last,hi,within]
      obtain ⟨T,new,number⟩ := f.extend old event first (from₀.trans (lo.trans first)) late done
      exact ⟨T,new,by omega⟩
  obtain ⟨S,old,total⟩ := count 22 le_rfl
  have cap := f.capacity old
  omega

theorem launch (from₀ : q+1 ≤ w) (within : w ≤ b+66000000000000*halfRead j.s) :
    ∃ a, Launch j e.x w a := by
  obtain ⟨t,wt,tw,window⟩ := f.findWindow from₀ within
  have size := Blank.room j
  have pos := Damage.positive j.s
  have after := (add_le_add_left (le_max_right _ _) _).trans f.chosen.after
  have base : z+250000*j.s.high ≤ t :=
    after.trans (le_self_add.trans (from₀.trans wt))
  have floor : 4*j.s.high ≤ t :=
    (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 250000) zero_le).trans (le_add_self.trans base)
  have warm : z+50*j.s.high ≤ t :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans base
  have space : t+3014000000000*j.s.high ≤ e.v := by
    apply le_trans _ f.budget.1.le
    rify at tw within size pos ⊢;linarith only [tw,within,size,pos]
  have band : PaidBand (g:=g) j e.x t e.v := by
    refine ⟨f.route.area.later warm,e.cap.1.2.2,floor,?_,space,?_⟩
    · exact fun _ date => f.chosen.stop _ ⟨from₀.trans (wt.trans date.1),date.2⟩
    exact fun _ date _ mem => paid_if_no_exit window.clean date mem
  obtain ⟨a,first,last,row⟩ := band.cohort
  refine ⟨a,(add_le_add_left wt _).trans first,?_,row,?_⟩
  · rify at last tw pos ⊢;linarith only [last,tw,pos]
  intro i u v early late
  apply window i u v (le_self_add.trans (first.trans early))
  rify at last late pos ⊢;linarith only [last,late,pos]

end Survey
end
end Gacs.Paper.Frontier.Cradle.Glass.Debit
