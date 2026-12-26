module

public import Blackout22.Slots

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
open Gacs.Paper.Frontier.Cradle.Glass.Reach (atSide beside approach chooseFar)
variable {D : Bool}

structure Corridor (j : MachineStage g) (o : ℤ) (w E : Time) : Prop where
  area : Coverage (g:=g) j o w E
  floor : 4*j.s.high ≤ w
  spent : Spent (g:=g) j o w E
  clear : Vacant j o w E

namespace Corridor
variable (f : Corridor j o w E)
include f

theorem lane (on : i < j.s.Q)
    (start : w ≤ a) (order : a ≤ t) (stop : t ≤ E) (fee : t ≤ a+5000000000*j.s.high) :
    Lane (g:=g) j o (pitch j o i) a t := by
  have warm : 2*j.s.high ≤ a :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans (f.floor.trans start)
  have span : t ≤ a+reachSpan j.s := by
    refine fee.trans (add_le_add_right ?_ _)
    unfold reachSpan
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast
      (show 5000000000 ≤ 10000000*j.s.Q by have := stockWidth j;omega)) zero_le
  have area := (f.area.paid start stop warm span).check i on (pitch j o i) (by simp)
  exact ⟨sightTests f.area f.floor start order stop _ on,area.1,area.2,
    fun _ date => f.spent _ ⟨start.trans date.1,date.2.trans stop⟩ _,
    fun _ date mem => paid f.clear ⟨start.trans date.1,date.2.trans stop⟩ mem,span⟩

/-- Move to either adjacent pitch inside the colony, including a
move toward a real tip. The adjacent pitch need not be inward. -/
theorem step
    (side : sector j.s o (pitch j o i) D) (on : k < j.s.Q)
    (neighbor : k=i+1 ∨ i=k+1) (start : w ≤ a) (fee : a+5000000000*j.s.high ≤ t)
    (stop : t ≤ E) (home : belonging j.A o (pitch j o i) t) :
    ∃ v ∈ Set.Icc a t, belonging j.A o (pitch j o k) v := by
  obtain ⟨u,date⟩ := exists_add_of_le (le_add_self.trans fee)
  rw [add_comm] at date
  have au := le_of_add_le_add_right (fee.trans date.le)
  have ut : u ≤ t := le_self_add.trans date.ge
  have first := start.trans au
  have bound : t ≤ u+11000000000*j.s.high :=
    date.le.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have room : u+4000000000*j.s.high ≤ t :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans date.ge
  have site := ((atSide j o D i).mp side).1
  obtain ⟨dir,eq,next⟩ := beside j o neighbor
  have L := f.lane site first ut stop date.le
  have R := f.lane on first ut stop date.le
  rw [←eq] at R
  have tests := surveyOfCoverage f.area f.floor f.spent site side first ut stop bound
  have inside (r) (_ : r ∈ Set.Icc u t) (here : belonging j.A o (pitch j o i) r) :
      ¬endCell dir (atCell j.A ⟨pitch j o i,r⟩).toHead := by
    unfold endCell
    rw [pitchIndex here]
    change (i:ℤ) ≠ Twelve.endAddr j.s dir
    cases dir <;> simp [Twelve.endAddr,sign] at next ⊢ <;> omega
  obtain ⟨v,lo,hi,mem,_⟩ := Spine.glimpse tests L R room home inside
  rw [eq] at mem
  exact ⟨v,⟨au.trans (le_self_add.trans lo),hi.trans room⟩,mem⟩


theorem walk
    (src : sector j.s o (pitch j o i) D) (dst : sector j.s o (pitch j o k) D)
    (left : i ≤ k+m) (right : k ≤ i+m) (base : w ≤ a)
    (space : a+(m:Time)*(5000000000*j.s.high) ≤ t)
    (stop : t ≤ E) (home : belonging j.A o (pitch j o i) t) :
    ∃ v ∈ Set.Icc a E, belonging j.A o (pitch j o k) v := by
  induction m generalizing i t with
  | zero =>
    have same : i=k := by omega
    subst k
    exact ⟨t,⟨le_self_add.trans space,stop⟩,home⟩
  | succ m ih =>
    by_cases eq : i=k
    · subst k
      exact ⟨t,⟨le_self_add.trans space,stop⟩,home⟩
    obtain ⟨h,next,side,lt,gt⟩ := approach src dst left right eq
    have on := ((atSide j o D h).mp side).1
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at space
    obtain ⟨v,date,seen⟩ := f.step src on next (base.trans le_self_add) space stop home
    exact ih side lt gt date.1 (date.2.trans stop) seen

/-- Supply only observations away from the strike. The rolling
fronts pay the walk of up to 2000 pitches into the missing collar. -/
theorem carry (X : ℤ) (base : w ≤ a)
    (seen : ∀ i, i < j.s.Q → ∀ D, sector j.s o (pitch j o i) D →
      1000*(j.s.B:ℤ) ≤ |X-pitch j o i| →
      ∃ t ∈ Set.Icc (a+10000000000000*j.s.high) E, belonging j.A o (pitch j o i) t) :
    Sightings j o a E := by
  intro i _ D side
  obtain ⟨k,way,far,left,right⟩ := chooseFar j o X side
  have on := ((atSide j o D k).mp way).1
  obtain ⟨t,date,mem⟩ := seen k on D way far
  refine f.walk way side left right base ?_ date.2 mem
  rw [Nat.cast_ofNat,←mul_assoc]
  norm_num
  exact date.1


end Corridor

end
end Gacs.Paper.Frontier.Cradle.Glass.Blackout
