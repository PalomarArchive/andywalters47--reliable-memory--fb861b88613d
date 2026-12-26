module

public import Recall22.Start

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Recall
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


structure Schedule (j : MachineStage g) (e : j.New) (c : Time) (X : ℤ)
    (h r z w : Time) : Prop where
  init : j.startBirth
  spent : SpentAfter j e.x e.v
  last : LastStamp j e.x c e.v
  hit : Hit j e.x c e.v X h
  cr : c ≤ r
  gap : GapDates j e.x r e.v
  close : 16*r ≤ 16*h+halfRead j.s
  noRetire : ¬RetirementHit j e.x c r e.v
  no : ¬MarkedReverse j e.x z w
  base : z = max c (h-40*j.s.high)
  start : w = max r h+60000000*j.s.high

namespace Schedule
variable (f : Schedule j e c X h r z w)
include f

theorem cluster : Damage.Cluster j e.x c e.v X h := Damage.cluster_of f.last f.hit

theorem early : h ≤ r+halfRead j.s+29*j.s.high :=
  le_of_not_gt (fun tooLate => f.noRetire (f.cluster.struck f.init f.last f.cr f.gap tooLate))

theorem floor : 4*j.s.high < c := f.cluster.old_enough f.init f.last

theorem prior : c ≤ z := f.base.symm ▸ le_max_left _ _

theorem warm : h+60000000*j.s.high ≤ w := by
  rw [f.start]
  exact add_le_add_left (le_max_right _ _) _

theorem lower : r+60000000*j.s.high ≤ w := by
  rw [f.start]
  exact add_le_add_left (le_max_left _ _) _

theorem near : h+40*j.s.high ≤ z+80*j.s.high := by
  have first : h ≤ z+40*j.s.high := tsub_le_iff_right.mp (by rw [f.base];exact le_max_right _ _)
  rify at first ⊢;linarith only [first]

theorem before : z ≤ h+40*j.s.high := by
  rw [f.base]
  exact max_le (f.hit.2.1.le.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)) (tsub_le_self.trans le_self_add)

theorem between : z ≤ w := f.before.trans ((add_le_add_right
  (mul_le_mul_of_nonneg_right (by norm_num : (40:Time) ≤ 60000000) zero_le) _).trans f.warm)

/-- A high before z must either leave a completely unmarked cohort,
give a strict new capture, or pay the earlier retirement charge. -/
theorem anchor : Start j e.x z := by
  rcases le_or_gt h (c+40*j.s.high) with close|far
  · rw [f.base,max_eq_left (tsub_le_iff_right.mpr close)]
    exact at_stamp f.last
  have low : 40*j.s.high ≤ h := le_add_self.trans far.le
  have eq : z+40*j.s.high = h := by
    rw [f.base,max_eq_right (le_tsub_of_add_le_right far.le)]
    exact tsub_add_cancel_of_le low
  have pos := Damage.positive j.s
  have early := f.early
  have endAt : z ≤ r+halfRead j.s := by
    rify at early eq pos ⊢;linarith only [early,eq,pos]
  have tv := endAt.trans (half_end f.gap)
  have fee : z+20*j.s.high ≤ h := (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans eq.le
  rcases preclear (f.cluster.pre tv fee) f.last f.floor f.prior tv with yes|⟨l,p,first,atZ⟩
  · exact yes
  have zh : z < h := by rify at eq pos ⊢;linarith only [eq,pos]
  exact (f.noRetire ⟨l,p,first,atZ.trans endAt,X,h,f.hit.1,atZ.trans_lt zh,f.hit.2.2⟩).elim

theorem stock : Spent (g:=g) j e.x (traceStart j.s (h+40*j.s.high)) e.v := by
  have old := f.floor.le.trans f.prior
  rw [show 4*j.s.high = 2*j.s.high+2*j.s.high by ring] at old
  obtain ⟨l,eq⟩ := exists_add_of_le (le_add_self.trans old)
  rw [add_comm] at eq
  have low := le_of_add_le_add_right (old.trans eq.le)
  exact spent_from f.cluster.dry f.spent (f.cluster.columns eq.symm f.prior) low eq.symm
    f.before f.near f.anchor.row

theorem short : 8*(w+100000000000000*j.s.high) ≤ 8*z+halfRead j.s := by
  have wide : 160000000000000000*j.s.high ≤ halfRead j.s :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast stockWidth j) zero_le
  have pos := Damage.positive j.s
  have dim := f.near
  have fee := f.close
  rw [f.start]
  rcases le_total r h with hr|hr
  · rw [max_eq_right hr]
    rify at wide pos dim ⊢;linarith only [wide,pos,dim]
  rw [max_eq_left hr]
  rify at wide pos dim fee ⊢;linarith only [wide,pos,dim,fee]

theorem finish : w+100000000000000*j.s.high+10*j.s.high < r+Nineteen.lookback j.s := by
  have wide : 160000000000000000*j.s.high ≤ halfRead j.s :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast stockWidth j) zero_le
  have early := f.early
  have pos := Damage.positive j.s
  rw [f.start,two_halves]
  rcases le_total r h with hr|hr
  · rw [max_eq_right hr]
    rify at wide pos early ⊢;linarith only [wide,pos,early]
  rw [max_eq_left hr]
  rify at wide pos ⊢;linarith only [wide,pos]

theorem budget : w+100000000000000*j.s.high ≤ e.v :=
  le_self_add.trans (f.finish.le.trans f.gap.finish)

end Schedule
end
end Gacs.Paper.Frontier.Cradle.Glass.Recall
