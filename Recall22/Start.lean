module

public import Gacs.Paper.Frontier.WorkBandAllJobsRetire
public import Recall22.Pin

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


open WorkBand

/-- The initial row cannot contain a marked terminal ancestor. -/
structure Start (j : MachineStage g) (o : ℤ) (t : Time) : Prop where
  row : Nineteen.cohort j.r j.h o t
  young : ∀ i < j.s.Q, (j.data (pitch j o i) t).core.val.doomed = true →
    2*(j.data (pitch j o i) t).core.val.age.val+j.s.Q ≤ 2*j.s.U

theorem below (row : members j.r j.h o t) (young : j.belowAt o (j.s.Q/2) t) :
    Start j o t := by
  refine ⟨row.cohort,?_⟩
  intro i on _
  have q := (stages j.s).1
  have bound := pitch_distance (s:=j.s) (n:=j.s.Q/2) (i:=j.s.Q/2)
    row.2.1 (by omega) i on (by omega) (by omega)
  change 2*(stateRow j.r j.h o t i).age.val+j.s.Q ≤ 2*j.s.U
  unfold Stage.belowAt at young
  omega

theorem at_stamp (last : LastStamp j o c v) : Start j o c := by
  obtain ⟨row,low⟩ := last.stamp.2.1 c le_rfl le_self_add
  apply below row
  change 4*(stateRow j.r j.h o c (j.s.Q/2)).age.val ≤ 3*j.s.Q at low
  have q := (stages j.s).1
  have eq : j.s.stop + 4*j.s.Q = j.s.U := rfl
  unfold Stage.belowAt
  omega

/-- At a preclear date retain the marked age bound even when the row
has crossed a high, until either retirement or a strict new capture. -/
theorem preclear (paid : Preclear j o c t)
    (last : LastStamp j o c v) (start : 4*j.s.high < c) (ct : c ≤ t) (tv : t ≤ v) :
    Start j o t ∨ ∃ l h, FirstHigh j o c l h ∧ h ≤ t := by
  have room := Assembly.receiver.room g
  have low : 2*j.s.high ≤ c :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le) start.le
  obtain ⟨l,eq⟩ := exists_add_of_le low
  rw [add_comm] at eq
  have date := eq.symm
  have prior : l ≤ c := le_self_add.trans date.le
  have small (u : Time) (lo : l ≤ u) (hi : u ≤ c) :=
    last.stamp.2.1 u hi (date.ge.trans (add_le_add_left lo _))
  have space := split_room j.s room
  have q := (stages j.s).1
  have early (u : Time) (lo : l ≤ u) (hi : u ≤ c) : j.openAge o (j.s.Q/2) u := by
    have bound := (small u lo hi).2
    change 4*(stateRow j.r j.h o u (j.s.Q/2)).age.val ≤ 3*j.s.Q at bound
    unfold openAge
    unfold newRange at space
    omega
  by_cases hit : ∃ z ∈ Set.Icc l t, ¬j.belowAt o (j.s.Q/2) z
  case neg =>
    push Not at hit
    have run := paid.strip date last.stamp le_rfl (fun z h => hit z ⟨h.1,h.2.le⟩)
    exact .inl (below (run.rows t ⟨prior.trans ct,le_rfl⟩) (hit _ ⟨prior.trans ct,le_rfl⟩))
  obtain ⟨h,lh,ht,stop,before⟩ := j.find_high (early _ le_rfl prior) hit
  have next : c < h := lt_of_not_ge fun r => stop (early h lh.le r).early
  have run := paid.strip date last.stamp ht before
  have one : l+j.s.high ≤ c := by
    apply le_trans _ date.le
    rw [two_mul]
    exact add_le_add_right le_self_add _
  have time := one.trans next.le
  have lead := run.reached time (early _ le_self_add one) stop
  have size : 400000000 ≤ j.s.plan.R := le_trans (by decide) room
  have b : Stretch j o l h (j.s.Q/2) :=
    ⟨run.localize,size,(small l le_rfl prior).2.opening,time,stop⟩
  by_cases continues : Doom.agreed j o h
  · exact .inr ⟨l,h,⟨date,next,before,stop,lead,b,continues⟩,ht⟩
  have unanimous := trueRetirement (Ribbon.receiver305 g) j b
  have up : j.undoomed o h := fun i on =>
    Bool.eq_false_iff.mpr (fun yes => unanimous (Doom.divide ⟨i,on,yes⟩ continues))
  rcases le_or_gt t (splitEnd j.s h) with short|late
  · have clear := paid.dry date le_rfl
    have clip : Caller.Clip j o l h t (j.s.Q/2) :=
      ⟨room,b.strip,lead,b.late,up,ht,.inl short,j.outer_rim clear,untilEnd b clear⟩
    have alive := clip.alive t ⟨ht,le_rfl⟩
    refine .inl ⟨alive.1,?_⟩
    intro i on flag
    exact False.elim (Bool.noConfusion ((alive.2 i on).symm.trans flag))
  obtain ⟨q,next₁,stop₁,cap⟩ := postCut b room lead (paid.dry date late.le) up
  exact (last.final q (next.trans next₁) ((stop₁.trans_lt late).trans_le tv) cap).elim

end
end Gacs.Paper.Frontier.Cradle.Glass.Recall
