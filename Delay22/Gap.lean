module

public import Delay22.Slow

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Delay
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
open Blank


/-- The upper factor uses the call count of section 11. Convert
it to ages before adding the one extra RQ. -/
theorem upper (j : MachineStage g) : j.s.next.high ≤ 133*cycleCost j := by
  have fit := (Eleven.period_factors j.s.plan.large j.s.n).2
  rw [Twelve.elapsed] at fit
  change _ = 132*j.s.U + j.s.plan.R*j.s.Q at fit
  have p : 0 < j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
  have scale : j.s.plan.R*j.s.Q ≤ Wake.scale j.s :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ p)
  have cap : Wake.scale j.s ≤ j.s.U := by
    have compute := Wake.computeScale j.s
    have spare := Glass.half j.s
    omega
  have bound : Eleven.hiFactor j.s.plan.R j.s.n ≤ 133*j.s.U := by omega
  change (Eleven.upper j.s.plan.R (j.s.n+1):Time) ≤ 133*((j.s.U:Time)*j.s.high)
  rw [Eleven.upper,Nat.cast_mul,mul_comm (Eleven.upper j.s.plan.R j.s.n:Time),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound) zero_le

/-- The same bound on the first high works at any qualifying gap,
without the existence of a later owner. -/
theorem gap_high (dawn : ¬Dawn j e)
    (last : LastStamp j e.x c e.v) (hit : Hit j e.x c e.v X z)
    (cr : c ≤ r) (gap : GapDates j e.x r e.v)
    (close : 16*r ≤ 16*z+halfRead j.s) :
    ∃ l h, FirstHigh j e.x c l h ∧ c+130*cycleCost j ≤ h ∧ h ≤ r+halfRead j.s := by
  have paid : RetirementHit j e.x c r e.v :=
    Classical.byContradiction fun no => dawn ⟨c,X,z,r,last,hit,cr,gap,close,no⟩
  obtain ⟨l,h,first,stop,_⟩ := paid
  exact ⟨l,h,first,slow first,stop⟩

theorem gap_cost (dawn : ¬Dawn j e)
    (last : LastStamp j e.x c e.v) (hit : Hit j e.x c e.v X z)
    (cr : c ≤ r) (gap : GapDates j e.x r e.v)
    (close : 16*r ≤ 16*z+halfRead j.s) : c+130*cycleCost j ≤ r+halfRead j.s := by
  obtain ⟨_,_,_,first,stop⟩ := gap_high dawn last hit cr gap close
  exact first.trans stop

/-- Three M before the owner, the entire open two-M window is
inside the owner's physical exclusion interval. -/
theorem gap_before (last : LastStamp j o c t) (owner : LastOwner (g:=g) j o x b t)
    (cb : c < b) : ∃ r, c ≤ r ∧ GapDates j o r t ∧ r+3*halfRead j.s = b := by
  have on : 0 < j.s.Q := by have := stockWidth j;omega
  have far : c+600*halfRead j.s < b := by
    by_contra! near
    exact owner.1.2 _ c cb (by rw [mul_assoc];exact near)
      (Sprout.stamped last.stamp.1.2.2 on)
  have size := Span.wide j
  have pos := Damage.positive j.s
  have fee : c+3*halfRead j.s ≤ b :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans far.le
  obtain ⟨r,eq⟩ := exists_add_of_le (le_add_self.trans fee)
  rw [add_comm] at eq
  have cr : c ≤ r := le_of_add_le_add_right (fee.trans eq.le)
  have endAt : r+Nineteen.lookback j.s < b := by
    rw [Nineteen.two_halves]
    rify at eq size pos ⊢
    linarith only [eq,size,pos]
  refine ⟨r,cr,⟨last.recent.trans (add_le_add_left cr _),endAt.le.trans owner.2.1,?_⟩,eq.symm⟩
  intro p start stop cand
  apply owner.1.2 _ p (stop.trans endAt) _ (Sprout.stamped cand.2.2 on)
  rw [mul_assoc]
  change b ≤ p+600*halfRead j.s
  rify at eq start size pos ⊢
  linarith only [eq,start,size,pos]

end
end Gacs.Paper.Frontier.Cradle.Glass.Delay
