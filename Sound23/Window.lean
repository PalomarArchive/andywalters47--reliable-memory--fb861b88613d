module

public import Wait.Carry
public import Gacs.Paper.Gap15.ClockRefuge

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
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
open Cradle.Glass.Onset (fullHeat bulk grid heated)
open Cradle.Glass.Phase.Flank (P)
variable {g : Goal} {j : MachineStage g} {o : ℤ} {a b t v u w r p q z d s c E T o' : Time}
    {i k n m l : ℕ} {dir : Bool}


/-- Only a site and two dates. All coverage comes from explicit hypotheses. -/
structure LocalWindow (j : MachineStage g) where
  y : ℤ
  a : Time
  v : Time

namespace LocalWindow
variable (e : LocalWindow j)

theorem cone_hit {o edge : Time} (on : k < j.s.Q) (early : o+j.s.high ≤ t) (late : t ≤ edge)
    (bad : ¬guard j.M j.h (Nineteen.place j.s e.y k) t true) :
    ∃ z w, j.strike e.y o edge z w ∧ |z-Nineteen.place j.s e.y k| ≤ 5*(j.s.B:ℤ) := by
  by_contra! none
  apply bad
  apply Fourteen.cover
  rintro w low high ⟨z,side,hit⟩
  change t < w+4*j.s.high at low
  change w ≤ t+3*j.s.high at high
  have close : |z-Nineteen.place j.s e.y k| ≤ 5*(j.s.B:ℤ) := by
    rw [Ten.in_I] at side
    simp only [ite_true,show j.M.B=j.s.B from rfl] at side
    rw [abs_eq_max_neg]
    omega
  apply (none z w _).not_ge close
  have where' := test_band (s:=j.s) (x:=e.y) on (y:=Nineteen.place j.s e.y k) (by simp) close
  have inside := Ten.in_I.mp where'
  simp only [Bool.false_eq_true,ite_false] at inside
  refine ⟨?_,?_,high.trans (add_le_add_left late _),hit⟩
  · unfold Stage.reach
    omega
  rw [show w+4*j.s.high = w+3*j.s.high+j.s.high by ring] at low
  exact lt_of_add_lt_add_right (early.trans_lt low)

theorem two_tests {o : Time} (band : j.protectedBand e.y e.a o e.v)
    {l : ℕ} (left : k < j.s.Q) (right : l < j.s.Q)
    (apart : k+30 ≤ l) (start : o+j.s.high ≤ a) (stop : a ≤ e.v)
    (start' : o+j.s.high ≤ b) (stop' : b ≤ e.v)
    (bad : ¬guard j.M j.h (Nineteen.place j.s e.y k) a true) :
    guard j.M j.h (Nineteen.place j.s e.y l) b true := by
  by_contra fail
  obtain ⟨y,u,first,within⟩ := e.cone_hit (o:=o) left start stop bad
  obtain ⟨z,v,other,near⟩ := e.cone_hit (o:=o) right start' stop' fail
  have close := (j.near_hit band first other).1
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have h : (k:ℤ)+30 ≤ l := by exact_mod_cast apart
  have w := mul_le_mul_of_nonneg_right h pos.le
  rw [add_mul] at w
  unfold Nineteen.place at near within
  rw [abs_le] at near within
  unfold Restore.near at close
  omega

end LocalWindow

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
