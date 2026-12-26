module

public import Blank22.Pin
public import Cone22.Result
public import Band21.Result

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Blank
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
def cycleCost (j : MachineStage g) : Time := (j.s.U:Time)*j.s.high

theorem duration (j : MachineStage g) : 132*cycleCost j ≤ j.s.next.high := by
  have fit := (Eleven.large_factors j.s.plan.large j.s.n).2.2.1
  rw [Twelve.elapsed] at fit
  change 132*((j.s.U:Time)*j.s.high) ≤ (Eleven.upper j.s.plan.R (j.s.n+1):Time)
  rw [Eleven.upper,Nat.cast_mul,mul_comm (Eleven.upper j.s.plan.R j.s.n:Time),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 132*j.s.U ≤ _ from fit)) zero_le

theorem reserveCost (j : MachineStage g) : 4000000000*halfRead j.s ≤ cycleCost j := by
  have fee := (Sprout.funds j).cover
  unfold lossJ budgetJ at fee
  rw [show attribUnits=846302829 by decide] at fee
  have fit : 4000000000*j.s.Q ≤ j.s.U := by omega
  change 4000000000*((j.s.Q:Time)*j.s.high) ≤ (j.s.U:Time)*j.s.high
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast fit) zero_le

theorem clockCost (j : MachineStage g) : (j.s.compute:Time)*j.s.low ≤ cycleCost j :=
  mul_le_mul (by exact_mod_cast (show j.s.compute ≤ j.s.U from by have := Glass.half j.s;omega))
    (limits j.s).2.2.2.1 zero_le zero_le

theorem room (j : MachineStage g) : 4000000000000*j.s.high ≤ halfRead j.s := by
  have big := stockWidth j
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 4000000000000 ≤ j.s.Q by omega)) zero_le

theorem bandCharge (j : MachineStage g) (d : Time) : bandEnd j d ≤ d+101*cycleCost j := by
  have span : attribSpan j.s = 846302829*halfRead j.s := by
    have cost : attribSpan j.s = (attribUnits:Time)*j.s.Q*j.s.high := by
      unfold attribSpan destruction tau attribUnits
      push_cast
      ring
    rw [cost,show attribUnits=846302829 by decide]
    unfold halfRead
    push_cast
    ring
  have price : (((100*j.s.U+270:ℕ):Time)*j.s.high) = 100*cycleCost j+270*j.s.high := by
    unfold cycleCost;push_cast;ring
  unfold bandEnd bandStart
  rw [price,span]
  have large := room j
  have fee := reserveCost j
  have pos := Damage.positive j.s
  rify at pos large fee ⊢;linarith only [pos,large,fee]

theorem book_recent (j : MachineStage g) (t : Time) : t ≤ bookStart j t+2*j.s.next.high :=
  le_tsub_add.trans (add_le_add_left (le_max_right _ _) _)

theorem book_floor (j : MachineStage g) (t : Time) : 4*j.s.high < bookStart j t :=
  (mul_lt_mul_of_pos_right (by norm_num : (4:Time) < 200) (Damage.positive j.s)).trans_le
    (le_max_left _ _)

theorem book_cases (j : MachineStage g) (t : Time) :
    bookStart j t = 200*j.s.high ∨ t = bookStart j t+2*j.s.next.high := by
  unfold bookStart
  rcases le_total (t-2*j.s.next.high) (200*j.s.high) with h|h
  · exact .inl (max_eq_left h)
  have lo : 2*j.s.next.high ≤ t := by
    by_contra! small
    rw [tsub_eq_zero_of_le small.le] at h
    exact (mul_pos (by norm_num : (0:Time) < 200) (Damage.positive j.s)).not_ge h
  exact .inr (by rw [max_eq_right h,tsub_add_cancel_of_le lo])
end
end Gacs.Paper.Frontier.Cradle.Glass.Blank
