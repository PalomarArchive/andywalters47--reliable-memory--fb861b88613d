module

public import Gacs.Paper.Frontier.DuetPastGoal

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

/-- The cut was undamaged in the direct guard and the late
strike precludes a second, earlier island. -/
theorem past : PastGoal := by
  intro g j e wet init later
  obtain ⟨t,ht,y,hit⟩ := later
  constructor
  · intro w before bad
    have cap := Post.firstCut (Ribbon.receiver305 g) j e (Assembly.receiver.room g) init
    have clean := cap.1.2.1
    have close := (abs_lt.mp (Twenty.brief j.r j.h e.openAt ⟨y,hit⟩ bad)).2
    obtain ⟨z,dir⟩ := bad
    apply clean z dir.1 w (before.trans le_self_add) _ dir.2.2
    have fee (h : Time) : 15*h ≤ Fifteen.splitT Fifteen.paidIsland h := by
      have p : Fifteen.splitN Fifteen.paidIsland = 19668 := by decide
      have b : Twelve.p₂ = 2838 := rfl
      rw [Fifteen.splitT,tau,p,b,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
    refine lt_of_lt_of_le (ht.trans ?_) (add_le_add_right (fee j.s.high) w)
    rw [← NNReal.coe_lt_coe]
    push_cast
    linarith only [close]
  intro z w before bad
  have close := (abs_lt.mp ((wide e wet).2 y t hit z w bad).2).2
  have order := before.trans_lt ht
  rw [← NNReal.coe_lt_coe] at order
  push_cast at order
  linarith only [order,close]

/-- Use the physical sparse comparison before and after one strike. -/
theorem firstHome : FirstHomeGoal := by
  intro g j e s r z p first next
  exact transport first next 1

#print axioms past
#print axioms firstHome

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

