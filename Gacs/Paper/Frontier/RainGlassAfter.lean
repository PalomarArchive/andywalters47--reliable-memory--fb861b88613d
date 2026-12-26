module

public import Gacs.Paper.Frontier.RainGlassAfterGoal
public import Gacs.Paper.Frontier.LiftStore

/-! By the commit date even the germ's Lift encoder is strictly out of work. The gap comes from the charged calendar. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}
theorem after : AfterGoal := by
  intro s r ok funds y same setup
  subst s
  have paid : calendarFee y.setup ≤ y.s.plan.R := by
    rw [setup]
    exact le_trans (by decide : calendarFee 305 ≤ 400000000) funds
  have slot := y.inTime paid
  have l : Start.LiftSlot.cycle y ≤ y.cycle true := by
    simp only [Start.LiftSlot.cycle,Visit.cycle,Visit.runSlice,ite_true]
    omega
  have left := Nat.mul_le_mul_left y.s.next.P l
  have fee : 2*y.s.Q + 3*(shape y.s).duration ≤ y.code := by
    simp only [Visit.code,setup]
    exact Start.LiftSlot.budget ok
  unfold Start.LiftSlot.elapsed Rain.base Level.U Level.stop
  unfold Visit.total Visit.refreshCost Visit.passCost at slot
  have enough : y.code = 347*y.s.Q := by rw [Visit.code,setup]
  omega

end
end Gacs.Paper.Frontier.Cradle.Glass

