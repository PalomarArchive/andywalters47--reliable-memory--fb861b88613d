module

public import Gacs.Paper.Frontier.RainGlassGoal

/-! The full caller has no hidden arbitrary bits at unallocated positions. Its sampled colour is the colour of the actual live record. -/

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

theorem color : ColorGoal := by
  intro P n arg on
  cases n with
  | zero =>
    have clear : arg.center.2 = false := by
      apply Bool.eq_false_iff.mpr
      intro bad
      erw [Tower.cell,ite_eq_left bad] at on
      exact on.1 rfl
    erw [Tower.cell,clear]
    rfl
  | succ n => rfl

theorem fill : FillGoal := by
  intro P n y k big
  cases n with
  | zero =>
    rw [Caller.bank]
    split
    · rfl
    exact dite_eq_right big.not_gt
  | succ n => exact dite_eq_right big.not_gt

theorem unallocated (x : Ten.Input View) (o : Orders) (high : Live.Ribbon.count ≤ k) :
    weave x o k = false := by
  have off : Live.Ribbon.stored k = false := by
    unfold Live.Ribbon.stored
    apply decide_eq_false
    unfold Slot.boxes Live.Ribbon.count at *
    omega
  simp [weave,off]

end
end Gacs.Paper.Frontier.Cradle.Glass

