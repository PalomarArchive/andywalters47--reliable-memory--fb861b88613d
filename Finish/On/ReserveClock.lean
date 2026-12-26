module

public import Finish.RowOn
public import Finish.On.WholeRead

/-! CLAUDE_1, 23 December 2026. ReserveClock with the clocks read in the present window. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

def beforeEndOn (j : Stage p d) (x : ℤ) (i : ℕ) (t : Time) :=
    (stateRow j.r j.h x t i).age.on + 6*j.s.Q < j.s.U

/-- The six-Q stopping point comes strictly before the old
one-Q stopping point in each work period. -/
theorem beforeEndOn.below (q : j.beforeEndOn x i t) : j.belowAtOn x i t := by
  unfold beforeEndOn at q
  unfold belowAtOn
  omega

end Stage

end
end Gacs.Paper.Frontier
