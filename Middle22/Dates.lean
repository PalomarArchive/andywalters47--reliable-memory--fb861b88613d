module

public import Mine.TracesTally

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

/-- The last date read below: the end of slot 55, about 3,045,315 dwells after the strike. -/
def lastDate55 {D : Design} {δ : ℝ} (j : Stage D δ) (v : Time) : Time := slot j v 55+3700*j.s.high

theorem last_date55 {D : Design} {δ : ℝ} (j : Stage D δ) (v : Time) :
    lastDate55 j v ≤ v+3070000*j.s.high := by
  unfold lastDate55 RecoveryWindow.slot
  rw [show v+45490*j.s.high+((55:ℕ):Time)*(54475*j.s.high)+3700*j.s.high = v+3045315*j.s.high by
    push_cast; ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
end
end Gacs.Paper.Frontier.GTargets

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n E : ℕ} {a b c g o s t u v w : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

/-- 6500 dwells before the end of slot 55. -/
def dusk55 (j : Stage p d) (v : Time) : Time := v+3038815*j.s.high

theorem dusk_last55 (j : Stage p d) (v : Time) : dusk55 j v+6500*j.s.high = GTargets.lastDate55 j v := by
  unfold dusk55 GTargets.lastDate55 RecoveryWindow.slot
  push_cast; ring
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
