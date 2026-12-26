module

public import Gacs.Paper.S17.FinalClimb
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. Restrict a healing failure to measurable incompatibility of the two historical endpoints. -/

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
namespace Chain
open RecoveryWindow
variable {r : Rims j.s} {dir : Bool} {n : ℕ} {u : Time}


namespace Duel
variable (q : Duel j x k a b)
include q

/-- At every time left after the stale read and allowing the
last 80 H for correction plus 266 H for the two non-decay guards, the two shoulders must violate the
ordinary 41-step height bound. -/
theorem excessive (settled : a+2773*j.s.high ≤ u)
    (last : u+80*j.s.high+266*j.s.high ≤ b) :
    41 < |axis (plate j x u (k-20))-axis (plate j x u (k+21))| := by
  have now := q.cannot_fit (u:=u) (le_trans (le_of_eq (by ring)) settled) last
  rw [abs_eq_max_neg]
  by_cases e : axis (plate j x a k) < axis (plate j x a (k+1)) <;>
    simp [up,signed,resolve,e,tooth,add_assoc] at now <;> omega

/-- Any actual disagreement that survives the whole charged
correction interval violates interpolation at one particular
observation, with no guessed orientation or mark values. -/
theorem sample :
    let u := a+2773*j.s.high
    41 < |axis (plate j x u (k-20))-axis (plate j x u (k+21))| := by
  refine q.excessive le_rfl (le_trans ?_ q.period)
  exact le_of_eq (by ring)
end Duel
end Chain
end Stage

end
end Gacs.Paper.Frontier

