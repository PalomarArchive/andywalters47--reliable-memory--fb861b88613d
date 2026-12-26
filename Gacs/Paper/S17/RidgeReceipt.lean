module

public import Gacs.Paper.S17.RidgeTogether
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

/-! §17.2. The restored child had an actual vacant-of-members interval. -/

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
namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s}
include q

/-- A new member outside the original scar arrives after
the first 67 upper periods. The recovery input includes its own
observed latent interval and the whole Watch window from there. -/
theorem late_receipt (f : funded j.s) (g : e.shielded k)
    (late : e.u+800000000020*j.s.high ≤ v)
    {w z : Time} {dir : Bool} (start : b < t)
    (entry : Restored j.A (Nineteen.place j.s e.y k) dir t w z) :
    v+67*j.s.high < t ∧ received j.A (Nineteen.place j.s e.y k) t w dir := by
  let y := Nineteen.place j.s e.y k
  have m := entry.held _ ⟨le_rfl,entry.ordered⟩
  have inactive := (entry.born.issued m (j.protocol f).heal).1
  have prior : ¬member j.A y t := fun p => Kind.noConfusion (inactive.symm.trans p)
  have off : ¬e.earlyPin v b k := fun h => h.1.not_ge
    ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans late)
  have wait₀ : v+67*j.s.high < t := by
    by_contra! before
    exact prior ((q.warm_column f g off).live _ ⟨(q.live g.1 g.2.1).first.trans start.le,before⟩)
  refine ⟨wait₀,⟨entry.before,entry.started,m,?_⟩,t,entry.before,entry.short,entry.born⟩
  intro u lo hi
  unfold member
  rw [entry.born.2.2.2 u ⟨lo,hi⟩]
  exact prior
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
