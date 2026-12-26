module

public import Bind22.WallCause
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

/-! What `calm` needs: no band member reaches the age U-2Q in the window. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w x z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

/-- If no band member has the age U-2Q between dawn and T, every refill of the band lost by T is unforged. -/
theorem wall_calm_of_ages (f : funded j.s)
    (ages : ∀ k y, r.L ≤ k → k < r.R → dawn j v ≤ y → y ≤ T → member j.A (Seventeen.baseAt j.A e.y k) y →
      (j.A.F (j.h (Seventeen.baseAt j.A e.y k) y)).age.val ≠ j.s.U-2*j.s.Q)
    (kl : r.L ≤ k) (kr : k < r.R) (hw : w ≤ T) (h : e.Refill v k a t w) : h.unforged := by
  intro z hz bad
  obtain ⟨dir,u,born⟩ := h.born
  have zw : z ≤ w := hz.2.trans h.act.before.le
  have off : ∀ y ∈ Set.Icc a z,
      (j.A.F (j.h (Seventeen.baseAt j.A e.y k) y)).age.val ≠ j.s.U-2*j.s.Q :=
    fun y hy => ages k y kl kr (h.after.le.trans hy.1) ((hy.2.trans zw).trans hw)
      (h.run.live y ⟨hy.1,hy.2.trans hz.2⟩)
  have first := doom_run (h.run.until hz.1 hz.2) off bad.1 bad.2
  exact born_unforged f born.born (h.run.live a ⟨le_rfl,h.run.first⟩) first
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
