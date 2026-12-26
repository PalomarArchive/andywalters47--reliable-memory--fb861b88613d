module

public import Bind22.FlankRole
public import Middle22.Span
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

/-! `Urgent.outer55` from membership alone. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k : ℕ} {a b c t u v x y z T : Time} {e : j.RecoveryWindow} {r : Rims j.s}

section
/-- An outside pitch is a member from dawn to dusk55. -/
theorem Urgent.held_outer (q : e.Urgent i v c b) (seen : e.heldFlanks r c (dusk55 j v)) (on : k < j.s.Q)
    (out : k < r.L ∨ r.R ≤ k) (lo : dawn j v ≤ z) (hi : z ≤ dusk55 j v) :
    member j.A (Seventeen.baseAt j.A e.y k) z := by
  refine seen k ⟨on,out⟩ z ⟨?_,hi⟩
  exact (le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    (le_self_add.trans (dawn_late j v))))).trans lo
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
