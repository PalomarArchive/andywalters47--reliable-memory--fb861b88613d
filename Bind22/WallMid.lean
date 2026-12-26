module

public import Bind22.WallWorn
public import Bind22.SeamGone

/-! `settledMid` for a band at an end of the row whose far part, from the 22nd pitch on, was not struck (`seam_gone`). -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i : ℕ} {b c s v F : Time} {e : j.RecoveryWindow} {r : Rims j.s}

theorem Urgent.mid_shut (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (vs : v+140*j.s.high ≤ s) (Fd : F ≤ dusk55 j v)
    (long : r.L+23 ≤ r.R) (size : r.R ≤ r.L+42) (ends : e.endClear r) : e.settledMid r s F := by
  intro x y sx yF room h full k on
  have cv : c ≤ v := le_self_add.trans (q.land.near.le.trans q.land.drySide.le)
  exact q.seam_gone f init big clear long size ends seen (dusk_room55 j v)
    (cv.trans (le_self_add.trans (vs.trans sx)))
    ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (vs.trans sx))
    h room (yF.trans Fd) full on
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
