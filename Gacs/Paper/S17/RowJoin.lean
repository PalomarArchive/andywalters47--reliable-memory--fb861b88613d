module

public import Gacs.Paper.S17.DeepHue
public import Gacs.Paper.Frontier.Landing

/-! The physical rule keeps the color of a live cell, and a dormant cell fits by color. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} (j : Stage p d)

theorem fast_hue : Seventeen.fastHue j.A := by
  intro x u t act l m
  exact (j.physical (atTime j.A.h u) x _ act).live_hue l m.1

theorem joins : Seventeen.joins j.A j.portal := fun _ _ _ pv pg ph lat hue fit =>
  (p.fits_iff j.n pv ph).mpr (((p.fits_iff j.n pv pg).mp fit).imp (fun k => ⟨k.1,.inl lat⟩) fun k => k.trans hue)

end
end Gacs.Paper.Frontier.Stage
