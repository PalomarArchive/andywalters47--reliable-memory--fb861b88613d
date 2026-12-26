module

public import Cont.Extinct

/-! **No root, no arm.** An arm cell of direction D at a site y counts its distance m to the end of its root row, 1 ≤ m ≤ Q. If for
none of these m an end member stands at the pitch m back, from a date r on, then one lifetime after r no arm cell of direction D
stands at y, on whatever grid. The end member at the pitch m back is a claim of the row with that end. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Ext
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {y : ℤ} {a N n r : ℕ} {D : Bool}

/-- One lifetime of an arm, in dates. -/
def lifetime (j : Stage p d) : ℕ := due j.s.Q (j.s.U-1) j.s.Q*highN j.s+264*(j.s.Q*highN j.s)+267*highN j.s

/-- The pitch m steps back from y, against the direction D. -/
def back (j : Stage p d) (y : ℤ) (D : Bool) (m : ℤ) : ℤ := pt j y (-(sign D*m))

theorem spot_back (k m : ℤ) : spot j (back j y D m) D k = pt j y (sign D*(k-m)) := by
  unfold spot back pt
  ring

theorem spot_home (m : ℤ) : spot j (back j y D m) D m = y := by
  rw [spot_back]
  unfold pt
  ring

end
end Gacs.Paper.SteadyBirth.Ext
