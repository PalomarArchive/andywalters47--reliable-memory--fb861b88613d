module

public import Cont.Clock

/-! The local law is not empty: each clean occupied input has an output which obeys it. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control Gap15
open Ten (Input Rob)
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {i : Input (Control.S s)}

/-- The candidate update. -/
def update' (i : Input (Control.S s)) : Control.D s :=
  if (edit' i).kind = .vac then blankData s else {assembled i (edit' i) with req := request' i}

theorem update_kind : (update' i).kind = (edit' i).kind := by
  unfold update'
  split
  · rename_i h; exact h.symm
  · rfl

end
end Gacs.Paper.SteadyBirth
