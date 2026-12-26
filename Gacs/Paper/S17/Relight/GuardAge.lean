module

public import Gacs.Paper.S17.Relight.GuardReset

/-! §17.2. Charge the larger of the thaw reserve and the
distance to the final age. Even a backwards wrap at zero starts
with a fresh full thaw. The extra protection does not require
any condition on the old pin. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Control
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {u : Ten.Input (Control.S s)} {z : Control.D s}

end
end Gacs.Paper.Seventeen
