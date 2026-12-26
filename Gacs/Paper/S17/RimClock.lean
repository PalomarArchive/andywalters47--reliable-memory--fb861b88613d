module

public import Gacs.Paper.S17.SlicePaid
public import Gacs.Paper.Frontier.Service

/-! G → F. Transfer the measured short-interval theorem to every physical stage of the amplifier. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- The actual table and the printed member clock, with the
charged 14.22 release, supply the priced slice. No conditional
claim about the rate of age advance is needed at a period cut. -/
theorem slice_bound (f : Gap15.funded j.s) : Locus.sliceBound j.A :=
  Locus.bounds (j.protocol f) j.writes j.clearClock j.orders

end Stage

end
end Gacs.Paper.Frontier
