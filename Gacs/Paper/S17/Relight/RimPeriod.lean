module

public import Gacs.Paper.S17.Relight.GuardSide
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

/-! §17.2. Only the two tips need a quantitative age check. At every other link a period boundary would require a terminal age farther out. Propagate the two tip estimates inwards. -/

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

variable {s : Level}

/-- On a naturally addressed sibling row, two sufficiently early tips
force all the adjacent pairs to be in the same period. -/
theorem rimPeriod {c : ℕ → Cell s} (d : domain true c s.Q)
    (ids : ∀ k < s.Q, (c k).addr.val = (k:ℤ))
    (tips : ∀ k < s.Q, k = 0 ∨ k+1 = s.Q → (c k).age.on+s.Q < s.U-1) :
    onePeriodOn true c s.Q := by
  exact single_by_endsOn d ids fun k on tip => by
    have := tips k on tip
    omega
end Stage

end
end Gacs.Paper.Frontier
