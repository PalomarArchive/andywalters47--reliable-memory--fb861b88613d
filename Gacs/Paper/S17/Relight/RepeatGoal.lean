module

public import Gacs.Paper.S17.Relight.CensusUse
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

/-! §17.2. §17.2. Charge losses beyond the original flanks to repeated departures. -/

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

namespace RecoveryWindow
variable {e : j.RecoveryWindow}



namespace Spread
variable {u w z : Time} {dir : Bool} {n : ℕ}


/-- Two real member departures at one unstruck pitch before the
clearance date. The interval endpoint belongs only to the first. -/
def twice (e : j.RecoveryWindow) (v a : Time) :=
  ∃ m < j.s.Q, ¬e.scar m ∧ ∃ u, fell j e.y m a u ∧ fell j e.y m u (start j v)

/-- §17.2 → GTargets.census → relight. In a mature interior
incident a dense cluster alone need not disable recovery. This
route needs either a repeated unstruck loss before clearance or a
late correctly addressed loss to remain open. No assumptions on
the number or location of first losses. -/
def RepeatGoal : Prop :=
  ∀ {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
    {i : ℕ} {v a b : Time} {r : Rims j.s}, e.Urgent i v a b →
    funded j.s → j.startBirth → 400000000 ≤ p.plan.R →
    e.Rising r v b → ¬twice e v a → ¬late e v → e.lit v

end Spread
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
