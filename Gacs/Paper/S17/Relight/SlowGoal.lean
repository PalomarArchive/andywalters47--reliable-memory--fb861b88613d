module

public import Gacs.Paper.S17.Relight.EventUse
public import Gacs.Paper.S17.LayerClock
public import Gacs.Paper.S17.LipMeter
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

/-! §17.2. Two inward advances charged to long exposure. -/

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



/-- Eleven adjacent advances from either rim cover any width up to
21. One more interval pays for all final contacts at once. -/
def chargedEnd (j : Stage p d) (u : Time) : Time :=
  purged j.A u + 38403643*j.s.high

/-- §17.2 → GTargets.service → relight. The outside flanks stay
in the original period. Inside, an actual member may arrive at
any date and can have arbitrary history before the service band.
Prove the two-dwell row without assuming bids, grants or any
meetings. Remaining for the field are the survival hypotheses,
or recovery despite actual deaths, and end strikes. -/
def SlowGoal : Prop :=
  ∀ {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
    {i : ℕ} {v a b u : Time} {r : Rims j.s},
    e.Urgent i v a b → funded j.s → j.startBirth → 400000000 ≤ p.plan.R →
    e.Lane r → v+45490*j.s.high ≤ u → chargedEnd j u ≤ v+60000000*j.s.high →
    e.planted r a (chargedEnd j u) →
    Chain.stays j e.y r (purged j.A u) (chargedEnd j u) → e.lit v

end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
