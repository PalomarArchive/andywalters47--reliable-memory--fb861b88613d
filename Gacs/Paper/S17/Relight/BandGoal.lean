module

public import Gacs.Paper.S17.Relight.ScarBand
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

/-! §17.2. Intermediate pin for GTargets.recovery (Frontier.relight). -/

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


/-- A usable service interval after the one strike. No lower bound
on the age of a surviving lip, no width restriction beyond the actual
scar and no vacancy assumption. All five conditions are open on a
general history. Only a genuinely old rear link needs a backing proof. -/
structure Opportunity (e : j.RecoveryWindow) (r : Rims j.s) (a u : Time) : Prop where
  outside : e.planted r a (j.warmEnd u r)
  survival : j.noInterruption e.y (purged j.A u) (j.warmEnd u r) r
  owners : j.inherited e.y r (purged j.A u) (j.warmEnd u r)
  bids : ¬Chain.LostBid j e.y r (purged j.A u) (j.warmEnd u r)
  join : j.seams e.y u r

/-- Positive §17.2 task. From a service opportunity on any interior
scar, recover two dwells. The installation pays for f and big. The
clock caller supplies first birth. The remaining work to relight is to
establish an opportunity, cover interrupted attempts and handle a hit
within 45 positions of an end. -/
def BandGoal : Prop :=
  ∀ {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
    {i : ℕ} {v a b : Time} {r : Rims j.s},
    e.Urgent i v a b → funded j.s → j.startBirth → 400000000 ≤ p.plan.R →
    e.Band r → e.Opportunity r a (v+45490*j.s.high) → e.lit v
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
