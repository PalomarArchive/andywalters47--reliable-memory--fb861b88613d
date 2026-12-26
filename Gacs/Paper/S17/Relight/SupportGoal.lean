module

public import Gacs.Paper.S17.Relight.Lasting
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

/-! §17.2. Pin for backing an exposed donor from the real Watch-depth reads. -/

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



/-- A member has entered at a site where none was present on the
post-purge observation. This includes a genuine healing grant. -/
def arrival (e : j.RecoveryWindow) (r : Rims j.s) (a b : Time) :=
  ∃ k, r.L ≤ k ∧ k < r.R ∧ ¬member j.A (Seventeen.baseAt j.A e.y k) a ∧
    ∃ t ∈ Set.Ioc a b, member j.A (Seventeen.baseAt j.A e.y k) t

/-- §17.2 → GTargets.service → relight. In a retained interior
band without new members, a working donor with a missing target
already has its rear. The exposed donor must have survived a
Purge cycle before its turn. Watch-depth at a non-purging read
gives real earlier meetings that Lasting.Target carries forward.
This removes the old link test from stationary bands. Other
inputs are actual retention, early birth, exterior cover, competing
bids, contact across a final seam, changing bands and end hits. -/
def SupportGoal : Prop :=
  ∀ {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
    {i : ℕ} {v a b u : Time} {r : Rims j.s},
    e.Urgent i v a b → funded j.s → j.startBirth → 400000000 ≤ p.plan.R →
    e.Lane r → v+45490*j.s.high ≤ u → j.warmEnd u r ≤ v+60000000*j.s.high →
    e.planted r a (j.warmEnd u r) →
    Retained j.A e.y (purged j.A u) (j.warmEnd u r) →
    ¬e.arrival r (purged j.A u) (j.warmEnd u r) →
    j.inherited e.y r (purged j.A u) (j.warmEnd u r)
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
