module

public import Gacs.Paper.S17.Relight.SlowUse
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

/-! §17.2. Pin the remaining obligation to actual member loss. -/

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



/-- No age bound or timer condition. A site is allowed to
carry a correction across age zero while it remains a member. -/
def exterior (e : j.RecoveryWindow) (r : Rims j.s) (a t : Time) :=
  ∀ k, flank (j:=j) r k →
    ∀ u ∈ Set.Icc a t, member j.A (Seventeen.baseAt j.A e.y k) u

/-- §17.2 → GTargets.survival → relight. Use only actual member
retention on both sides. In particular no direction or age test
at a lip, including on an early strike. Only the true colony ends
need a clock estimate. Still to handle are actual loss, on either
side or inside, or an end strike. -/
def HoldGoal : Prop :=
  ∀ {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
    {i : ℕ} {v a b u : Time} {r : Rims j.s},
    e.Urgent i v a b → funded j.s → j.startBirth → 400000000 ≤ p.plan.R →
    e.Lane r → v+45490*j.s.high ≤ u → chargedEnd j u ≤ v+60000000*j.s.high →
    e.exterior r a (chargedEnd j u) →
    Chain.stays j e.y r (purged j.A u) (chargedEnd j u) → e.lit v

end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
