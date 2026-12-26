module

public import Gacs.Paper.S17.Relight.SlowGoal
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

/-! §17.2. What is left once a long-lived interior is priced. -/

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



/-- For this dated attempt, either a flank has lost membership
or reached the final age with a failed lip test, or an actual
physical member loss occurs inside. The latter supplies a switch,
not just a prospective death flag. -/
inductive Disruption (e : j.RecoveryWindow) (r : Rims j.s) (v a b u : Time) : Prop
  | flank (fault : ¬e.safeMouth r v a b (chargedEnd j u))
      (gone : ¬e.planted r a (chargedEnd j u))
  | lost (seen : e.planted r a (chargedEnd j u)) (k : ℕ) (l : r.L ≤ k) (h : k < r.R)
      (loss : fell j e.y k (purged j.A u) (chargedEnd j u))

/-- All admissible long attempts are interrupted. Every short
attempt must also incur a measured event. A single physical cause
may witness multiple failures. No independent trials are assumed. -/
def disrupted (e : j.RecoveryWindow) (v a b : Time) :=
  e.nearEdge ∨ ((∃ r, e.Band r) ∧ ∀ r, e.Lane r →
    (∀ u, v+45490*j.s.high ≤ u → chargedEnd j u ≤ v+60000000*j.s.high →
      e.Disruption r v a b u) ∧
    (∀ n < 1100, e.Event r v a b (slot j v n)))

/-- Positive recovery pin. The original two-dwell conclusion is
required for every remaining near-end or disrupted incident. -/
def settle (e : j.RecoveryWindow) :=
  ∀ {i v a b r}, e.Remaining i v a b r → e.PendingService v a b →
    e.disrupted v a b → e.lit v

end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
