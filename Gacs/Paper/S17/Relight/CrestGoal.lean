module

public import Gacs.Paper.S17.Relight.HoldUse
public import Gacs.Paper.S17.Relight.SlowLink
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

/-! §17.2. Only the two facing pitches need external survival checks. -/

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



/-- A switch losing a facing member after the guaranteed initial
strip. All exterior pitches still belong to the old colony at the
physical read. This includes early hits and the age-zero case. -/
def facingLoss (e : j.RecoveryWindow) (r : Rims j.s) (v a t : Time) :=
  ∃ k, lip (j:=j) r k ∧ ∃ w ∈ Set.Ioc (v+109*j.s.high) t,
    let y := Nineteen.place j.s e.y k
    switch j.A.h y w ∧ ¬member j.A y w ∧
    ∃ u, a ≤ u ∧ e.exterior r a u ∧ PhysicalRead j.A y u w

/-- Positive §17.2 pin for GTargets.survival → Frontier.relight.
A caller supplies no off-face history. An actual loss inside the
band or a facing loss remains to handle, as do end hits. -/
def CrestGoal : Prop :=
  ∀ {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
    {i : ℕ} {v a b u : Time} {r : Rims j.s},
    e.Urgent i v a b → funded j.s → j.startBirth → 400000000 ≤ p.plan.R →
    e.Lane r → v+45490*j.s.high ≤ u → chargedEnd j u ≤ v+60000000*j.s.high →
    ¬e.facingLoss r v a (chargedEnd j u) →
    Chain.stays j e.y r (purged j.A u) (chargedEnd j u) → e.lit v

/-- Every long opening suffers a genuine loss on a facing pitch
or a dated loss during interior service. No expiry of a proof's
clock margin, unpaid offer or isolated age jump qualifies. -/
def losses (e : j.RecoveryWindow) (v a : Time) :=
  ∀ r, e.Lane r → ∀ u, v+45490*j.s.high ≤ u →
    chargedEnd j u ≤ v+60000000*j.s.high →
      e.facingLoss r v a (chargedEnd j u) ∨
      ∃ k, r.L ≤ k ∧ k < r.R ∧ fell j e.y k (purged j.A u) (chargedEnd j u)

/-- Supply the same two-dwell observation in the remaining cases.
The earlier disruption and event facts remain available. -/
def restore (e : j.RecoveryWindow) :=
  ∀ {i v a b r}, e.Remaining i v a b r → e.PendingService v a b →
    e.disrupted v a b → (e.nearEdge ∨ e.losses v a) → e.lit v
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
