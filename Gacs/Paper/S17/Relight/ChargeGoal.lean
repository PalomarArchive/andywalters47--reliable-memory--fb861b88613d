module

public import Gacs.Paper.S17.Relight.CrestGoal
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

/-! §17.2. Keep the retirement case visible at the physical loss. -/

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



/-- A supported pitch away from the opening can only leave at
doomed Finish. On the two facing pitches include expedited Purge
of a late doomed member and the last call of a hot, exposed Die. -/
def chargedFace (r : Rims j.s) (k : ℕ) (z : Ten.Input (Control.S j.s)) :=
  (Control.ending z ∧ (Control.cells z).center.doomed = true) ∨
  ∃ dir, mouth (j:=j) r k dir ∧
    z.center.2.death.dying = true ∧ z.center.2.death.wait.val = 1 ∧
    (((Control.cells z).center.doomed = true ∧
      j.s.U-2*j.s.Q < (Control.cells z).center.age.val ∧ Control.purgeHere z) ∨
      (z.center.2.decaying = true ∧ Control.unsheltered (Control.cells z) dir))

/-- First physical loss, at a switch after the initial guarantee.
The complete exterior still belongs to the old row at the read. -/
def firstCharge (e : j.RecoveryWindow) (r : Rims j.s) (v a t : Time) :=
  ∃ k, flank (j:=j) r k ∧ ∃ w ∈ Set.Ioc (v+109*j.s.high) t,
    let y := Nineteen.place j.s e.y k
    switch j.A.h y w ∧ ¬member j.A y w ∧
    (∀ n, flank (j:=j) r n → ∀ c ∈ Set.Ico a w,
      member j.A (Nineteen.place j.s e.y n) c) ∧
    ∃ u, a+42*j.s.high ≤ u ∧ e.exterior r a u ∧ PhysicalRead j.A y u w ∧
      chargedFace (j:=j) r k (j.readControl y u)

/-- GTargets.survival → relight. Exclude only actual, priced
departures or give recovery through them. End strikes remain open. -/
def ChargeGoal : Prop :=
  ∀ {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
    {i : ℕ} {v a b u : Time} {r : Rims j.s},
    e.Urgent i v a b → funded j.s → j.startBirth → 400000000 ≤ p.plan.R →
    e.Lane r → v+45490*j.s.high ≤ u → chargedEnd j u ≤ v+60000000*j.s.high →
    ¬e.firstCharge r v a (chargedEnd j u) →
    Chain.stays j e.y r (purged j.A u) (chargedEnd j u) → e.lit v

/-- Every long opening suffers a genuine loss on the exterior
or a dated loss during interior service. No expiry of a proof's
clock margin, unpaid offer or isolated age jump qualifies. -/
def chargedLosses (e : j.RecoveryWindow) (v a : Time) :=
  ∀ r, e.Lane r → ∀ u, v+45490*j.s.high ≤ u →
    chargedEnd j u ≤ v+60000000*j.s.high →
      e.firstCharge r v a (chargedEnd j u) ∨
      ∃ k, r.L ≤ k ∧ k < r.R ∧ fell j e.y k (purged j.A u) (chargedEnd j u)

/-- Supply the same two-dwell observation in the remaining cases.
The earlier disruption and event facts remain available. -/
def relink (e : j.RecoveryWindow) :=
  ∀ {i v a b r}, e.Remaining i v a b r → e.PendingService v a b →
    e.disrupted v a b → (e.nearEdge ∨ e.chargedLosses v a) → e.lit v
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
