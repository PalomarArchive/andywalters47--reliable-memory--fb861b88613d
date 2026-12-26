module

public import Gacs.Paper.S17.Relight.BandOutside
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

/-! §17.2. Positive physical task under the full recovery budget. -/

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



/-- A lost member is a physical switch, preceded by a nonempty
spell of membership. It may have been a member since before the slot. -/
def fell (j : Stage p d) (x : ℤ) (k : ℕ) (s t : Time) :=
  let y := Seventeen.baseAt j.A x k
  ∃ w ∈ Set.Ioc s t, switch j.A.h y w ∧ ¬member j.A y w ∧
    ∃ c, s ≤ c ∧ c < w ∧ ∀ u ∈ Set.Ico c w, member j.A y u

/-- Each item names a physical issue still to handle. A suspect
input alone is insufficient for the first case, as is a dying bit
without an actual loss for the second. The last three are only
needed while the band has retained its members. -/
inductive Cost (e : j.RecoveryWindow) (r : Rims j.s) (v a b u : Time) : Prop
  | face (bad : ¬e.safeMouth r v a b (j.warmEnd u r))
      (out : ¬e.planted r a (j.warmEnd u r))
  | death (out : e.planted r a (j.warmEnd u r))
      (k : ℕ) (l : r.L ≤ k) (h : k < r.R)
      (loss : fell j e.y k (purged j.A u) (j.warmEnd u r))
  | line (out : e.planted r a (j.warmEnd u r))
      (stay : Chain.stays j e.y r (purged j.A u) (j.warmEnd u r))
      (issue : ¬j.inherited e.y r (purged j.A u) (j.warmEnd u r))
  | bid (out : e.planted r a (j.warmEnd u r))
      (stay : Chain.stays j e.y r (purged j.A u) (j.warmEnd u r))
      (issue : Chain.LostBid j e.y r (purged j.A u) (j.warmEnd u r))
  | seam (out : e.planted r a (j.warmEnd u r))
      (stay : Chain.stays j e.y r (purged j.A u) (j.warmEnd u r))
      (issue : ¬j.seams e.y u r)

/-- A width-21 interior band is sufficient even if it extends
beyond the hits. The same persistent obstruction can be counted
in several slots. A death itself cannot, as dates are disjoint. -/
def due (e : j.RecoveryWindow) (v a b : Time) :=
  e.nearEdge ∨ ((∃ r, e.Band r) ∧
    ∀ r, e.Lane r → ∀ n < 1100, e.Cost r v a b (slot j v n))

/-- Positive recovery task. Frontier.relight via GTargets.recovery.
For an actual strike remaining after the initial reductions, supply
two dwells for an end hit or sustained costs across all bands and
slots. Missing work is to obtain those dwells for each remaining
case. No assumption that any attempt succeeds here. -/
def delayed (e : j.RecoveryWindow) :=
  ∀ {i v a b r}, e.Remaining i v a b r → e.PendingService v a b →
    e.due v a b → e.lit v

/-- Only actual survival matters in the service argument. The rear
ownership, stale bid and seam tests remain to be discharged. -/
def LiveGoal : Prop :=
  ∀ {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
    {i : ℕ} {v a b : Time} {r : Rims j.s} {n : ℕ},
    e.Urgent i v a b → funded j.s → j.startBirth → 400000000 ≤ p.plan.R →
    e.Lane r → n < 1100 →
    let u := slot j v n
    e.planted r a (j.warmEnd u r) →
    Chain.stays j e.y r (purged j.A u) (j.warmEnd u r) →
    j.inherited e.y r (purged j.A u) (j.warmEnd u r) →
    ¬Chain.LostBid j e.y r (purged j.A u) (j.warmEnd u r) →
    j.seams e.y u r → e.lit v
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
