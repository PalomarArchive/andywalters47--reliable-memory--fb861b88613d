module

public import Gacs.Paper.S17.RidgeHeld
public import Gacs.Paper.S17.RowTone
public import Gacs.Paper.S17.Unbarred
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

/-! §17.2. The surviving lips supply the exterior of the crossing. -/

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
namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s}
include q

/-- The only survival input inside the aligned aperture concerns
actual occupants. Outside, two physical positions suffice. -/
theorem ridge_front (f : funded j.s) (left : 45 ≤ r.L) (right : r.R+45 ≤ j.s.Q)
    (cover : e.contained r)
    {u : Time} (later : v ≤ u)
    (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (seen : e.planted r a (j.warmEnd u r))
    (inside : ∀ n, r.L ≤ n → n < r.R →
      ∀ c, purged j.A u ≤ c → c ≤ j.warmEnd u r → member j.A (Seventeen.baseAt j.A e.y n) c →
      ∀ h, c ≤ h → h ≤ j.warmEnd u r → member j.A (Seventeen.baseAt j.A e.y n) h)
    (ready : ∀ i, i < r.length → workingAt j.A e.y r (purged j.A u) i →
      missingAt j.A e.y r (purged j.A u) i →
      Seventeen.Waiting (A:=j.A) j.portal (r.point j.A e.y i) r.rightward
        (preparedAt j.A (purged j.A u) i) (testedUntil j.A (purged j.A u) i))
    (bids : e.issuing r u) :
    Crossing j.A j.issuer j.portal e.y r (purged j.A u) (j.warmEnd u r) := by
  have lo : a ≤ purged j.A u := le_self_add.trans
    (q.land.near.le.trans (q.land.drySide.le.trans (later.trans le_self_add)))
  have spend : rounds j.A (purged j.A u) r.length ≤ j.warmEnd u r :=
    after_rounds.trans le_self_add
  refine ⟨spend,q.ridge_held f left right cover later last seen inside,
    fun k h out => (seen k ⟨h,out⟩ _ ⟨lo,le_self_add.trans spend⟩).1,
    fun _ => rfl,?_,ready,
    fun _ h hole => q.front_rivals f left right cover
      (q.protected_border f left right cover last seen) later last
      (q.rim_tone cover seen (last.trans q.room.le) (le_self_add.trans
        (q.land.near.le.trans (q.land.drySide.le.trans le_self_add)))) bids
      (q.unbarred_front cover (by omega) (by omega) later last seen) h hole⟩
  intro k h
  obtain ⟨start,paid⟩ := service_time (u:=u) h
  exact q.service_zone ((r.motion h).2.1.trans_le r.inside)
    (later.trans (le_self_add.trans start)) (paid.trans last)
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
