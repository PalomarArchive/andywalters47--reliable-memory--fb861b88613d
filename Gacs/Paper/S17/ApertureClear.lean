module

public import Gacs.Paper.S17.ApertureLayer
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

/-! §17.2 → §20.2. Remove the interior and rear-history requirements when no interior member survives at the service start. -/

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

/-- In a late interior strip without pre-existing members the
actual activation, Watch, Healing, clock and Die tables supply
the continuing membership and all rear links. The conditions
on exterior death, issued requests and the last
meeting remain explicit. -/
theorem cleared_service {u : Time}
    (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (shape : e.Rising r v b) (later : v+45490*j.s.high ≤ u)
    (short : j.warmEnd u r ≤ b+100000*j.s.high) (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (edge : e.noThird r v a b (j.warmEnd u r))
    (empty : ∀ n, r.L ≤ n → n < r.R →
      ¬member j.A (Seventeen.baseAt j.A e.y n) (purged j.A u))
    (requests : e.issuing r u)
    (meet : j.seams e.y u r) : e.Service r v a b u := by
  have seen := q.held_by_edge f shape short last edge
  have inside := (q.after_clear f init big shape later short last seen empty).clear f
  refine q.inherited_service f init big shape later short last edge inside requests ?_ meet
  intro k turn _ _ t _ _ n small _ _ past _
  obtain ⟨m,h,live⟩ := past
  unfold Rims.length at turn
  have bounds : r.L ≤ r.behind k m ∧ r.behind k m < r.R := by
    cases dir : r.rightward <;> simp [Rims.behind,Rims.addr,dir] <;> omega
  exact False.elim (empty _ bounds.1 bounds.2 live)
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
