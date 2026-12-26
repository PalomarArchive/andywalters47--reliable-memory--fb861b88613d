module

public import Gacs.Paper.S17.RivalSealed
public import Gacs.Paper.S17.ApertureRecover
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

/-! §17.2 → §20.2. Only the exterior loss and final clock contact remain after a fully empty interior test. -/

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

/-- Under the late, interior shape with no pre-existing
members, actual grants pay all internal service requirements.
The two remaining assumptions concern the exterior's third loss
and the final clock contact across the gap. -/
theorem empty_lit (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (shape : e.Rising r v b)
    (edge : e.noThird r v a b (j.warmEnd (v+45490*j.s.high) r))
    (empty : ∀ n, r.L ≤ n → n < r.R →
      ¬member j.A (Seventeen.baseAt j.A e.y n) (purged j.A (v+45490*j.s.high)))
    (meet : j.seams e.y (v+45490*j.s.high) r) : e.lit v := by
  have l : 0 < r.L := lt_of_lt_of_le (by decide) shape.L
  have h : r.R < j.s.Q := by have := shape.R;omega
  obtain ⟨short,last⟩ := q.middle_dates l h
  have seen := q.held_by_edge f shape short last edge
  have requests := q.automatic_rivals f init big shape le_rfl short last seen empty
  exact q.served f init big shape (q.cleared_service f init big shape le_rfl short last
    edge empty requests meet)
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
