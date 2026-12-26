module

public import Gacs.Paper.S17.RivalRight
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

/-! §17.2. Both fields at the opposing lip are supplied by the exterior survival test. -/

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

/-- Include one upper dwell before the first possible
activation, since a grant inspects its donor at the previous
read rather than at the later installation. -/
theorem right_lip {u : Time} (f : funded j.s)
    (shape : e.Rising r v b) (later : v ≤ u)
    (last : t ≤ v+60000000*j.s.high) (seen : e.planted r a t) :
    Chain.rightLip j e.y r (purged j.A u) t := by
  intro w lag stop
  have prev : a+j.s.high ≤ b := by
    have early : j.s.high ≤ 2*j.s.high := by rw [two_mul];exact le_self_add
    exact (add_le_add_right early a).trans q.land.near.le
  have aw : a ≤ w := le_of_add_le_add_right
    (prev.trans (q.land.drySide.le.trans (later.trans (le_self_add.trans lag.le))))
  have on : r.R < j.s.Q := by have := shape.R;omega
  have held := q.standing shape.cover ⟨on,.inr le_rfl⟩
    ⟨aw,stop.trans (last.trans q.room.le)⟩
    (fun i g z date => seen i g z ⟨date.1,date.2.trans stop⟩)
  exact ⟨held.live w ⟨aw,le_rfl⟩,q.still_at f on held⟩
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
