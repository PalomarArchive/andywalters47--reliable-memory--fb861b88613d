module

public import Gacs.Paper.S17.RidgeTimer
public import Gacs.Paper.S17.MarkTrace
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

/-! §17.2. Physical origin of a retained or newly set mark. -/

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

/-- Even a preexisting Decaying bit requires an actual
higher observed load on this landing. The slow marking counter
cannot by itself explain a loss on the planned interior window. -/
theorem ridge_flag (on : k < j.s.Q) (ok : ¬e.scar k)
    (run : MemberRun j.A (Nineteen.place j.s e.y k) b t)
    (short : t ≤ b+100000*j.s.high)
    (hot : j.flagged (Nineteen.place j.s e.y k) t = true) :
    ∃ z ∈ Set.Ico a t,
      let u := Control.read (j.readControl (Nineteen.place j.s e.y k) z)
      (anyExposed u ∧ exhausted u.center) ∨ (¬anyExposed u ∧ Fourteen.higher u) := by
  let y := Nineteen.place j.s e.y k
  obtain ⟨hold,reason⟩ := q.full_mark on ok
  by_cases old : j.flagged y b = true
  · obtain ⟨w,aw,wb,_,g⟩ := reason old
    exact ⟨w,⟨aw,wb.trans_le run.first⟩,Or.inr g⟩
  rcases hold with hold|⟨w,aw,wb,_,g⟩
  swap
  · exact ⟨w,⟨aw,wb.trans_le run.first⟩,Or.inr g⟩
  have bill : 150004 ≤ j.markLeft y b := by
    change 150004 ≤ reloadCost (j.fields.delay (j.h (Nineteen.place j.s e.y k) b))
    rw [hold]
    decide
  obtain ⟨w,d,z,act,_,_,_,why⟩ := j.immediate run short
    (Bool.eq_false_of_not_eq_true old) bill hot
  have minStart : a+j.s.high ≤ b := by
    have h := q.land.near
    rw [two_mul] at h
    exact (add_le_add_right le_self_add _).trans h.le
  have low : a < z := lt_of_add_lt_add_right ((minStart.trans d.1.le).trans_lt act.short)
  exact ⟨z,⟨low.le,act.before.trans_le d.2⟩,why⟩
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
