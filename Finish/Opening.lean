module

public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Gacs.Paper.S17.RecoveryWindow

/-! CLAUDE_1, 23 December 2026. §17.2. What healing needs from the first date of its window: no damage near that
date, and a full row with ages below the reserve through the whole settling wait before it. A capture supplies
this with the stored clock. In a late window any long undamaged stretch of a full unmarked row does. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d}
namespace RecoveryWindow

structure Opening [Shift] (e : j.RecoveryWindow) : Prop where
  quiet : unhurt j.s j.L j.h e.y e.u
  row : ∀ t, t ≤ e.u → e.u ≤ t+settleSpan j.s → rowOn j.r j.h e.y t
  young : ∀ i, Core j.s i → ∀ t, t ≤ e.u → e.u ≤ t+settleSpan j.s → j.beforeEndOn e.y i t
  started : settleSpan j.s ≤ e.u

theorem two_settle : 2*j.s.high ≤ settleSpan j.s :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast settle_two j.s) zero_le

variable (e : j.RecoveryWindow)

/-- A capture opens a window read with the stored clock. -/
theorem opening_of_capture (first : captures j.r j.h e.y e.u) : @Opening p d j ⟨0⟩ e := by
  refine @Opening.mk p d j ⟨0⟩ e first.1.2.1 (fun t a b => members.rowOn (first.patient t a b).1) ?_ ?_
  · intro i c t a b
    have h := first.patient t a b
    have age := c.young h.1 h.2
    change (stateRow j.r j.h e.y t i).age.val+6*j.s.Q < j.s.U
    unfold Level.U Level.stop
    omega
  by_contra! short
  have row := (first.patient 0 zero_le (by rw [zero_add]; exact short.le)).1
  have pos : 0 < j.s.Q := by have := (Twelve.stages j.s).1; omega
  have here := row.2.2 0 pos
  have none := (j.dormant_zero (x:=Nineteen.place j.s e.y 0) here.1).1
  exact Kind.noConfusion (here.2.symm.trans none)

end RecoveryWindow
end Stage
end
end Gacs.Paper.Frontier
