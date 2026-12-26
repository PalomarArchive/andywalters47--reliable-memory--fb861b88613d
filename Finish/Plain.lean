module

public import Finish.On.PatchRow
public import Finish.On.ReserveClock

/-! CLAUDE_1, 23 December 2026. With the stored clock every shifted notion is the old one. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m : ℕ} {a b t : Time}
attribute [local instance] Shift.stored

theorem StripOn.plain (h : j.StripOn x i m t) : j.Strip x i m t := ⟨h.life,h.edge,h.pair⟩
theorem Strip.stored (h : j.Strip x i m t) : j.StripOn x i m t :=
  ⟨h.life,h.edge,h.pair,fun _ _ => plain_calm _⟩
theorem belowAtOn.plain (h : j.belowAtOn x i t) : j.belowAt x i t := h
theorem belowAt.stored (h : j.belowAt x i t) : j.belowAtOn x i t := h

end Gacs.Paper.Frontier.Stage
