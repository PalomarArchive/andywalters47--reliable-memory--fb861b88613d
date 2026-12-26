module

public import Gacs.Paper.S21.StartupGoal

/-! Keep one fixed u for the design. Every actual ε in the smaller
interval gives a positive multiplier at most one. The sum through n
already includes persistence. The read is a second copy of level zero. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg
open Eleven

theorem startupExit : StartupExit := by
  intro c f hc hf u ε pos small q
  have up : 0 < u := (limit_bounds c f).2.1
  have qp : 0 < q := div_pos pos (by positivity)
  refine ⟨qp,(div_le_one (by positivity : 0 < u^2)).mpr small,
    div_mul_cancel₀ _ (by positivity : u^2 ≠ 0),?_⟩
  intro n
  have first := sum_loss c f 1 hc hf up le_rfl
  simp only [Finset.sum_range_one] at first
  have all := sum_loss c f (n+1) hc hf up le_rfl
  rw [Finset.sum_range_succ] at all
  rw [← Finset.mul_sum,add_assoc,← mul_add,← mul_add]
  apply (mul_le_mul_of_nonneg_left (add_le_add first all) qp.le).trans_eq
  unfold q
  field_simp
  ring

end Gacs.Paper.SelfOrg
