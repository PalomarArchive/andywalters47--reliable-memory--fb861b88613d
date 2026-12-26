module

public import Gacs.Paper.Frontier.HomeBandGoal

@[expose] public section

namespace Gacs.Paper.Uniform.Live.HomeBand
open Eleven Twelve Thirteen Template Parity Frontier
open scoped Classical
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
open Access

/-- Negative left-arm addresses and displaced right-arm addresses
are both read at exactly the address taken by Finish. -/
theorem fold (s : Level) (i : ℤ) (h : -(2*(s.Q:ℤ)) ≤ i) :
    (position s i:ℤ) = i % (s.Q:ℤ) := by
  unfold position
  rw [Int.natCast_emod, Int.toNat_of_nonneg (by omega : 0 ≤ i+2*(s.Q:ℤ))]
  exact Int.add_mul_emod_self_right _ _ _

theorem addresses : addressGoal := by
  constructor
  · intro s i
    exact fold s i.val i.property.1
  intro s i h
  have e := fold s i (by have := h.1;omega)
  have l := h.1
  have r := h.2
  rw [Int.emod_eq_of_lt l r] at e
  omega

end
end Gacs.Paper.Uniform.Live.HomeBand
