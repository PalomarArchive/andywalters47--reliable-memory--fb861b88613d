module

public import Gacs.Paper.S10.Windows

/-! The explicit counting constant for (10.3), including
nonintegral upper-period ratios. -/

@[expose] public section

namespace Gacs.Paper.Ten

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable {s t : Size} (l : Step s t)

def cost (e : ℝ≥0∞) : ℝ≥0∞ := (169*l.Q*U s t*e)^2

/-- The sum of the predetermined charges for every ordered
pair fits in the stated cost. No sampling, event selection or
independence between alternatives enters the count. -/
theorem pair_cost (c : Point) (e : ℝ≥0∞) :
    (∑ _ ∈ pairs l c, e*e) ≤ cost l e := by
  rw [Finset.sum_const,nsmul_eq_mul]
  have h : ((pairs l c).card : ℝ≥0∞) ≤ (169*l.Q*U s t : ℝ≥0∞)^2 := by
    exact_mod_cast (count l c).2
  apply (mul_le_mul_left h _).trans_eq
  rw [cost,mul_pow _ e,sq e]

/-- The real upper-period ratio is at least 23. -/
theorem ratio_lb (k : Step s t) : 23 ≤ t.T/s.T :=
  (le_div_iff₀ s.period).mpr k.bigH

/-- Rounding up the time ratio costs a factor of at most two. -/
theorem rounded (k : Step s t) : (U s t : ℝ) ≤ 2*(t.T/s.T) := by
  have e := Nat.ceil_lt_add_one (div_nonneg t.period.le s.period.le)
  unfold U
  linarith [ratio_lb k]

/-- The constant 338² suffices for the quadratic inequality
(10.3) when the spatial ratio is the colony size Q and both
scale ratios are at least 23. -/
theorem price103 (e : ℝ) (pos : 0 ≤ e) :
    cost l (ENNReal.ofReal e) ≤ ENNReal.ofReal (338^2*((t.B:ℝ)/s.B*(t.T/s.T)*e)^2) := by
  have q : (t.B:ℝ)/s.B = l.Q := by
    apply (div_eq_iff (show (s.B:ℝ) ≠ 0 by exact_mod_cast s.space.ne')).mpr
    rw [l.width,Nat.cast_mul,mul_comm]
  have left : cost l (ENNReal.ofReal e) =
      ENNReal.ofReal ((169*l.Q*(U s t:ℝ)*e)^2) := by
    rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
    simp [cost]
  rw [left,q]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rounded l) (show (0:ℝ) ≤ 169*l.Q by positivity)) pos
  exact (pow_le_pow_left₀ (by positivity) h 2).trans_eq (by ring)

end
end Gacs.Paper.Ten
