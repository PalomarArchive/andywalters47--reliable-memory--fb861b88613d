module

public import Gacs.Paper.S11.Work

/-! Formula (11.10) with the original real exponents and
the actual corrected restoration recursion. -/

@[expose] public section

namespace Gacs.Paper.Eleven

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

def exponent (n : ℕ) : ℝ :=
  (2:ℝ)^((n:ℝ)-1) + (2:ℝ)^(((n:ℝ)-2)/2)

/-- At the first level the exponent in (11.10) is one. -/
theorem exponent_first : exponent 0 = 1 := by
  unfold exponent
  norm_num [Real.rpow_neg_one]

/-- From printed level two onward, the exponent does not
exceed seven eighths of 2^(k−1). -/
theorem exponent_le {n : ℕ} (p : 1 ≤ n) :
    exponent n ≤ (7/8)*(2:ℝ)^n := by
  have b : (2:ℝ) ≤ (2:ℝ)^n :=
    (pow_one _).symm.le.trans (pow_le_pow_right₀ (by norm_num) p)
  have f : ((2:ℝ)^(((n:ℝ)-2)/2))^2 = 2^n/4 := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      Real.rpow_sub (by norm_num),Real.rpow_natCast,Real.rpow_two]
    norm_num
  have g : (2:ℝ)^(((n:ℝ)-2)/2) ≤ (3/8)*2^n := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [f]
    nlinarith [mul_le_mul_of_nonneg_right b (by positivity : (0:ℝ) ≤ 2^n)]
  rw [exponent,Real.rpow_sub (by norm_num : (0:ℝ) < 2) (n:ℝ),Real.rpow_natCast,
    Real.rpow_one]
  linarith

variable {R : ℕ} [Band R] (r : 23 ≤ R) {η : ℝ} (e : 0 < η) (s : η ≤ threshold R)

include r e s

/-- The normalization can be absorbed into an eighth of
the exponent on the actual bottom noise. -/
theorem reserve : normalized R η 0 ≤ (4*η)^(7/8:ℝ) := by
  have k : normalized R η 0 = factor R * (4*η) := rfl
  apply (pow_le_pow_iff_left₀ (positive r e 0).2.2.le
    (by positivity) (by decide : 8 ≠ 0)).mp
  have q : (7/8:ℝ)*(↑(8:ℕ):ℝ) = ↑(7:ℕ) := by norm_num
  rw [← Real.rpow_mul_natCast (by positivity),q,Real.rpow_natCast,k,mul_pow,
    pow_succ (4*η) 7,mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) ((paid_first r s).trans (by norm_num))

/-- The bound (11.10) holds simultaneously at every
level, including the first one, with ε = 4η. -/
theorem estimate1110 (n : ℕ) : error R η n ≤ (4*η)^(exponent n) := by
  by_cases z : n = 0
  · rw [z,exponent_first,Real.rpow_one,error]
  have b : 4*η ≤ 1 := price_small r e s 0
  apply (norm_covers r e n).2.trans
  apply (iterated r e n).trans
  apply (pow_le_pow_left₀ (positive r e 0).2.2.le (reserve r e s) _).trans
  rw [← Real.rpow_mul_natCast (by positivity),Nat.cast_pow,Nat.cast_ofNat]
  exact Real.rpow_le_rpow_of_exponent_ge (by positivity) b (exponent_le (by omega))

end
end Gacs.Paper.Eleven
