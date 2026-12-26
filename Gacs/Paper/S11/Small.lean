module

public import Gacs.Paper.S11.Noise

/-! A single positive threshold works for all levels of
the damage calculation. It also absorbs the prefactor in the
superexponential inequality (11.10). -/

@[expose] public section

namespace Gacs.Paper.Eleven

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

def factor (R : ℕ) [Band R] := allowance R * weight R 0 ^ 5
def threshold (R : ℕ) [Band R] := 1 / (8 * factor R ^ 8)

variable {R : ℕ} [Band R] (r : 23 ≤ R) {η : ℝ} (e : 0 < η) (s : η ≤ threshold R) (n : ℕ)
include r

/-- The constant absorbing the initial polynomial factor
is finite, positive and at least one. -/
theorem factor_ge : 1 ≤ factor R :=
  one_le_mul_of_one_le_of_one_le (allowance_ge r).1 (one_le_pow₀ (weight_ge r 0).1)

/-- The threshold depends on the fixed schedule only. -/
theorem threshold_pos : 0 < threshold R := by
  have p := zero_lt_one.trans_le (factor_ge r)
  unfold threshold
  positivity

include e

/-- The five powers of the physical area have been paid
for at every level. -/
theorem norm_covers :
    error R η n * weight R n ^ 5 ≤ normalized R η n ∧ error R η n ≤ normalized R η n := by
  have h := (positive r e n).1
  have w : 1 ≤ weight R n ^ 5 := one_le_pow₀ (weight_ge r n).1
  have b : error R η n ≤ error R η n * weight R n ^ 5 :=
    le_mul_of_one_le_right h.le w
  have a : error R η n * weight R n ^ 5 ≤ normalized R η n := by
    unfold normalized
    rw [mul_comm (error R η n),mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (allowance_ge r).1
  exact ⟨a,b.trans a⟩

/-- Iteration of the explicit normalized inequality gives a
double exponential in the level number. -/
theorem iterated : normalized R η n ≤ normalized R η 0 ^ (2^n : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_mul]
    exact (squares r e n).trans (pow_le_pow_left₀ (positive r e n).2.2.le ih _)

include s

omit e in
/-- At the threshold, the eighth power of the prefactor
times the first restoration bound is at most one half. -/
theorem paid_first : factor R^8 * (4*η) ≤ 1/2 := by
  have a := zero_lt_one.trans_le (factor_ge r)
  have h := (le_div_iff₀ (by positivity : 0 < 8 * factor R ^ 8)).mp s
  linarith

/-- The first normalized error is at most one half. -/
theorem first_half : normalized R η 0 ≤ 1/2 := by
  have f : factor R ≤ factor R^8 :=
    (pow_one _).symm.le.trans (pow_le_pow_right₀ (factor_ge r) (by decide : 1 ≤ 8))
  exact (mul_le_mul_of_nonneg_right f (by positivity : 0 ≤ 4*η)).trans (paid_first r s)

/-- A convenient geometric majorant for summability and
the smallness of the accumulated randomization error. -/
theorem geometric : normalized R η n ≤ normalized R η 0 * (1/2:ℝ)^n := by
  have a := (positive r e 0).2.2
  have b := first_half r e s
  apply (iterated r e n).trans
  calc
    _ ≤ normalized R η 0 ^ (n+1) := pow_le_pow_of_le_one a.le (by linarith) Nat.lt_two_pow_self
    _ = normalized R η 0 * normalized R η 0 ^ n := pow_succ' _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.le b n) a.le

/-- Every normalized error is at most one half. -/
theorem half : normalized R η n ≤ 1/2 := by
  apply (geometric r e s n).trans
  exact (mul_le_of_le_one_right (positive r e 0).2.2.le
    (pow_le_one₀ (by norm_num) (by norm_num))).trans (first_half r e s)

/-- Every actual restoration price lies in the unit interval. -/
theorem price_small : error R η n ≤ 1 :=
  (norm_covers r e n).2.trans ((half r e s n).trans (by norm_num))

/-- Error upper bound (11.17) for every level with the
explicit real exponent 0.2 and denominator R Qₖ U′ₖ. -/
theorem error_bound :
    error R η n ^ (0.2:ℝ) ≤ 1 / ((R:ℝ)*Q R n*U R n) := by
  have p := (positive r e n).1
  have f : 0 < weight R n := zero_lt_one.trans_le (weight_ge r n).1
  rw [mul_assoc,div_eq_mul_inv,one_mul]
  change _ ≤ (weight R n)⁻¹
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg p.le _) (by positivity) (by decide : 5 ≠ 0)).mp
  rw [show (0.2:ℝ) = (↑(5:ℕ):ℝ)⁻¹ by norm_num,
    Real.rpow_inv_natCast_pow p.le (by decide),inv_pow,← one_div,le_div_iff₀ (by positivity)]
  exact (norm_covers r e n).1.trans ((half r e s n).trans (by norm_num))

end
end Gacs.Paper.Eleven
