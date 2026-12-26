module

public import Gacs.Adaptive.Damage

/-! Quantifier order for a replacement error schedule. For any fixed
time exponent and fixed constants one integer scale and one coefficient
suffice at all levels. D is large relative to log R and small relative
to R. This is an arithmetic consistency check, not a realization of a
colony algorithm. -/

@[expose] public section

namespace Gacs.Adaptive
open Real
noncomputable section

variable {R D : ℝ}

/-- For arbitrary lower cutoff B and arbitrary finite positive
requirements on D/log R and R/D, a single integer R suffices. -/
theorem scales (A B M : ℝ) (ha : 0 ≤ A) (hm : 17 ≤ M) :
    ∃ r : ℕ, ∃ d : ℝ, 5 ≤ (r:ℝ) ∧ B ≤ (r:ℝ) ∧
      1 ≤ d ∧ M*log (r:ℝ) = d ∧ A*d ≤ (r:ℝ) := by
  obtain ⟨n,h⟩ := exists_nat_gt (max (max 5 B) (2*A*M))
  have a := (le_max_left (max 5 B) (2*A*M)).trans h.le
  have hn := (le_max_left (5:ℝ) B).trans a
  have hb := (le_max_right (5:ℝ) B).trans a
  have hn' := (le_max_right (max 5 B) (2*A*M)).trans h.le
  have pn : (0:ℝ) < n := by linarith
  have ns : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  refine ⟨n^2,M*log ((n:ℝ)^2),?_⟩
  push_cast
  refine ⟨hn.trans ns,hb.trans ns,?_,rfl,?_⟩
  · have inv : (n:ℝ)⁻¹ ≤ 1/5 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hn
    rw [Real.log_pow]
    push_cast
    have e := Real.one_sub_inv_le_log_of_pos pn
    have u := mul_le_mul_of_nonneg_left (show 4/5 ≤ log (n:ℝ) by linarith) (show 0 ≤ M by linarith)
    linarith
  · rw [Real.log_pow]
    push_cast
    have e := mul_le_mul_of_nonneg_left (Real.log_le_self pn.le)
      (show 0 ≤ 2*A*M from mul_nonneg (mul_nonneg (by norm_num) ha) (by linarith))
    linarith [mul_le_mul_of_nonneg_right hn' pn.le]

/-- One level's allowance handles the pair prefactor when the original
fixed constants are included in the lower cutoff for R. -/
theorem margin (hr : 5 ≤ R) (hd : 17 * log R ≤ D) {C : ℝ}
    (hc : 72*C^2 ≤ R) : 72*C^2*R^2 ≤ exp D := by
  have p : 0 < R := by linarith
  calc
    _ ≤ R * R^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = R^3 := by ring
    _ ≤ exp D := by
      apply (Real.log_le_iff_le_exp (by positivity)).mp
      rw [Real.log_pow]
      push_cast
      linarith [Real.log_nonneg (show 1 ≤ R by linarith)]

/-- For the printed Q = R^(k+1) and U' = R² k² Q, every fixed
multiple up to R of (Q U')² fits exp(D k) simultaneously for k ≥ 1.
The deliberately loose factor 17 avoids hiding a large-level exception. -/
theorem overhead_rate (hr : 5 ≤ R) (hd : 17 * log R ≤ D) {C : ℝ}
    (hc : C ≤ R) (k : ℕ) (hk : 1 ≤ k) :
    C * (R^(k+1) * (R^2 * (k:ℝ)^2 * R^(k+1)))^2 ≤ exp (D*k) := by
  have p : 0 < R := by linarith
  have step : (k:ℝ) ≤ R^k := by
    have e : (k:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    exact e.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  calc
    _ = C * (R^(4*k+8) * (k:ℝ)^4) := by ring
    _ ≤ R * (R^(4*k+8) * (R^k)^4) := by
      apply mul_le_mul hc _ (by positivity) p.le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) step 4) (by positivity)
    _ = R^(8*k+9) := by ring
    _ ≤ R^(17*k) := pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ exp (D*k) := by
      apply (Real.log_le_iff_le_exp (by positivity)).mp
      rw [Real.log_pow]
      push_cast
      linarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ (k:ℝ) by positivity)]

/-- A multiplicative growth step of at least 5/4 and a final size
at most 5Q bound the number of such steps. -/
theorem growth_budget (hr : 5 ≤ R) (hd : 17 * log R ≤ D) {g k : ℕ}
    (size : (5/4:ℝ)^g ≤ 5*R^(k+1)) : (g:ℝ) ≤ D * ((k:ℝ)+1) := by
  have p : 0 < R := by linarith
  have e := Real.log_le_log (by positivity) size
  rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity),Real.log_pow] at e
  push_cast at e
  have a : (1:ℝ)/5 ≤ log (5/4) := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (5:ℝ)/4)]
  have b := Real.log_le_log (by norm_num) hr
  have l := Real.log_nonneg (show 1 ≤ R by linarith)
  linarith [mul_le_mul_of_nonneg_left a (show 0 ≤ (g:ℝ) by positivity),
    mul_le_mul_of_nonneg_right hd (show 0 ≤ (k:ℝ)+1 by positivity),
    mul_nonneg (show 0 ≤ (k:ℝ) by positivity) l]

/-- Retain R in the maximum duration of one attempt, A R Q. A
window R² Q k² still suffices. The extra one in n+1 permits the last
attempt to be incomplete. All times are in the same base units. -/
theorem attempt_budget {A Q : ℝ} {n k : ℕ} (pa : 0 < A) (pq : 0 < Q)
    (pr : 0 < R) (hd : 1 ≤ D) (margin : 1153*A*D ≤ R) (hk : 1 ≤ k)
    (window : R^2 * Q * (k:ℝ)^2 ≤ ((n:ℝ)+1) * (A*R*Q)) :
    1152 * D * (k:ℝ)^2 ≤ n := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  have a : 1 ≤ D*(k:ℝ)^2 :=
    one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ h)
  apply le_of_mul_le_mul_right _ (show 0 < A*R*Q by positivity)
  have m := mul_le_mul_of_nonneg_right margin (show 0 ≤ R*Q*(k:ℝ)^2 by positivity)
  have b := mul_le_mul_of_nonneg_right a (show 0 ≤ A*R*Q by positivity)
  linarith

end
end Gacs.Adaptive
