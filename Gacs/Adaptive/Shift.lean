module

public import Gacs.Adaptive.Trials
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A different quantitative induction for the stochastic part of
Section 21. The linear factor R in the duration of a growth attempt
is retained. The coefficient D is independent of the level k.
This file proves arithmetic, not existence of colonies. -/

@[expose] public section

namespace Gacs.Adaptive
open Real
noncomputable section

def theta (D : ℝ) (k : ℕ) : ℝ := exp (-D * ((k:ℝ) + 3)^2)
def sigma (D : ℝ) (k : ℕ) : ℝ := 2 * exp (-D * ((k:ℝ) + 2)^2)

/-- With the unshifted exponential of (21.11) and σ₂ from (21.20),
the desired pair inequality fails already at level two for any
nonnegative R and any multiplier at least one. -/
theorem original_pair {M R : ℝ} (hm : 1 ≤ M) (hr : 0 ≤ R) :
    exp (-R * 2^2) / 2 < (M * (2 * exp (-R * 1^2)))^2 := by
  have e : exp (-R * 2^2) ≤ exp (-R * 1^2)^2 := by
    rw [sq (exp _),← Real.exp_add,Real.exp_le_exp]
    linarith
  have p := Real.exp_pos (-R * 2^2)
  have f : 2 * exp (-R * 1^2) ≤ M * (2 * exp (-R * 1^2)) :=
    le_mul_of_one_le_left (by positivity) hm
  have stronger : exp (-R * 1^2) ≤ M * (2 * exp (-R * 1^2)) :=
    (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num : (1:ℝ) ≤ 2)).trans f
  exact lt_of_lt_of_le (half_lt_self p)
    (e.trans (pow_le_pow_left₀ (Real.exp_pos _).le stronger 2))

/-- An exponential estimate for the trial price with no choice of
a subset of stalls. -/
theorem exponential_tail (g n : ℕ) :
    (2:ℝ)^g * (63/64:ℝ)^n ≤ exp ((g:ℝ) - (n:ℝ)/64) := by
  have a : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  have b : (63/64:ℝ) ≤ exp (-1/64) := by linarith [Real.add_one_le_exp (-1/64)]
  rw [show (g:ℝ) - (n:ℝ)/64 = (g:ℝ)*1 + (n:ℝ)*(-1/64) by ring,
    Real.exp_add, Real.exp_nat_mul,Real.exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) a g)
    (pow_le_pow_left₀ (by norm_num) b n) (by positivity) (by positivity)

/-- Every positive level meets the new target if there are at least
1152 D k² attempts and at most D(k+1) growth steps. -/
theorem enough_trials {g n k : ℕ} {D : ℝ} (pos : 0 ≤ D) (hk : 1 ≤ k)
    (hg : (g:ℝ) ≤ D * ((k:ℝ)+1)) (hn : 1152 * D * (k:ℝ)^2 ≤ n) :
    (2:ℝ)^g * (63/64:ℝ)^n ≤ theta D k := by
  apply (exponential_tail g n).trans
  apply Real.exp_le_exp.mpr
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have e := mul_nonneg pos (mul_nonneg (sub_nonneg.mpr hk') (show 0 ≤ 17*(k:ℝ)+10 by positivity))
  linarith

/-- The shifted exponents absorb even the factor 3 from the covering
count on p. 217. Here Q is R^(k+1), and C represents C₁. -/
theorem shifted_pair {D R C : ℝ} {k : ℕ} (hk : 1 ≤ k) (hd : 0 ≤ D)
    (hc : 1 ≤ C) (margin : 72*C^2*R^2 ≤ exp D) :
    (3*C*R^(k+1) * sigma D k)^2 ≤ theta D k / 2 := by
  have base : 1 ≤ 72*C^2 := by nlinarith
  have factor : 72*C^2 ≤ (72*C^2)^(k+1) :=
    le_self_pow₀ base (by omega)
  have e : 72*C^2*(R^(k+1))^2 ≤ exp (((k:ℝ)+1)*D) := by
    calc
      _ ≤ (72*C^2)^(k+1)*(R^(k+1))^2 := mul_le_mul_of_nonneg_right factor (sq_nonneg _)
      _ = (72*C^2*R^2)^(k+1) := by rw [mul_pow,← pow_mul,← pow_mul]; ring
      _ ≤ exp D ^ (k+1) := pow_le_pow_left₀ (by positivity) margin _
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have gap := mul_nonneg hd (mul_nonneg (sub_nonneg.mpr hk') (show 0 ≤ (k:ℝ)+2 by positivity))
  unfold sigma theta
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  calc
    _ = (72*C^2*(R^(k+1))^2) * exp (-D * ((k:ℝ) + 2)^2)^2 := by ring
    _ ≤ exp (((k:ℝ)+1)*D) * exp (-D * ((k:ℝ) + 2)^2)^2 :=
      mul_le_mul_of_nonneg_right e (sq_nonneg _)
    _ ≤ _ := by
      rw [sq (exp _),← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      linarith

/-- One arithmetic step of (21.23) with the corrected pair count and
shifted tolerances. The damage and trial estimates remain separate
premises. No independence of the three errors is needed. -/
theorem shifted_step {D R C damage stall : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hd : 0 ≤ D) (hc : 1 ≤ C) (margin : 72*C^2*R^2 ≤ exp D)
    (d : damage ≤ theta D k / 2) (s : stall ≤ theta D k) :
    damage + (3*C*R^(k+1) * sigma D k)^2 + stall ≤ sigma D (k+1) := by
  have eq : sigma D (k+1) = 2 * theta D k := by
    unfold sigma theta
    push_cast
    rw [show (k:ℝ)+1+2 = k+3 by ring]
  rw [eq]
  linarith [shifted_pair hk hd hc margin]

/-- A shifted level estimate, even after multiplication by a positive
top-level factor F, still beats any prescribed time power once both
logarithms fit the stated margins. -/
theorem time_power {D c t F : ℝ} {k : ℕ} (ht : 0 < t) (hf : 0 < F)
    (fit : Real.log (2*F) + c*Real.log t < D*((k:ℝ)+2)^2) :
    F * sigma D k < t ^ (-c) := by
  unfold sigma
  rw [Real.rpow_def_of_pos ht,← mul_assoc, mul_comm F,← Real.exp_log (show 0 < 2*F by positivity),
    ← Real.exp_add,Real.exp_lt_exp]
  linarith

end
end Gacs.Adaptive
