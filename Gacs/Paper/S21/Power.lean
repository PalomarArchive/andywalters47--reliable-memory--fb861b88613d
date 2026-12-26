module

public import Gacs.Paper.S21.Tuning

/-! Consumer A, final bound (p.219).
Use both factors in the chosen U′ and
the sum of the upper periods. The color
cost includes the full terminal cover. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

variable (c : ℝ) (f : Layout) (n : ℕ)

/-- Twice the price of a terminal
cover, or the quadratic coefficient
of restoration, fits the same budget
at level k=n+1. -/
theorem overhead_rate (hc : 1 < c) (hf : Ready f) {M : ℝ} (m : M ≤ f.R) :
    M * area f.R n ^ 2 ≤ Real.exp (rate c f * ↑(n+1:ℕ)) := by
  have p : (23:ℝ) ≤ f.R := by exact_mod_cast f.large
  apply (area_overhead f n hf.funds m).trans
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_pow]
  push_cast
  have t := (rate_bounds c f hc).2.2
  linarith [mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (n:ℝ)+1)]

/-- On the actual terminal level the
upper bound on the log of time leaves
strict room for every requested exponent.
This holds at the first level too. -/
theorem power_fit {t : ℕ} (hc : 1 < c) (hf : Ready f) (h : Cutoff f n t) :
    Real.log (2*toll f n) + c*Real.log (t:ℝ) <
      rate c f * (↑(n+1:ℕ)+2)^2 := by
  have k := hf.large
  have b := time_bound f n hf.funds
    ((by decide : 2*(C₂+stay) ≤ 2*cost).trans k) h
  have pt : 0 < t := lt_of_le_of_lt (Nat.zero_le _) h.before
  have u := Real.log_le_log (by positivity : 0 < (t:ℝ)) (show (t:ℝ) ≤
    (f.R:ℝ)^((n+1)*(n+6)+1) by exact_mod_cast b)
  rw [Real.log_pow] at u
  have a := area_ge f.large n
  have w : 0 < (cost:ℝ) := by norm_num [cost]
  have z : Real.log (2*toll f n) ≤ rate c f * ↑(n+1:ℕ) := by
    apply (Real.log_le_iff_le_exp (by unfold toll; positivity)).mpr
    rw [toll,← mul_assoc]
    exact overhead_rate c f n hc hf (by exact_mod_cast k)
  have p := (rate_bounds c f hc).1
  apply (add_le_add z (mul_le_mul_of_nonneg_left u (by linarith : 0 ≤ c))).trans_lt
  unfold rate
  push_cast
  have e : 0 < Real.log f.R := by linarith
  have pc : 0 < c := by linarith
  linarith [show 0 < Real.log f.R *
    (c*((n:ℝ)^2+3*n+9) + 17*((n:ℝ)^2+5*n+8)) by positivity]

/-- The whole exceptional color
contribution on p.218 is smaller than
the exact time power in Strong.Target,
without a cutoff varying with noise. -/
theorem color_power {t : ℕ} (hc : 1 < c) (hf : Ready f) (h : Cutoff f n t) :
    toll f n * Adaptive.sigma (rate c f) (n+1) < (t:ℝ)^(-c) := by
  have pt : 0 < t := lt_of_le_of_lt (Nat.zero_le _) h.before
  have a := area_ge f.large n
  have w : 0 < (cost:ℝ) := by norm_num [cost]
  exact Adaptive.time_power (by positivity) (by unfold toll; positivity)
    (power_fit c f n hc hf h)

end
end Gacs.Paper.SelfOrg
