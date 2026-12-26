module

public import Gacs.Adaptive.Shift

/-! A scaled induction for the costs of damage in the infinite-line
argument. The input inequality is the quadratic recursion pattern of
(11.8), with an exponential upper bound on the coefficient. No claim
about cellular dynamics is assumed or proved in this algebra. -/

@[expose] public section

namespace Gacs.Adaptive
open Real
noncomputable section

def envelope (D : ℝ) (k : ℕ) := exp (-2*D*((k:ℝ)+3)^2)

/-- The quadratic recursion preserves the shifted envelope. The extra
multiplicative factor H tracks linear dependence on the original noise. -/
theorem envelope_step {D H e u : ℝ} (k : ℕ) (hd : 0 ≤ D)
    (hh : 0 ≤ H) (small : H ≤ 1) (zero : 0 ≤ e) (e0 : e ≤ H * envelope D k)
    (recursion : u ≤ exp (D*k) * e^2) : u ≤ H * envelope D (k+1) := by
  have le : H^2 ≤ H := by nlinarith
  calc
    u ≤ exp (D*k) * (H * envelope D k)^2 := recursion.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero e0 2) (Real.exp_pos _).le)
    _ = H^2 * (exp (D*k) * envelope D k ^ 2) := by ring
    _ ≤ H * (exp (D*k) * envelope D k ^ 2) :=
      mul_le_mul_of_nonneg_right le (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hh
      unfold envelope
      rw [sq (exp _),← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      push_cast
      have m := mul_nonneg hd (show 0 ≤ 2*(k:ℝ)^2 + 7*k + 4 by positivity)
      linarith

/-- From level one onwards a single smallness condition on the first
noise level suffices for every quadratic update. -/
theorem envelope_all {D : ℝ} (hd : 0 ≤ D) (e : ℕ → ℝ)
    (zero : ∀ k, 0 ≤ e k) (tiny : e 1 ≤ exp (-32*D))
    (step : ∀ k : ℕ, 1 ≤ k → e (k+1) ≤ exp (D*k) * e k ^ 2)
    (k : ℕ) (hk : 1 ≤ k) : e k ≤ e 1 * exp (32*D) * envelope D k := by
  have le : e 1 * exp (32*D) ≤ 1 := calc
    _ ≤ exp (-32*D) * exp (32*D) := mul_le_mul_of_nonneg_right tiny (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  induction k, hk using Nat.le_induction with
  | base =>
    unfold envelope
    rw [mul_assoc,← Real.exp_add]
    norm_num
    ring_nf
    simp
  | succ k h ih =>
    exact envelope_step k hd (mul_nonneg (zero _) (Real.exp_pos _).le) le
      (zero k) ih (step k h)

/-- Any overhead through exp(D k) leaves the shifted tolerance and
retains the factor H. In particular a doubled damage cost is affordable
when H is at most one. -/
theorem overhead {D H e L : ℝ} {k : ℕ} (hd : 0 ≤ D) (hh : 0 ≤ H)
    (zero : 0 ≤ e) (e0 : e ≤ H * envelope D k) (rate : L ≤ exp (D*k)) :
    L * e ≤ H * theta D k := by
  calc
    _ ≤ exp (D*k) * (H * envelope D k) :=
      mul_le_mul rate e0 zero (Real.exp_pos _).le
    _ = H * (exp (D*k)*envelope D k) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hh
      unfold envelope theta
      rw [← Real.exp_add,Real.exp_le_exp]
      have m := mul_nonneg hd (show 0 ≤ (k:ℝ)^2+5*k+9 by positivity)
      linarith

/-- For D at least one, the tolerances are bounded by a geometric
sequence with ratio one half. -/
theorem geometric {D : ℝ} (hd : 1 ≤ D) (k : ℕ) : theta D k ≤ (1/2:ℝ)^k := by
  have e : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le e k)
  rw [← Real.exp_nat_mul,theta,Real.exp_le_exp]
  have m := mul_le_mul_of_nonneg_right hd (sq_nonneg ((k:ℝ)+3))
  nlinarith [show (0:ℝ) ≤ k by positivity]

/-- Uniformly for all finite top ranks, the sum of lower-rank losses
is linear in the initial error with a fixed constant, when each loss
is bounded by the corresponding scaled tolerance. -/
theorem all_losses {D e : ℝ} (hd : 1 ≤ D) (pos : 0 ≤ e) (loss : ℕ → ℝ)
    (bound : ∀ k, 1 ≤ k → loss k ≤ e * exp (32*D) * theta D k) (n : ℕ) :
    (∑ i ∈ Finset.range n, loss (i+1)) ≤ e * exp (32*D) := by
  let H := e * exp (32*D)
  have hh : 0 ≤ H := mul_nonneg pos (Real.exp_pos _).le
  have part (m : ℕ) : (∑ i ∈ Finset.range m, loss (i+1)) ≤ H*(1 - (1/2:ℝ)^m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have g := (bound (m+1) (by omega)).trans
        (mul_le_mul_of_nonneg_left (geometric hd (m+1)) hh)
      rw [Finset.sum_range_succ,pow_succ]
      rw [pow_succ] at g
      dsimp [H] at *
      linarith
  exact (part n).trans (mul_le_of_le_one_right hh (by simp))

end
end Gacs.Adaptive
