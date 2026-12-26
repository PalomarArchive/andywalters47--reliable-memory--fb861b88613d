module

public import Gacs.Paper.S21.Lift

/-! C → B. Numerical part of (21.23). The adjusted exponents and scale choices are shared with the terminal proof. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

variable (c : ℝ) (f : Layout) (n : ℕ)

def σ := Adaptive.sigma (rate c f) (n+1)
def θ := Adaptive.theta (rate c f) (n+1)
def widthCount := 3*C₁*Q f.R n
def pairPrice := (↑(widthCount f n) * σ c f n)^2

/-- The reserved count includes every lower body position over
the expanded interval, not only every C₁-th position. -/
theorem margin (hc : 1 < c) (hf : Ready f) :
    72*(C₁:ℝ)^2*(f.R:ℝ)^2 ≤ Real.exp (rate c f) := by
  have m : 72*(C₁:ℝ)^2 ≤ f.R := by
    have a : 72*C₁^2 ≤ f.R := le_trans (by decide : 72*C₁^2 ≤ 2*SelfOrg.cost) hf.large
    exact_mod_cast a
  have l := rate_bounds c f hc
  have p : 0 < (f.R:ℝ) := by exact_mod_cast (show 0 < f.R from lt_of_lt_of_le (by decide) f.large)
  refine le_trans (mul_le_mul_of_nonneg_right m (sq_nonneg _)) ?_
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_mul p.ne' (pow_ne_zero _ p.ne'),Real.log_pow]
  push_cast
  linarith [l.1,l.2.2]

/-- The actual damage charge, all ordered candidate pairs and one
full trial allowance fit in the next tolerance. -/
theorem recursion (hc : 1 < c) (hf : Ready f) {η : ℝ} (e : 0 < η)
    (s : η ≤ limit c f) :
    SelfOrg.loss f η n + pairPrice c f n + θ c f n ≤ σ c f (n+1) := by
  have r := Adaptive.shifted_step (show 1 ≤ n+1 by omega)
    (zero_le_one.trans (rate_bounds c f hc).2.1)
    (show 1 ≤ (C₁:ℝ) by norm_num [C₁,C₂,Twelve.span₀])
    (margin c f hc hf) (loss_step c f n hc hf e s).2 le_rfl
  simpa only [pairPrice,widthCount,σ,θ,Q,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using r

end
end Gacs.Paper.Lift21
