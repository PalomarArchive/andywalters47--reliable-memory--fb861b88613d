module

public import Gacs.Paper.S21.Power

/-! Consumers A and C. Control both
the damage term of (21.23) and the full
sum through the terminal interval of
§21.4 using one fixed multiple of η. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

variable (c : ℝ) (f : Layout) {η : ℝ} (n : ℕ)

def loss (f : Layout) (η : ℝ) (n : ℕ) :=
  toll f n * error f.R η n

/-- The shifted quadratic envelope
is preserved by the actual §11 damage
recurrence, including the coefficient
for the enlarged restoration windows. -/
theorem damage_price (hc : 1 < c) (hf : Ready f) (e : 0 < η) (s : η ≤ limit c f) :
    error f.R η n ≤ constant c f * η * Adaptive.envelope (rate c f) (n+1) := by
  have b := (limit_bounds c f).2.2.2 η s
  have p := (limit_bounds c f).1
  have r : 0 ≤ rate c f := zero_le_one.trans (rate_bounds c f hc).2.1
  induction n with
  | zero =>
    rw [constant,Adaptive.envelope,error]
    change _ ≤ 4*Real.exp _ * η * Real.exp _
    rw [show 4*Real.exp (32*rate c f) * η * Real.exp (-2*rate c f*(↑(0+1:ℕ)+3)^2) =
      4*η*(Real.exp (32*rate c f) * Real.exp (-2*rate c f*(↑(0+1:ℕ)+3)^2)) by ring,
      ← Real.exp_add]
    norm_num
    ring_nf
    simp
  | succ n ih =>
    have y : cDam ≤ (f.R:ℝ) := by
      apply le_trans _ (show (↑(2*cost:ℕ):ℝ) ≤ f.R by exact_mod_cast hf.large)
      norm_num [cost,cDam]
    have j := mul_le_mul_of_nonneg_right (overhead_rate c f n hc hf y)
      (sq_nonneg (error f.R η n))
    apply Adaptive.envelope_step (n+1) r (by positivity) (b.2.trans (by norm_num))
      (positive f.large e n).1.le ih
    rw [error,mul_pow,← mul_assoc]
    exact j

/-- Any individual loss is bounded by
the initial linear factor times the shifted
tolerance. Its value is also at most half
the tolerance for use in (21.23). -/
theorem loss_step (hc : 1 < c) (hf : Ready f) (e : 0 < η) (s : η ≤ limit c f) :
    loss f η n ≤ constant c f * η * Adaptive.theta (rate c f) (n+1) ∧
    loss f η n ≤ Adaptive.theta (rate c f) (n+1) / 2 := by
  have p := (limit_bounds c f).1
  have m := (limit_bounds c f).2.2.2 η s
  have r : 0 ≤ rate c f := zero_le_one.trans (rate_bounds c f hc).2.1
  have k : (cost:ℝ) ≤ f.R := by exact_mod_cast
    ((by decide : cost ≤ 2*cost).trans hf.large)
  have y := Adaptive.overhead r (by positivity) (positive f.large e n).1.le
    (damage_price c f n hc hf e s) (overhead_rate c f n hc hf k)
  have j : 0 ≤ Adaptive.theta (rate c f) (n+1) := (Real.exp_pos _).le
  exact ⟨y,y.trans (by linarith [mul_le_mul_of_nonneg_right m.2 j])⟩

/-- The total cost of transfer errors
at all lower levels and the terminal
persistence error is uniformly at most
the asserted linear term. -/
theorem sum_loss (hc : 1 < c) (hf : Ready f) (e : 0 < η) (s : η ≤ limit c f) :
    ∑ j ∈ Finset.range n, loss f η j ≤ constant c f * η := by
  have p := (limit_bounds c f).1
  have bound : ∀ j, 1 ≤ j → loss f η (j-1) ≤
      (4*η) * Real.exp (32*rate c f) * Adaptive.theta (rate c f) j := by
    rintro (_|j) hj
    · omega
    have z := (loss_step c f j hc hf e s).1
    rw [show 4*η*Real.exp (32*rate c f) = constant c f * η by unfold constant; ring]
    exact z
  have a := Adaptive.all_losses (rate_bounds c f hc).2.1 (by positivity : 0 ≤ 4*η)
    (fun j => loss f η (j-1)) bound n
  simpa only [Nat.add_sub_cancel,constant,mul_assoc,mul_comm,mul_left_comm] using a

end
end Gacs.Paper.SelfOrg
