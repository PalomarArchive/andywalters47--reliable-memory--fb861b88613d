module

public import Gacs.Paper.S21.Cutoff

/-! Consumers A, C and D. Fix all
numerical scales before the message and
the perturbation, including the reserve
for growth trials in Lemma 21.11. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

variable (c : ℝ) (f : Layout)

def rate := (2*c+17)*Real.log (f.R:ℝ)
def toll (n : ℕ) := (cost:ℝ) * area f.R n ^ 2
def constant := 4 * Real.exp (32*rate c f)
def limit := min (threshold f.R) (1/(2*constant c f))

structure Ready (f : Layout) : Prop where
  funds : funded f
  large : 2 * cost ≤ f.R

/-- The same layout meets storage,
program and growth margins, including
the full time charge of Lemma 11.6.
The constants A, K, m and M are to
come from the colony implementation. -/
theorem ready_choice (hc : 1 < c) (A : ℝ) (pa : 0 ≤ A)
    (K m M : ℕ) (k : 0 < K) :
    ∃ g : Layout, g.K = K ∧ 2*m ≤ g.h ∧ 2*g.h ≤ g.a ∧ M ≤ g.R ∧
      Ready g ∧ A * rate c g ≤ (g.a:ℝ)^2 := by
  obtain ⟨g,e,i,b,d,r,h⟩ := choose_all K m (M+2*cost) k (A*(2*c+17))
    (mul_nonneg pa (by linarith))
  exact ⟨g,e,i,b,by omega,⟨r,by omega⟩,by rw [rate,← mul_assoc]; exact h⟩

/-- The shifted exponent dominates
both one and the actual area overhead
rate in the damage calculation. -/
theorem rate_bounds (hc : 1 < c) :
    (1:ℝ) ≤ Real.log f.R ∧ 1 ≤ rate c f ∧ 17*Real.log f.R ≤ rate c f := by
  have u : (23:ℝ) ≤ f.R := by exact_mod_cast f.large
  have l : 1 ≤ Real.log f.R := by
    apply le_trans _ (Real.log_le_log (by norm_num : 0 < (2:ℝ)^2) (by linarith : (2:ℝ)^2 ≤ f.R))
    rw [Real.log_pow]
    norm_num
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2:ℝ))]
  exact ⟨l,by unfold rate; nlinarith,by unfold rate; nlinarith⟩

/-- The admissible noise interval is
fixed and positive. It lies within the
§11 threshold and gives at most one
half as the common damage multiplier. -/
theorem limit_bounds : 0 < constant c f ∧ 0 < limit c f ∧ limit c f ≤ 1 ∧
    ∀ η, η ≤ limit c f → η ≤ threshold f.R ∧ constant c f * η ≤ 1/2 := by
  have h : 0 < constant c f := by unfold constant; positivity
  have x := threshold_pos f.large
  have p := factor_ge f.large
  have y : threshold f.R ≤ 1 := by
    apply (div_le_iff₀ (show 0 < 8 * factor f.R ^ 8 by positivity)).mpr
    linarith [one_le_pow₀ p (n := 8)]
  refine ⟨h,lt_min x (by positivity),(min_le_left _ _).trans y,?_⟩
  intro η d
  have j := (le_min_iff.mp d)
  have i := (le_div_iff₀ (by positivity : 0 < 2*constant c f)).mp j.2
  exact ⟨j.1,by linarith⟩

end
end Gacs.Paper.SelfOrg
