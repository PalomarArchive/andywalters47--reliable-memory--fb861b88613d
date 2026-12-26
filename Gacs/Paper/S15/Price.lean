module

public import Gacs.Paper.S15.Fresh

/-! Costs used on pp.148–149. The paper
uses the default delay in (15.2) while the
actual Purge calls 14.2 with delay p₁. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

/-- Even granting a Purge call every tick,
a single fresh timer has not finished by (15.2)
with the printed Δ = 5. These inequalities hold
already at p₀ ≥ 5 and p₁ ≥ 4 p₀, before any
upward rounding of the latter. -/
theorem printed_cost (r p : ℕ) (a : 5 ≤ r) (b : 4*r ≤ p) :
    iterateDie (fresh p) (6*(r+1)) ≠ none := by
  rw [Ne,two_phases (by omega : 0 < p)]
  omega

/-- For the parameters used in §§12–14
the first 14.3 deletion already costs more
than eleven τ₀ steps at unit dwell time. -/
theorem one_cost : iterateDie (fresh p₁) (11*(p₀+1)) ≠ none ∧
    iterateDie (fresh p₁) (12*(p₀+1)) = none := by
  rw [Ne,purge_cost,purge_cost]
  decide

/-- The two delays compared on p.149.
The p₁ lower delay invoked by that argument
is strictly shorter than the promised clean
interval even with equal upper and lower
dwell times. -/
theorem age_cost (l h : Time) (p : 0 < l) (k : l ≤ h) :
    p₁*l < (delta+1:Time)*tau p₀ h := by
  rw [tau,← mul_assoc]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left k
    (show 0 ≤ ((delta+1:Time)*(p₀+1)) by exact zero_le))
  exact mul_lt_mul_of_pos_right (by norm_num [delta,p₀,p₁]) p

/-- Even the full Purge delay fits
strictly inside the proposed interval for
the §12 parameters. -/
theorem cost_values : (delta+1)*(p₀+1) = 506 ∧ p₁ = 132 ∧
    2*p₁ < (delta+1)*(p₀+1) ∧ 4*((delta+1)*(p₀+1)) < 8*(2*p₁) := by decide

end
end Gacs.Paper.Fifteen
