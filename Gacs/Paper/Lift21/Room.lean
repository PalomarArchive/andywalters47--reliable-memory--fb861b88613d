module

public import Gacs.Paper.S21.Tuning

/-! C ← 21.11. Use 11.6’s actual charged periods to get a deterministic prefix of enough complete attempts, with the R in (21.12) included. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

variable (f : Layout) (n : ℕ) (c : ℝ)

/-- In (21.12) the factor 10λ is 15, τ₂=(p₂+1)T and L<5Q.
Keep the factor R in the time cost at all heights. -/
def ticks : ℕ := 75*(Twelve.p₂+1)
def duration := ticks * f.R * Q f.R n * upper f.R n
def rounds := f.a^(n+2) / ticks
/-- Free room in the layout, fixed before everything else. Growth in separate blocks uses it: the
number of blocks must beat the price of one, and the coins of one block must be nearly fair. -/
@[irreducible] def spare : ℝ := (2:ℝ)^(2^200)
theorem spare_pos : 0 < spare := by unfold spare; positivity
def speed := (2306:ℝ) * ticks + spare

/-- Converting (21.12) at a given size into an upper bound on
the duration of one attempt. -/
theorem attempt_time {L : ℕ} (h : L ≤ 5*Q f.R n) :
    15 * Twelve.tau Twelve.p₂ (upper f.R n) * f.R * L ≤ (duration f n : Time) := by
  have u : (L:Time) ≤ 5*(Q f.R n:Time) := by exact_mod_cast h
  calc
    _ ≤ 15 * Twelve.tau Twelve.p₂ (upper f.R n) * f.R * (5 * Q f.R n) :=
      mul_le_mul_of_nonneg_left u (by positivity)
    _ = _ := by unfold duration ticks Twelve.tau; push_cast; ring

/-- A fixed number of full attempts fits inside the first upper
period, leaving the second for the finish in 21.11. -/
theorem room : rounds f n * duration f n ≤ upper f.R (n+1) := by
  have p : f.R * f.a^(n+2) ≤ (2*f.K+1)*f.R*P f.R (n+1)+9+4 := by
    change f.R * f.a^(n+2) ≤ (2*f.K+1)*f.R*f.a^(n+2)+9+4
    exact le_trans (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_left _ (show 0 < 2*f.K+1 by omega))) (by omega)
  have r := (large_factors f.large n).2.2.1
  rw [Eleven.charge] at r
  have a : f.R * f.a^(n+2) * Q f.R n ≤ hiFactor f.R n :=
    le_trans (Nat.mul_le_mul_right _ p)
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 132)).trans r)
  calc
    _ = upper f.R n * (f.R * (rounds f n*ticks) * Q f.R n) := by
      unfold duration; ring
    _ ≤ upper f.R n * (f.R * f.a^(n+2) * Q f.R n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.div_mul_le_self _ _)))
    _ ≤ _ := Nat.mul_le_mul_left _ a

/-- The packet denominator at level n grows at least as quickly
as the required quadratic in its one-based index. -/
theorem quadratic : (n+1)^2 ≤ f.a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ f.a]
    exact le_trans (by ring_nf; omega : (n+1+1)^2 ≤ (n+1)^2*9)
      (Nat.mul_le_mul ih f.wide)

/-- A single layout margin, selected before the perturbation,
pays the needed number of attempts at every level. -/
theorem plentiful (hc : 1 < c) (h : speed * rate c f ≤ (f.a:ℝ)^2) :
    1152 * (rate c f + 1) * (↑(n+1:ℕ):ℝ)^2 ≤ rounds f n := by
  have pos : (0:ℝ) < ticks := by exact_mod_cast (by decide : 0 < ticks)
  have r := (rate_bounds c f hc).2.1
  have t : (f.a:ℝ)^(n+2) < (rounds f n:ℝ) * ticks + ticks := by
    exact_mod_cast Nat.lt_div_mul_add (a := f.a^(n+2)) (by decide : 0 < ticks)
  have w : (↑(n+1:ℕ):ℝ)^2 ≤ (f.a:ℝ)^n := by exact_mod_cast quadratic f n
  have k : 1 ≤ (↑(n+1:ℕ):ℝ)^2 := one_le_pow₀ (by norm_cast; omega)
  have l : (1152*(rate c f+1)+1)*(ticks:ℝ) ≤ (f.a:ℝ)^2 := by
    refine le_trans ?_ h
    have z := mul_nonneg spare_pos.le (show 0 ≤ rate c f by linarith)
    unfold speed
    nlinarith
  have g := mul_le_mul l w (by positivity) (sq_nonneg _)
  rw [pow_add,mul_comm ((f.a:ℝ)^n)] at t
  apply le_of_mul_le_mul_right _ pos
  linarith [mul_le_mul_of_nonneg_left k pos.le]

end
end Gacs.Paper.Lift21
