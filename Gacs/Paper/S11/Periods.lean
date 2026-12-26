module

public import Gacs.Paper.S11.Parameters

/-! Uniform bound (11.2) by a telescoping rational
estimate, and the physical scales needed by Lemma 10.5.
The upper ratio is the true U′+RQ, including its excess
over the nominal work period. -/

@[expose] public section

namespace Gacs.Paper.Eleven

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable {R : ℕ} [τ : Band R] (r : 23 ≤ R) (n : ℕ)
include r

/-- The next dwell ratio fits the proposed telescoping
factor. The cost of the step is bounded using only Pₖ. -/
theorem next_ratio :
    (3*n+2)*(n+2)*hiFactor R n ≤ (3*n+5)*(n+1)*loFactor R n := by
  have p : 9*(n+1)^2 ≤ P R n :=
    τ.lower n
  have e : 1 ≤ P R n := by have := (base_factors r n).2; omega
  have amount : 6*n^2+16*n+9 ≤ P R n := by nlinarith
  have step : (3*n+2)*(n+2)*(P R n+1) ≤ (3*n+5)*(n+1)*(P R n-1) := by
    have q : P R n = (P R n-1)+1 := (Nat.sub_add_cancel e).symm
    rw [q] at amount
    rw [q,Nat.add_sub_cancel]
    nlinarith
  unfold hiFactor loFactor
  rw [mul_add,mul_add ((3*n+5)*(n+1))]
  apply Nat.add_le_add
  · convert Nat.mul_le_mul_right (R*Q R n) step using 1 <;> ring
  · apply Nat.mul_le_mul_right
    nlinarith

/-- At printed level k the upper-to-lower dwell ratio is
at most 3/2 − 1/(2k), uniformly over all finite heights. -/
theorem ratio :
    2*(n+1)*upper R n ≤ (3*n+2)*lower R n := by
  induction n with
  | zero => simp [upper,lower]
  | succ n ih =>
    have a := next_ratio r n
    rw [upper,lower]
    calc
      _ ≤ (3*n+2)*(n+2)*hiFactor R n * lower R n / (n+1) := by
        apply Nat.le_div_iff_mul_le (by omega) |>.mpr
        convert Nat.mul_le_mul_right ((n+2)*hiFactor R n) ih using 1 <;> ring
      _ ≤ _ := by
        apply Nat.div_le_of_le_mul
        convert Nat.mul_le_mul_right (lower R n) a using 1
        ring

/-- The supremum in (11.2) is bounded by 3/2, strictly below 2. -/
theorem lambda : (⨆ n, (upper R n:ℝ) / lower R n) ≤ 3/2 := by
  apply ciSup_le
  intro n
  have d := (scales_pos r n).2.1
  have t : 2*upper R n ≤ 3*lower R n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n+1 by omega)
    have f := (ratio r n).trans (Nat.mul_le_mul_right (lower R n)
      (show 3*n+2 ≤ 3*(n+1) by omega))
    convert f using 1 <;> ring
  have t' : 2*(upper R n:ℝ) ≤ 3*lower R n := by exact_mod_cast t
  rw [div_le_iff₀ (by positivity)]
  linarith

def period (r : 23 ≤ R) (n : ℕ) : Ten.Period where
  lower := lower R n
  upper := upper R n
  pos := by exact_mod_cast (scales_pos r n).2.1
  ordered := by exact_mod_cast ordered r n

def size (r : 23 ≤ R) (n : ℕ) : Ten.Size where
  B := B R n
  T := upper R n
  space := (scales_pos r n).1
  period := by exact_mod_cast (scales_pos r n).2.2

def step (r : 23 ≤ R) (n : ℕ) : Ten.Step (size r n) (size r (n+1)) where
  Q := Q R n
  width := rfl
  wideW := by
    change 240*B R n ≤ B R n * Q R n
    rw [mul_comm]
    apply Nat.mul_le_mul_left
    exact le_trans (show 240 ≤ 23^2 by norm_num)
      ((Nat.pow_le_pow_left r 2).trans (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0 < 23) r) (Nat.le_add_left 2 n)))
  bigH := by
    obtain ⟨l,g,e,_⟩ := large_factors r n
    have bound := Nat.mul_le_mul_left (upper R n) (l.trans (g.trans e))
    rw [mul_comm] at bound
    change 23*(upper R n:ℝ) ≤ (upper R (n+1):ℝ)
    exact_mod_cast (show 23*upper R n ≤ upper R (n+1) from bound)

def scales (r : 23 ≤ R) : Ten.Scales where
  size := size r
  first := by simp [size,B,upper,Ten.bottomSize]
  step := step r

/-- No ceiling is needed in the temporal grid for these
actual integral periods. -/
theorem true_ratio : (size r (n+1)).T / (size r n).T = hiFactor R n := by
  apply (div_eq_iff (size r n).period.ne').mpr
  simp only [size,upper,Nat.cast_mul]
  rw [mul_comm]

end
end Gacs.Paper.Eleven
