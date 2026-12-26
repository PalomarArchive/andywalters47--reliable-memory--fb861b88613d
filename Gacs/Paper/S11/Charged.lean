module

public import Gacs.Paper.S11.Layout

/-! G. Physical cost of the §17.2 repeated windows and the
§14.7 retry lock on the deployed, fully charged scheduled band.
The generic Band bound is unchanged. -/

@[expose] public section

namespace Gacs.Paper.Eleven
open MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace Layout

variable (f : Layout) (n : ℕ)

private theorem floor_cost :
    32075*9^n*(f.R*Q f.R n) ≤ loFactor f.R n := by
  have a := f.wide
  have b : 3 ≤ 2*f.K+1 := by have := f.positive; omega
  have h : 81*9^n ≤ P f.R (n+1) := by
    rw [(pack_eq f _).1]
    convert (Nat.pow_le_pow_left a (n+1+1)) using 1
    ring
  have g : 32076*9^n*(f.R*Q f.R n) ≤ U f.R n := by
    rw [charge]
    calc
      _ = 132 * ((3*f.R*(81*9^n))*Q f.R n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((Nat.mul_le_mul
         (Nat.mul_le_mul_right _ b) h).trans (Nat.le_add_right _ 13)))
  have q : 1 ≤ P f.R n := by
    have := (base_factors f.large n).2
    omega
  have c : U f.R n = loFactor f.R n + f.R * Q f.R n := by
    unfold U loFactor
    rw [show P f.R n = (P f.R n-1)+1 from (Nat.sub_add_cancel q).symm]
    rw [Nat.add_sub_cancel]
    ring
  rw [c] at g
  have r := Nat.mul_le_mul_right (f.R*Q f.R n) (show 1 ≤ 9^n by exact Nat.one_le_pow _ _ (by decide))
  linarith only [r,g]

private theorem cap :
    9*(1000071*9^n - 71) * hiFactor f.R n ≤
      (1000071*9^(n+1) - 71)*loFactor f.R n := by
  have g := floor_cost f n
  have q : 1 ≤ P f.R n := by have := (base_factors f.large n).2; omega
  have h : hiFactor f.R n = loFactor f.R n + 2*(f.R*Q f.R n) := by
    unfold hiFactor loFactor
    rw [show P f.R n = (P f.R n-1)+1 from (Nat.sub_add_cancel q).symm,Nat.add_sub_cancel]
    ring
  rw [h,pow_succ]
  have r : 0 < 9^n := pow_pos (by decide) _
  have u : 1000071*9^n - 71 + 71 = 1000071*9^n := by omega
  have v : 1000071*(9^n*9) - 71 = 9*(1000071*9^n - 71) + 568 := by omega
  rw [v,mul_add,add_mul _ 568]
  apply Nat.add_le_add_left
  calc
    _ ≤ 568 * (32075*9^n*(f.R*Q f.R n)) := by
      rw [show 9*(1000071*9^n - 71) * (2*(f.R*Q f.R n)) =
        (18*(1000071*9^n - 71))*(f.R*Q f.R n) by ring,
        ← Nat.mul_assoc 568]
      exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := Nat.mul_le_mul_left _ g

/-- The upper/lower ratio is below 1.000071 at every level.
No choice of larger parameters is required for this estimate. -/
theorem tight :
    1000000*upper f.R n ≤ 1000071*lower f.R n := by
  have p : 1000000*9^n*upper f.R n ≤ (1000071*9^n-71)*lower f.R n := by
    induction n with
    | zero => simp [upper,lower]
    | succ n ih =>
      rw [upper,lower]
      calc
        _ = (9*hiFactor f.R n)*(1000000*9^n*upper f.R n) := by ring
        _ ≤ (9*hiFactor f.R n)*((1000071*9^n-71)*lower f.R n) :=
          Nat.mul_le_mul_left _ ih
        _ = 9*(1000071*9^n-71)*hiFactor f.R n*lower f.R n := by ring
        _ ≤ _ := by
          convert Nat.mul_le_mul_right (lower f.R n) (cap f n) using 1
          ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 9^n from pow_pos (by decide) _)
  convert p.trans (Nat.mul_le_mul_right (lower f.R n) (Nat.sub_le (1000071*9^n) 71))
    using 1 <;> ring

/-- At the deployed speeds, 403 lower dwells cover the entire
402-upper-dwell retry exclusion. This is a bound, not a rule change. -/
theorem lock_cost : 402 * upper f.R n ≤ 403 * lower f.R n := by
  have := f.tight n
  omega

/-- The deployed repeated-window charge, including the first partial
dwell, fits 2,095,850 lower dwells. The reserve is unchanged. -/
theorem windows_cost : 2095700*upper f.R n + lower f.R n ≤ 2095850*lower f.R n := by
  have := f.tight n
  omega

end Layout
end
end Gacs.Paper.Eleven
