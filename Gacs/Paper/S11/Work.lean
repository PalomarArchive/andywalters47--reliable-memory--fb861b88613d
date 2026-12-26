module

public import Gacs.Paper.S11.Restoration
public import Gacs.Paper.S05.Storage

/-! Summability and the quantitative smallness required in
§5.3 and (11.8). A work-period price is defined numerically.
Proving that it covers the particular simulated work period is
a distinct geometric question. -/

@[expose] public section

namespace Gacs.Paper.Eleven

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable {R : ℕ} [Band R] (r : 23 ≤ R) {η : ℝ} (e : 0 < η) (s : η ≤ threshold R) (n : ℕ)
include r e

/-- The work-period price is strictly larger than εₖ as
required in §5.3. -/
theorem work_gt : error R η n < workError R η n := by
  have a := area_ge r n
  exact lt_mul_of_one_lt_left (positive r e n).1 (by linarith)

/-- The normalized charge covers the stated work-period
price after the factor 4 is restored. -/
theorem paid_work : allowance R * workError R η n ≤ 4*normalized R η n := by
  have b := (positive r e n).1
  have d := zero_lt_one.trans_le (allowance_ge r).1
  have g := weight_ge r n
  have h : area R n ≤ weight R n^5 := g.2.trans
    ((pow_one _).symm.le.trans (pow_le_pow_right₀ g.1 (by decide : 1 ≤ 5)))
  unfold normalized workError
  calc
    _ ≤ allowance R * (4*weight R n^5*error R η n) := by gcongr
    _ = _ := by ring

include s

/-- The actual work-period price has a geometric majorant
linear in the original perturbation. -/
theorem work_bound :
    workError R η n ≤ (16*weight R 0^5*η)*(1/2:ℝ)^n := by
  apply (mul_le_mul_iff_right₀ (zero_lt_one.trans_le (allowance_ge r).1)).mp
  apply (paid_work r e n).trans
  apply (mul_le_mul_of_nonneg_left (geometric r e s n) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
  simp only [normalized,error]
  ring

/-- The whole sequence has a finite sum bounded by
32·(R Q₁ U′₁)⁵ times the perturbation, uniformly in all
choices of space-time point and horizon. -/
theorem work_sum : Summable (workError R η) ∧ ∑' j, workError R η j ≤ 32*weight R 0^5*η := by
  have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (16*weight R 0^5*η)
  have k := Summable.of_nonneg_of_le (fun j => (positive r e j).2.1.le) (work_bound r e s) h
  refine ⟨k,(Summable.tsum_le_tsum (work_bound r e s) k h).trans_eq ?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

/-- The infinite sum is small enough even for the
allowance on coin bias, not just the 1/6 test of §5.3. -/
theorem work_tiny : allowance R * ∑' j, workError R η j ≤ 4 := by
  have t := mul_le_mul_of_nonneg_left (work_sum r e s).2 (zero_le_one.trans (allowance_ge r).1)
  have u := first_half r e s
  simp only [normalized,error] at u
  linarith

/-- The work-period prices and restoration prices meet
both summability requirements used for prepared input. -/
theorem small_both : small (error R η) ∧ small (workError R η) := by
  have t := work_tiny r e s
  have a := (allowance_ge r).2
  have l : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have z : 100 ≤ allowance R := by nlinarith [one_le_pow₀ (n := 2) l]
  have low : ∑' j, workError R η j < 1/6 := by
    by_contra! d
    linarith [mul_le_mul z d (by norm_num) (zero_le_one.trans (allowance_ge r).1)]
  have w := (work_sum r e s).1
  have c := fun j => (work_gt r e j).le
  have g := Summable.of_nonneg_of_le (fun j => (positive r e j).1.le) c w
  exact ⟨⟨fun j => (positive r e j).1,g,(g.tsum_le_tsum c w).trans_lt low⟩,
    fun j => (positive r e j).2.1,w,low⟩

/-- The cumulative bias in (11.8) stays below 1/R² at
every level, including the first one. -/
theorem bias_tiny : 0 ≤ bias R η n ∧ bias R η n < 1/(R:ℝ)^2 := by
  have w := (work_sum r e s).1
  have z := (allowance_ge r).1
  have u := first_half r e s
  have b : allowance R * η ≤ normalized R η 0 := by
    simp only [normalized,error]
    have t : allowance R ≤ allowance R * weight R 0^5 :=
      le_mul_of_one_le_right (zero_le_one.trans z) (one_le_pow₀ (weight_ge r 0).1)
    exact mul_le_mul t (by linarith) e.le ((zero_le_one.trans z).trans t)
  have prefix_sum := w.sum_le_tsum (Finset.range n) (fun i _ => (positive r e i).2.1.le)
  have k : 0 ≤ bias R η n := add_nonneg e.le (Finset.sum_nonneg fun i _ => (positive r e i).2.1.le)
  have h : allowance R * bias R η n ≤ 5 := by
    rw [bias,mul_add]
    linarith [work_tiny r e s,mul_le_mul_of_nonneg_left prefix_sum (zero_le_one.trans z)]
  have p : 0 < R := by omega
  refine ⟨k,(lt_div_iff₀ (by positivity)).mpr ?_⟩
  linarith [mul_le_mul_of_nonneg_right (allowance_ge r).2 k]

end
end Gacs.Paper.Eleven
