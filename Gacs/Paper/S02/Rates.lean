module

public import Gacs.Paper.S02.PCA

/-! Gács, math/0003117v2, pp. 17–20. Definitions 2.16,
2.17 and 2.20 and the discrete approximants preceding 2.18.
This file does not assert convergence of the approximations. -/

@[expose] public section

namespace Gacs.Paper
open Gacs.Strong (Word Triple Table)
noncomputable section

structure Rates (q : ℕ) where
  entry : Triple q → Word q → ℝ
  nonneg : ∀ r s, 0 ≤ entry r s
  diagonal : ∀ r, entry r r.2.1 = 0

variable {q : ℕ} (R : Rates q) {δ : ℝ}

def noisyRates := ∀ r s, s ≠ r.2.1 → 0 < R.entry r s

def nearRates (R' : Rates q) (ε : ℝ) :=
  ∀ r s, |R'.entry r s - R.entry r s| < ε

def intensity (r : Triple q) := ∑ s, R.entry r s

/-- The normalization in Definition 2.16 means summing all
rates gives exactly the total rate of departure from the
central symbol. -/
theorem off_diagonal (r : Triple q) :
    intensity R r = ∑ s ∈ Finset.univ.erase r.2.1, R.entry r s := by
  unfold intensity
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r.2.1),R.diagonal,add_zero]

def ceiling := 1 + ∑ r, intensity R r

/-- The finite alphabet bounds every row's total departure
rate strictly below one common positive constant. -/
theorem bound_rate (r : Triple q) : 0 ≤ intensity R r ∧ intensity R r < ceiling R := by
  have z (v : Triple q) : 0 ≤ intensity R v := Finset.sum_nonneg fun _ _ => R.nonneg _ _
  have h := Finset.single_le_sum (f := intensity R) (fun i _ => z i) (Finset.mem_univ r)
  exact ⟨z _,h.trans_lt (lt_one_add _)⟩

def smallStep (δ : ℝ) := 0 < δ ∧ ∀ r, δ * intensity R r < 1

/-- All sufficiently small positive discretization intervals
are admissible simultaneously on every input. -/
theorem sufficiently_small : ∃ a : ℝ, 0 < a ∧ ∀ δ, 0 < δ → δ ≤ a → smallStep R δ := by
  have h : 0 < ceiling R := lt_of_le_of_lt (bound_rate R default).1 (bound_rate R default).2
  refine ⟨(ceiling R)⁻¹,inv_pos.mpr h,fun δ pos le => ⟨pos,fun r => ?_⟩⟩
  have upper := mul_le_mul_of_nonneg_right le h.le
  rw [inv_mul_cancel₀ h.ne'] at upper
  exact (mul_lt_mul_of_pos_left (bound_rate R r).2 pos).trans_le upper

def approximant (δ : ℝ) (r : Triple q) (s : Word q) :=
  if s = r.2.1 then 1 - δ * intensity R r else δ * R.entry r s

/-- The matrix entries in the construction on page 18 are
nonnegative for all the admissible discretization intervals. -/
theorem approximant_nonneg (h : smallStep R δ) (r : Triple q) (s : Word q) :
    0 ≤ approximant R δ r s := by
  unfold approximant
  split
  · exact sub_nonneg.mpr (h.2 _).le
  · exact mul_nonneg h.1.le (R.nonneg _ _)

/-- Every row of the discrete approximation has mass one.
No normalization of the rates besides the zero diagonal is
assumed. -/
theorem approximant_total (δ : ℝ) (r : Triple q) :
    ∑ s, approximant R δ r s = 1 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r.2.1)]
  have e : ∑ s ∈ Finset.univ.erase r.2.1, approximant R δ r s = δ * intensity R r := by
    rw [off_diagonal,Finset.mul_sum]
    exact Finset.sum_congr rfl fun s hs => ite_eq_right (Finset.mem_erase.mp hs).1
  rw [e,approximant,ite_eq_left rfl,add_sub_cancel]

def discretize (h : smallStep R δ) : Table q where
  entry := approximant R δ
  total := approximant_total R δ
  range r s := ⟨approximant_nonneg R h r s,
    (Finset.single_le_sum (f := approximant R δ r)
      (fun i _ => approximant_nonneg R h r i) (Finset.mem_univ s)).trans_eq
        (approximant_total R δ r)⟩

/-- A noisy rate matrix induces a strictly positive discrete
matrix for every interval in the proved open range. -/
theorem noisy_approximation (a : noisyRates R) (h : smallStep R δ) :
    noisy (discretize R h) := by
  intro s r
  change 0 < approximant R δ r s
  unfold approximant
  split
  · exact sub_pos.mpr (h.2 r)
  next ne => exact mul_pos h.1 (a r s ne)

end
end Gacs.Paper
