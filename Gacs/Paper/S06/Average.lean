module

public import Gacs.Paper.S06.Cylinders
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Tactic.Linarith

/-! §6.1, Definition 6.3. Time averaging along a Markov trajectory.
This supplies the finite estimate behind the compactness argument. -/

@[expose] public section

namespace Gacs.Paper.P18

open Mathathon.P18 MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section

variable {k : ℕ}

abbrev Rows (k : ℕ) := ℕ → ProbabilityMeasure (Space k)

def evolve (T : LocalRule k) (p : Rows k) : Prop :=
  ∀ t, ((p (t+1)) : Measure (Space k)) = (p t : Measure _).bind (transitionKernel T)

def avg (p : Rows k) (n : ℕ) : ProbabilityMeasure (Space k) :=
  ⟨((n:ℝ≥0∞)+1)⁻¹ • ∑ j ∈ Finset.range (n+1), (p j : Measure _), by
    constructor
    rw [smul_apply,smul_eq_mul,sum_apply]
    simp only [measure_univ,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one,mul_one]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

/-- The probability of a measurable event under the time average is
its average probability over the first n+1 rows. -/
theorem avg_mass (p : Rows k) (n : ℕ) (E : Set (Space k)) :
    (avg p n : Measure _).real E =
      (∑ j ∈ Finset.range (n+1), (p j : Measure _).real E) / (n+1:ℝ) := by
  unfold Measure.real
  change ((((n:ℝ≥0∞)+1)⁻¹ • ∑ j ∈ Finset.range (n+1), (p j : Measure _)) E).toReal = _
  rw [smul_apply,smul_eq_mul,sum_apply,ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_add (by simp) (by simp),ENNReal.toReal_natCast,
    ENNReal.toReal_one,ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),div_eq_inv_mul]

/-- Applying the transition to an average of successive rows shifts
that average forward by one row. -/
theorem avg_step (T : LocalRule k) (p : Rows k) (h : evolve T p) (n : ℕ) :
    (avg p n : Measure _).bind (transitionKernel T) =
      (avg (fun j => p (j+1)) n : Measure _) := by
  ext E hE
  rw [Measure.bind_apply hE (transitionKernel T).aemeasurable]
  change ∫⁻ η, transitionKernel T η E ∂(((n:ℝ≥0∞)+1)⁻¹ •
      ∑ j ∈ Finset.range (n+1), (p j : Measure _)) =
      (((n:ℝ≥0∞)+1)⁻¹ • ∑ j ∈ Finset.range (n+1), (p (j+1) : Measure _)) E
  rw [lintegral_smul_measure,lintegral_finsetSum_measure,smul_apply,sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [h j,Measure.bind_apply hE (transitionKernel T).aemeasurable]

/-- At a finite date the exact defect of stationarity is a difference
of two endpoint probabilities divided by the number of rows. -/
theorem avg_difference (T : LocalRule k) (p : Rows k) (h : evolve T p) (n : ℕ)
    (E : Set (Space k)) :
    ((avg p n : Measure _).bind (transitionKernel T)).real E - (avg p n : Measure _).real E =
      ((p (n+1) : Measure _).real E - (p 0 : Measure _).real E) / (n+1:ℝ) := by
  rw [avg_step T p h,avg_mass,avg_mass,← sub_div,← Finset.sum_sub_distrib]
  exact congrArg (fun a : ℝ => a / (n+1:ℝ))
    (Finset.sum_range_sub (fun j => (p j : Measure _).real E) (n+1))

/-- The difference between the probability of an event under the
average and under its one-step image tends to zero. -/
theorem avg_limit (T : LocalRule k) (p : Rows k) (h : evolve T p) (E : Set (Space k)) :
    Tendsto (fun n => ((avg p n : Measure _).bind (transitionKernel T)).real E -
      (avg p n : Measure _).real E) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => abs_nonneg _) ?_
  intro n
  simp only [Function.comp_apply,avg_difference T p h,abs_div,
    abs_of_nonneg (show (0:ℝ) ≤ n+1 by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have A (j : ℕ) : (p j : Measure _).real E ≤ 1 := measureReal_le_one
  have B (j : ℕ) : 0 ≤ (p j : Measure _).real E := measureReal_nonneg
  rw [abs_le]
  constructor <;> linarith [A n.succ,A 0,B n.succ,B 0]

/-- A uniform gap in the probability of a fixed event persists under
time averaging, for the same number of steps on both trajectories. -/
theorem avg_gap (p q : Rows k) (E : Set (Space k)) (δ : ℝ)
    (h : ∀ j, δ ≤ (p j : Measure _).real E - (q j : Measure _).real E) (n : ℕ) :
    δ ≤ (avg p n : Measure _).real E - (avg q n : Measure _).real E := by
  rw [avg_mass,avg_mass,← sub_div,← Finset.sum_sub_distrib,le_div_iff₀ (by positivity)]
  have g := Finset.sum_le_sum (s := Finset.range (n+1)) fun j _ => h j
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    mul_comm δ] using g

end
end Gacs.Paper.P18
