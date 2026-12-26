module

public import Gacs.Printed.S07.Stopping

/-! §7.3, Definition 7.13. Both media use the same filtration.
Their event functions are pulled back to the common probability
space before forming (7.13). These finite systems may use different
numbers of factors in their different alternatives. -/

@[expose] public section

namespace Gacs.Printed.Seven
open Gacs Gacs.Paper

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open scoped ENNReal Classical
noncomputable section

variable {Ω α β : Type} {A : Clock Ω} {V : Rectangle}

structure Call (A : Clock Ω) (V : Rectangle) (α : Type) where
  interval : Interval
  select : Selector A interval α
  inside : ∀ w, select.atDate w ∈ times (region V)
  contained : ∀ w, Seven.contained (select.choose w).2 V

structure Expansion (A : Clock Ω) (V : Rectangle) (α : Type) where
  n : ℕ
  k : Fin n → ℕ
  term : ∀ i, Fin (k i) → Call A V α
  disjoint : ∀ i w, disjointWindows Finset.univ (fun j => ((term i j).select.choose w))

variable [MeasurableSpace Ω] (T : Tests Ω α) (R : Expansion A V α)

def alternative (i : Fin R.n) := {w | ∀ j, w ∈ g T ((R.term i j).select.choose w)}

def detected := {w | ∃ i, w ∈ alternative T R i}

def realized (w : Ω) :=
  ∑ i : Fin R.n, ∏ j : Fin (R.k i), b T ((R.term i j).select.choose w).1

def printed713 (μ : Measure Ω) (D : Set Ω) (d : ℝ≥0∞) :=
  (∀ᵐ w ∂μ, w ∈ D → w ∈ detected T R) ∧ (∀ᵐ w ∂μ, realized T R w ≤ d)

def printedCanonical (μ : Measure Ω) (A : Clock Ω) (U : Tests Ω β) :=
  ∀ a V, ∃ R : Expansion A V α, printed713 T R μ (g U (a,V)) (b U a)

/-- If the lower terms have predetermined upper prices whose
sum of products fits, the price clause of (7.13) follows pathwise. -/
theorem dominates {d : ℝ≥0∞} (p : ∀ i, Fin (R.k i) → ℝ≥0∞)
    (cap : ∀ i j w, b T ((R.term i j).select.choose w).1 ≤ p i j)
    (cost : (∑ i, ∏ j, p i j) ≤ d) (w : Ω) : realized T R w ≤ d := by
  refine le_trans ?_ cost
  apply Finset.sum_le_sum
  intro i _
  exact Finset.prod_le_prod fun j _ => cap i j w

/-- With fixed prices, domination can use those very prices,
so this strengthening leaves deterministic charges unchanged. -/
theorem fixed_prices {d : ℝ≥0∞} (p : ∀ i, Fin (R.k i) → ℝ≥0∞)
    (fixed : ∀ i j w, b T ((R.term i j).select.choose w).1 = p i j)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (bound : ∀ᵐ w ∂μ, realized T R w ≤ d) :
    (∑ i, ∏ j, p i j) ≤ d := by
  obtain ⟨w,h⟩ := bound.exists
  simpa only [realized,fixed] using h

end
end Gacs.Printed.Seven
