module

public import Gacs.Paper.Lift21.Joint

/-! C ← 21.11. A growth attempt fails when at least one of a small number of disjoint stopped observations is adverse. Compute a price for that union without a posterior refund or new independence premise. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

open Seven (Paths Process Region Draw Budget allocated restricted onRow replace)
variable {q : ℕ} {P : Seven.Wide.Noise q} {V : Region} {ι : Type}
  {I : Finset ι} {K : ι → Process q} {U : ι → Paths q → Region} {p : ι → ℝ≥0∞}

def used (I : Finset ι) (U : ι → Paths q → Region) (w : Paths q) : Region :=
  Seven.over I (fun i => U i w)

def rest (I : Finset ι) (K : ι → Process q) : Process q :=
  fun n w => ∏ i ∈ I, (1 - K i n w)

/-- The product of unpaid fractions lies in the unit interval
even when the original reserves can exceed one. -/
theorem rest_le (I : Finset ι) (K : ι → Process q) (n : ℕ) (w : Paths q) :
    rest I K n w ≤ 1 :=
  Finset.prod_le_one fun _ _ => tsub_le_self

/-- Measurability of the unpaid product at any row. -/
theorem rest_meas (a : ∀ i ∈ I, Budget P V (p i) (K i)) (n : ℕ) :
    Measurable (rest I K n) :=
  Finset.measurable_prod _ fun i hi => measurable_const.sub ((a i hi).meas n)

/-- Even when the allocations depend on past observations,
the product depends only on their union in a fresh row. -/
theorem rest_alloc (u : ∀ i ∈ I, allocated (K i) (U i)) :
    allocated (rest I K) (used I U) := by
  intro n w a b h
  apply Finset.prod_congr rfl
  intro i hi
  exact congrArg (fun z : ℝ≥0∞ => 1-z) (u i hi n w a b
    (fun x hx => h x ⟨i,hi,hx⟩))

end
end Gacs.Paper.Lift21
