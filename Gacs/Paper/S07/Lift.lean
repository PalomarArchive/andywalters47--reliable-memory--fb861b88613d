module

public import Gacs.Paper.S07.Selected

/-! §7.3. Replacement of Theorem 7.2 for the discrete application,
after the failures concerning (7.11) and (7.13). Keep each event
cover and selection, but set the maximum cost of each factor
before any branch has been seen. In particular there are no
changes to the second clause for fixed-price factors. -/

@[expose] public section

namespace Gacs.Paper.Seven

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open Wide (Noise upper Obeys)
open scoped ENNReal Classical
noncomputable section


variable {q : ℕ} {P : Noise q} {α β : Type} {V : Rectangle} {μ : Measure (Paths q)}
    {T : Tests (Paths q) α} {U : Tests (Paths q) β} {D : Set (Paths q)} {d : ℝ≥0∞}

def prepaid (T : Tests (Paths q) α) (R : Expansion (filtration q) V α)
    (μ : Measure (Paths q)) (D : Set (Paths q)) (d : ℝ≥0∞) :=
  (∀ᵐ w ∂μ, w ∈ D → w ∈ detected T R) ∧
    ∃ p : ∀ i, Fin (R.k i) → ℝ≥0∞,
      (∀ i j w, b T ((R.term i j).select.choose w).1 ≤ p i j) ∧ (∑ i, ∏ j, p i j) ≤ d

def prepaidCanonical (T : Tests (Paths q) α) (μ : Measure (Paths q)) (U : Tests (Paths q) β) :=
  ∀ a V, ∃ R : Expansion (filtration q) V α, prepaid T R μ (g U (a,V)) (b U a)

variable {R : Expansion (filtration q) V α}

/-- All prepaid simulations are canonical in the printed sense
on this class of bounded finite-valued selectors. -/
theorem printed_of_prepaid (h : prepaidCanonical T μ U) :
    printedCanonical T μ (filtration q) U := by
  intro a V
  obtain ⟨R,h,p,cap,cost⟩ := h a V
  exact ⟨R,h,Filter.Eventually.of_forall (dominates T R p cap cost)⟩

/-- If only the rectangles vary and all test prices are fixed,
(7.13) is exactly the prepaid criterion for that expansion. -/
theorem unchanged [IsProbabilityMeasure μ] (p : ∀ i, Fin (R.k i) → ℝ≥0∞)
    (fixed : ∀ i j w, b T ((R.term i j).select.choose w).1 = p i j) :
    prepaid T R μ D d ↔ printed713 T R μ D d := by
  constructor
  · rintro ⟨h,p,c,l⟩
    exact ⟨h,Filter.Eventually.of_forall (dominates T R p c l)⟩
  · rintro ⟨h,l⟩
    exact ⟨h,p,fun i j w => (fixed i j w).le,fixed_prices T R p fixed μ l⟩

/-- Pay for each alternative by multiplying its disjoint
conditional charges. Pay for all alternatives by addition.
The result is supported in the original upper rectangle. -/
theorem lift_event (h : backed P μ T) (a : prepaid T R μ D d) :
    insured P μ (region V) D d := by
  obtain ⟨impl,p,cap,cost⟩ := a
  have each (i : Fin R.n) :
      insured P μ (region V) (alternative T R i) (∏ j, p i j) := by
    have L := selected_product (s := Finset.univ) (p := p i) (V := region V) h
      (fun j => (R.term i j).interval) (fun j => (R.term i j).select)
      (fun j _ => cap i j) (fun j _ => (R.term i j).contained) (R.disjoint i)
    simpa only [alternative,Finset.mem_univ,forall_true_left] using L
  have S := insured_sum (s := Finset.univ) (A := alternative T R)
    (p := fun i => ∏ j, p i j) (fun i _ => each i)
  refine insured_mono S (Set.Subset.refl _) ?_ cost
  filter_upwards [impl] with w hw member
  obtain ⟨i,win⟩ := hw member
  exact ⟨i,Finset.mem_univ _,win⟩

/-- The same support and payment criterion on local conditions
passes to the next medium. This makes the repaired implication
iterable on the common probability space. -/
theorem lift_backed (h : backed P μ T) (a : prepaidCanonical T μ U) :
    backed P μ U := by
  rintro ⟨k,V⟩
  obtain ⟨_,l⟩ := a k V
  exact lift_event h l

/-- At each upper level the lifted estimate yields exactly the
ordinary earlier-event bound (7.7). -/
theorem lift_ordinary [IsProbabilityMeasure μ] (r : Obeys line P μ)
    (h : backed P μ T) (a : prepaidCanonical T μ U) : Ordinary U μ (filtration q) :=
  ordinary_of_backed r (lift_backed h a)

/-- At each upper level the same estimate also yields the
stopped product inequality with deterministic price caps. -/
theorem lift_stopped [IsProbabilityMeasure μ] (r : Obeys line P μ)
    (h : backed P μ T) (a : prepaidCanonical T μ U)
    {J : Interval} {ι : Type} {s : Finset ι} {p : ι → ℝ≥0∞}
    (C : ι → Selector (filtration q) J β)
    (cap : ∀ i ∈ s, ∀ w, b U ((C i).choose w).1 ≤ p i)
    (sep : ∀ w, disjointWindows s (fun i => (C i).choose w))
    {H : Set (Paths q)} (known : earlier (filtration q) J.lo H) :
    μ (H ∩ jointEvent U s C) ≤ μ H * ∏ i ∈ s, p i :=
  stopped r (lift_backed h a) C cap sep known

end
end Gacs.Paper.Seven
