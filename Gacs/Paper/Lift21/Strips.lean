module

public import Gacs.Paper.Lift21.Joint
public import Gacs.Paper.Lift21.Rates

/-! C → B, (21.19)–(21.23) on the entire line. A strip reserves all dates in its spatial band. This allows earlier damage windows and avoids a past-measurability assumption at the nominal starting date. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

variable (f : Layout) (n : ℕ) (a x y : ℤ)

def span : ℤ := C₁ * (B f.R n:ℤ)

def band : Seven.Region :=
  {z | a - span f n ≤ z.1 ∧ z.1 < a+2*span f n}

def roomL := a - span f (n+1) + span f n
def roomR := a + 2*span f (n+1) - span f n

def centers : Finset ℤ :=
  ((Finset.range (widthCount f n)).image
    (fun i : ℕ => roomL f n a + (i:ℤ) * B f.R n)).filter
      (fun d => d + span f n ≤ roomR f n a)

def pairs : Finset (ℤ × ℤ) :=
  (centers f n a ×ˢ centers f n a).filter
    (fun z => 3*span f n ≤ |z.1-z.2|)

/-- The half-open supports of the two incoming reserves are disjoint
at the exact D21.13 separation, including equality. -/
theorem separate (h : 3*span f n ≤ |x-y|) :
    Disjoint (band f n x) (band f n y) := by
  apply Set.disjoint_left.mpr
  intro z l r
  change x - span f n ≤ z.1 ∧ z.1 < x+2*span f n at l
  change y - span f n ≤ z.1 ∧ z.1 < y+2*span f n at r
  rcases le_abs.mp h with h | h <;> omega

/-- The induction pays for each incoming interval out of the
same outer strip. Reserve a full lower margin at each end. -/
theorem inside (h : x ∈ centers f n a) :
    band f n x ⊆ band f (n+1) a := by
  obtain ⟨k,v⟩ := Finset.mem_filter.mp h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp k
  have p : 0 ≤ (i:ℤ)*B f.R n := by positivity
  intro z g
  simp only [band,Set.mem_ofPred_eq,roomL,roomR] at g v ⊢
  omega

/-- The number of ordered separated pairs includes arbitrary
unaligned positions of the original translate. -/
theorem pair_count : (pairs f n a).card ≤ (widthCount f n)^2 := by
  have k : (centers f n a).card ≤ widthCount f n := by
    refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_range]
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product,sq]
  exact Nat.mul_le_mul k k

variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Image b)

def fundedAt (j : ℕ) := ∀ z, paid m (band b.plan j z)
  (poor m u j z) (σ c b.plan j)

def pairEvent : Set (Sample b) :=
  {w | ∃ z ∈ pairs b.plan n a, w ∈ poor m u n z.1 ∩ poor m u n z.2}

/-- Uniform starts make every initial failure null. Exceptional
paths with another initial row are given no pointwise obligation. -/
theorem first : fundedAt m u 0 := by
  intro z
  refine Seven.insured_mono (Seven.pointwise m.μ
    (Seven.impossible m.matrix (band b.plan 0 z) 0)) (Set.Subset.refl _) ?_ zero_le
  filter_upwards [m.runs.2.1] with w e
  intro fail
  apply False.elim
  apply fail
  simpa only [start,rise,Finset.range_zero,Finset.sum_empty,mul_zero,Nat.cast_zero]
    using initial_blue u e z

/-- The strengthened invariant gives precisely the joint estimate
required by B. It quantifies over every finite set of integer starts. -/
theorem distribution (h : fundedAt m u n) : probabilistic m u n := by
  intro I sep
  apply joint (m := m) (reg := band b.plan n) (A := poor m u n)
    (p := σ c b.plan n) (I := I) (fun i _ => h i) (by unfold σ Adaptive.sigma; positivity)
  intro i hi j hj e
  apply separate
  simpa only [span,mul_assoc] using sep i hi j hj e

end
end Gacs.Paper.Lift21
