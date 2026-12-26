module

public import Gacs.Paper.S21.Endgame

/-! C → B. Section 21.14 uses a simultaneous estimate on an arbitrary finite family. We strengthen the induction to a reserve in the sense of §7 on each individual strip. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} {c : ℝ} {m : Trial b c}
    {V W R : Seven.Region} {E F : Set (Sample b)} {p q : ℝ}

def paid (m : Trial b c) (V : Seven.Region) (E : Set (Sample b)) (p : ℝ) :=
  Seven.insured m.matrix m.μ V E (ENNReal.ofReal p)

/-- Spend an existing reserve on a smaller event within a larger region.
We allow exceptional paths of measure zero under this very trial. -/
theorem reduce (h : paid m V E p) (a : V ⊆ W)
    (e : ∀ᵐ w ∂m.μ, w ∈ F → w ∈ E) (d : p ≤ q) : paid m W F q :=
  Seven.insured_mono h a e (ENNReal.ofReal_le_ofReal d)

/-- For the damage, prior pair and stalling alternatives of (21.23),
addition of prices needs no disjointness inside the one rectangle. -/
theorem add (a : paid m V E p) (d : paid m V F q) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    paid m V (E ∪ F) (p+q) := by
  obtain ⟨A,_,pa,ea⟩ := Seven.cover_ae a
  obtain ⟨B,_,pb,eb⟩ := Seven.cover_ae d
  unfold paid
  rw [ENNReal.ofReal_add hp hq]
  refine Seven.insured_mono (Seven.pointwise m.μ (Seven.either pa pb))
    (Set.union_subset (Set.Subset.refl _) (Set.Subset.refl _)) ?_ le_rfl
  filter_upwards [ea,eb] with w ha hb
  exact fun i => Or.imp ha hb i

/-- Two separated incoming failures can be charged to their joint
support, even when both depend on the same earlier configurations. -/
theorem pair (a : paid m V E p) (d : paid m W F p) (hp : 0 ≤ p)
    (dis : Disjoint V W) (l : V ⊆ R) (r : W ⊆ R) :
    paid m R (E ∩ F) (p^2) := by
  obtain ⟨A,_,pa,ea⟩ := Seven.cover_ae a
  obtain ⟨B,_,pb,eb⟩ := Seven.cover_ae d
  unfold paid
  rw [ENNReal.ofReal_pow hp,sq]
  refine Seven.insured_mono (Seven.pointwise m.μ (Seven.both pa pb dis))
    (Set.union_subset l r) ?_ le_rfl
  filter_upwards [ea,eb] with w ha hb
  exact fun i => ⟨ha i.1,hb i.2⟩

variable {ι : Type} {I : Finset ι} {A : ι → Set (Sample b)}

/-- A finite union of alternatives costs at most its cardinality times
the common price. Its members never have to be independent. -/
theorem count (a : ∀ i ∈ I, paid m V (A i) p) :
    paid m V {w | ∃ i ∈ I, w ∈ A i} (I.card * p) := by
  unfold paid
  rw [← nsmul_eq_mul, ENNReal.ofReal_nsmul, ← Finset.sum_const]
  exact Seven.insured_sum (A := A) a

/-- The full intersection estimate, including mixed alternatives.
Independence is used only on fresh draws in disjoint spatial slices.
No independence of old events or of decoded histories is assumed. -/
theorem joint {reg : ι → Seven.Region}
    (a : ∀ i ∈ I, paid m (reg i) (A i) p) (h : 0 ≤ p)
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (reg i) (reg j)) :
    m.μ.real {w | ∀ i ∈ I, w ∈ A i} ≤ p^I.card := by
  have data := fun i hi => Seven.cover_ae (a i hi)
  choose! D md cert incl using data
  have cov := Seven.product (s := I) (regions := reg) (events := D)
    (cost := fun _ => ENNReal.ofReal p) cert sep
  have dom : Seven.insured m.matrix m.μ (Seven.over I reg)
      {w | ∀ i ∈ I, w ∈ A i} (∏ _i ∈ I, ENNReal.ofReal p) := by
    refine Seven.insured_mono (Seven.pointwise m.μ cov) (Set.Subset.refl _) ?_ le_rfl
    filter_upwards [(ae_ball_iff I.countable_toSet).mpr incl] with w hw
    exact fun z i hi => hw i hi (z i hi)
  have o := Seven.conditional_ae m.runs.2.2 dom (u := 0)
    (fun _ _ => zero_le) (H := Set.univ) (Or.inl rfl)
  rw [Set.univ_inter,measure_univ,one_mul,Finset.prod_const,← ENNReal.ofReal_pow h] at o
  exact ENNReal.toReal_le_of_le_ofReal (pow_nonneg h _) o

end
end Gacs.Paper.Lift21
