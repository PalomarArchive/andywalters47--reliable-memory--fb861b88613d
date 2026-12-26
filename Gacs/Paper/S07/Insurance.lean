module

public import Gacs.Paper.S07.Activation

/-! §7.3, first clause of (7.13). Preserve the almost-everywhere
qualification when passing from a lower to a higher medium. The
draws are always those of the original discrete PCA. -/

@[expose] public section

namespace Gacs.Paper.Seven

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open Wide (Noise upper Obeys)
open scoped ENNReal Classical
noncomputable section


variable {q : ℕ} {P : Noise q} {α ι : Type} {V W : Region} {d e : ℝ≥0∞}
    {F : Process q} {D E : Set (Paths q)} {μ : Measure (Paths q)}

def wins (μ : Measure (Paths q)) (F : Process q) (D : Set (Paths q)) :=
  ∃ N, ∀ᵐ w ∂μ, w ∈ D → ∀ n ≥ N, 1 ≤ F n w

def insured (P : Noise q) (μ : Measure (Paths q)) (V : Region) (D : Set (Paths q)) (d : ℝ≥0∞) :=
  ∃ F, Budget P V d F ∧ wins μ F D

def backed (P : Noise q) (μ : Measure (Paths q)) (T : Tests (Paths q) α) :=
  ∀ c : Condition α, insured P μ (region c.2) (g T c) (b T c.1)

/-- A pointwise certificate works on every path law. -/
theorem pointwise (μ : Measure (Paths q)) (c : covers P V D d) : insured P μ V D d := by
  obtain ⟨F,B,N,pay⟩ := c
  exact ⟨F,B,N,Filter.Eventually.of_forall fun w h n l => pay n l w h⟩

/-- The local costs proved for the actual discrete medium suffice
for the almost-everywhere formulation. -/
theorem backed_of_paid {T : Tests (Paths q) α} (μ : Measure (Paths q)) (p : paid P T) :
    backed P μ T := fun c => pointwise μ (all_paid p c)

/-- A certificate with exceptional paths supplies an ordinary
measurable covering event outside one null set. -/
theorem cover_ae (h : insured P μ V D d) :
    ∃ E, MeasurableSet E ∧ covers P V E d ∧ (∀ᵐ w ∂μ, w ∈ D → w ∈ E) := by
  obtain ⟨F,B,N,pay⟩ := h
  let E := {w | ∀ n ≥ N, 1 ≤ F n w}
  refine ⟨E,?_,⟨F,B,N,fun n l w hw => hw n l⟩,pay⟩
  simp only [E,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const (B.meas i)

/-- An almost sure inclusion and a deterministic increase of
the price or support preserve funding of the event. -/
theorem insured_mono (h : insured P μ V D d) (v : V ⊆ W)
    (s : ∀ᵐ w ∂μ, w ∈ E → w ∈ D) (p : d ≤ e) : insured P μ W E e := by
  obtain ⟨A,_,c,a⟩ := cover_ae h
  obtain ⟨F,B,N,pay⟩ := monotone c v (Set.Subset.refl _) p
  refine ⟨F,B,N,?_⟩
  filter_upwards [s,a] with w i j
  exact fun hw n l => pay n l w (j (i hw))

/-- The original conditional bound (7.7) for a single event
remains valid with these exceptional paths. -/
theorem conditional_ae [IsProbabilityMeasure μ] (r : Obeys line P μ)
    (h : insured P μ V D d) {u : Time} (later : ∀ z ∈ V, u ≤ z.2)
    {H : Set (Paths q)} (known : earlier (natural ℤ q).know u H) :
    μ (H ∩ D) ≤ μ H * d := by
  obtain ⟨E,m,c,a⟩ := cover_ae h
  refine le_trans (measure_mono_ae ?_) (conditional r c m later known)
  filter_upwards [a] with w i
  exact fun hw => ⟨hw.1,i hw.2⟩

variable {s : Finset ι} {f : ι → Process q} {A : ι → Set (Paths q)} {p : ι → ℝ≥0∞}

/-- Finite products succeed eventually on the intersection,
apart from the finite union of the original exceptions. -/
theorem wins_product (h : ∀ i ∈ s, wins μ (f i) (A i)) :
    wins μ (fun n w => ∏ i ∈ s, f i n w) {w | ∀ i ∈ s, w ∈ A i} := by
  unfold wins at h
  choose! N pay using h
  refine ⟨s.sup N,?_⟩
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr pay] with w hw
  intro mem n l
  exact Finset.one_le_prod fun i hi => hw i hi (mem i hi) n ((Finset.le_sup hi).trans l)

/-- The union is funded at the sum of the deterministic
alternative prices, even with different exceptional paths. -/
theorem insured_sum (h : ∀ i ∈ s, insured P μ V (A i) (p i)) :
    insured P μ V {w | ∃ i ∈ s, w ∈ A i} (∑ i ∈ s, p i) := by
  have data := fun i hi => cover_ae (h i hi)
  choose! E _ cover a using data
  have u : over s (fun _ => V) ⊆ V := by
    rintro z ⟨_,_,e⟩
    exact e
  refine insured_mono (pointwise μ (sum (regions := fun _ => V) cover)) u ?_ le_rfl
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr a] with w hw
  rintro ⟨i,hi,m⟩
  exact ⟨i,hi,hw i hi m⟩

end
end Gacs.Paper.Seven
