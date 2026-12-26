module

public import Gacs.Printed.S07.OneStep

/-! §7.1. From finite products to the conditional law of an
arbitrary nonnegative adapted observable. -/

@[expose] public section

namespace Gacs.Printed.Seven
open Gacs Gacs.Paper

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open scoped ENNReal Classical
noncomputable section

variable {q : ℕ}

/-- A finite measure on configurations is determined by its finite
symbol patterns, without a normalization requirement. -/
theorem finite_ext {μ ν : Measure (Symbols q)} [IsFiniteMeasure μ]
    (h : ∀ S y, μ (pattern S y) = ν (pattern S y)) : μ = ν := by
  let D (I : Finset ℤ) := μ.map (fun f (i : I) => f i.val)
  have M : IsProjectiveLimit μ D := fun _ => rfl
  have N : IsProjectiveLimit ν D := by
    intro I
    let pick := fun (f : Symbols q) (i : I) => f i.val
    have m : Measurable pick := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    change ν.map pick = μ.map pick
    apply Measure.ext_of_singleton
    intro z
    let y : Symbols q := fun i => if hi : i ∈ I then z ⟨i,hi⟩ else default
    have pre : pick ⁻¹' {z} = pattern I y := by
      ext w
      change pick w = z ↔ ∀ i ∈ I, w i = y i
      constructor
      · intro hw i hi
        simp only [y,dite_eq_left hi]
        exact congrFun hw ⟨i,hi⟩
      · intro hw
        funext i
        simpa only [pick,y,dite_eq_left i.property] using hw i i.property
    rw [Measure.map_apply m (measurableSet_singleton _),
      Measure.map_apply m (measurableSet_singleton _),pre,h]
  exact M.unique N

/-- To identify joint laws it suffices to compare an arbitrary
past event paired with an arbitrary finite next-row pattern. -/
theorem pair_ext {μ ν : Measure (Paths q × Symbols q)} [IsFiniteMeasure μ]
    (h : ∀ H, MeasurableSet H → ∀ S y, μ (H ×ˢ pattern S y) = ν (H ×ˢ pattern S y)) :
    μ = ν := by
  apply Measure.ext_prod
  intro H E mh me
  let restrictRow := fun (ρ : Measure (Paths q × Symbols q)) =>
    (ρ.restrict (H ×ˢ Set.univ)).map Prod.snd
  have e (ρ : Measure (Paths q × Symbols q)) (D : Set (Symbols q)) (m : MeasurableSet D) :
      restrictRow ρ D = ρ (H ×ˢ D) := by
    rw [show restrictRow ρ = _ from rfl,Measure.map_apply measurable_snd m,
      Measure.restrict_apply (m.preimage measurable_snd)]
    congr 1
    ext z
    simp [and_comm]
  have eq : restrictRow μ = restrictRow ν := by
    let _ : IsFiniteMeasure (restrictRow μ) := by unfold restrictRow; infer_instance
    apply finite_ext
    intro S y
    rw [e _ _ (pattern_meas _ _),e _ _ (pattern_meas _ _),h H mh]
  rw [← e μ E me,← e ν E me,eq]

variable {P : Table q} {μ : Measure (Paths q)} [IsProbabilityMeasure μ]

/-- The past and the next row have their exact joint law when
that next row is regenerated using independent tables. -/
theorem regenerated (h : PCA P (canonical μ) (natural ℤ q)) (n : ℕ) :
    μ.map (literal n) = (μ.prod (source P)).map (supplied n) := by
  apply pair_ext
  intro H mh S y
  rw [Measure.map_apply (literal_meas n) (mh.prod (pattern_meas S y)),
    Measure.map_apply (supplied_meas n) (mh.prod (pattern_meas S y))]
  exact regenerate_pattern P h n mh S y

def join (n : ℕ) (z : Paths q × Symbols q) : Paths q :=
  fun j => if j ≤ n then z.1 j else z.2

def replace (n : ℕ) (w : Paths q) (u : Draw q) := join n (supplied n (w,u))

def determined {X : Type} (n : ℕ) (F : Paths q → X) :=
  ∀ w v, (∀ j ≤ n, w j = v j) → F w = F v

/-- Combining a prefix and the next row is measurable. -/
theorem join_meas (n : ℕ) : Measurable (join (q := q) n) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases l : j ≤ n
  · simp only [join,ite_eq_left l]
    exact (measurable_pi_apply j).comp measurable_fst
  · simp only [join,ite_eq_right l]
    exact measurable_snd

/-- The regenerated path is measurable in that row of independent tables. -/
theorem replace_meas (n : ℕ) (w : Paths q) : Measurable (replace n w) :=
  ((join_meas n).comp (supplied_meas n)).comp measurable_prodMk_left

/-- Every previously observed row stays exactly fixed. -/
theorem old {n j : ℕ} (w : Paths q) (u : Draw q) (hj : j ≤ n) : replace n w u j = w j := by
  simp only [replace,join,supplied,prefixRows,ite_eq_left hj,min_eq_left hj]

/-- The next letter at a site is exactly the new response to the
actual predecessor triple there. -/
theorem new (n : ℕ) (w : Paths q) (u : Draw q) (x : ℤ) :
    replace n w u (n+1) x = u x (localRow line w n x) := by
  simp [replace,join,supplied,renew]

/-- Expectations of any nonnegative measurable quantity determined
through the next row can first be taken over the fresh tables,
with the old path fixed. -/
theorem one_step (h : PCA P (canonical μ) (natural ℤ q)) (n : ℕ)
    (F : Paths q → ℝ≥0∞) (mf : Measurable F) (a : determined (n+1) F) :
    ∫⁻ w, F w ∂μ = ∫⁻ w, ∫⁻ u, F (replace n w u) ∂source P ∂μ := by
  have id : (F ∘ join n) ∘ literal n = F := by
    funext w
    apply a
    intro j l
    by_cases r : j ≤ n
    · simp [join,literal,prefixRows,r]
    · simp [join,literal,show j = n+1 by omega]
  calc
    _ = ∫⁻ z, (F ∘ join n) z ∂μ.map (literal n) := by
      rw [lintegral_map (mf.comp (join_meas n)) (literal_meas n)]
      exact lintegral_congr fun w => (congrFun id w).symm
    _ = _ := by
      rw [regenerated h n,lintegral_map (mf.comp (join_meas n)) (supplied_meas n)]
      exact lintegral_prod _ (((mf.comp (join_meas n)).comp (supplied_meas n)).aemeasurable)

end
end Gacs.Printed.Seven
