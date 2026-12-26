module

public import Gacs.Paper.S06.Official

/-! §6.1, (6.1)–(6.2). Use all finite windows of the integer line.
The transition is the kernel in the Mathathon problem. -/

@[expose] public section

namespace Gacs.Paper.P18

open Mathathon.P18 MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

abbrev Space (k : ℕ) := ℤ → Fin k

variable {k : ℕ}

def cyl (I : Finset ℤ) (y : Space k) : Set (Space k) :=
  (I : Set ℤ).pi fun i => {y i}

/-- Specifying finitely many letters gives a clopen cylinder. -/
theorem clopen_cyl (I : Finset ℤ) (y : Space k) : IsClopen (cyl I y) := by
  let pick := fun (f : Space k) (i : I) => f i.val
  have eq : cyl I y = pick ⁻¹' {pick y} := by
    ext w
    change (∀ i ∈ I, w i = y i) ↔ pick w = pick y
    exact ⟨fun h => funext fun i => h i i.property, fun h i hi => congrFun h ⟨i,hi⟩⟩
  rw [eq]
  exact (isClopen_discrete _).preimage (continuous_pi fun i => continuous_apply i.val)

/-- Two probabilities on the infinite line coincide if every finite
word on every finite window has the same probability under both. -/
theorem cyl_ext [NeZero k] {μ ν : Measure (Space k)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ I y, μ.real (cyl I y) = ν.real (cyl I y)) : μ = ν := by
  let D (I : Finset ℤ) := ν.map (fun f (i : I) => f i.val)
  have N : IsProjectiveLimit ν D := fun _ => rfl
  have M : IsProjectiveLimit μ D := by
    intro I
    let pick := fun (f : Space k) (i : I) => f i.val
    have m : Measurable pick := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    change μ.map pick = ν.map pick
    apply Measure.ext_of_measureReal_singleton
    intro z
    let y : Space k := fun i => if hi : i ∈ I then z ⟨i,hi⟩ else 0
    have pre : pick ⁻¹' {z} = cyl I y := by
      ext w
      change pick w = z ↔ ∀ i ∈ I, w i = y i
      constructor
      · intro hw i hi
        simp only [y, dite_eq_left hi]
        exact congrFun hw ⟨i,hi⟩
      · intro hw
        funext i
        simpa only [pick,y,dite_eq_left i.property] using hw i i.property
    unfold Measure.real
    rw [Measure.map_apply m (measurableSet_singleton _),
        Measure.map_apply m (measurableSet_singleton _),pre]
    exact h I y
  exact M.unique N

instance (T : LocalRule k) : IsMarkovKernel (transitionKernel T) where
  isProbabilityMeasure η := by
    change IsProbabilityMeasure (Measure.infinitePi fun x : ℤ =>
      (T (η (x - 1)) (η x) (η (x + 1))).toMeasure)
    infer_instance

def weights (T : LocalRule k) (I : Finset ℤ) (y η : Space k) : ℝ :=
  ∏ x ∈ I, (T (η (x-1)) (η x) (η (x+1)) (y x)).toReal

/-- The product in (6.2) is continuous as a function of the old row. -/
theorem weights_cont (T : LocalRule k) (I : Finset ℤ) (y : Space k) :
    Continuous (weights T I y) := by
  refine continuous_finsetProd I fun x _ => ?_
  have h : Continuous (fun p : Fin k × Fin k × Fin k => (T p.1 p.2.1 p.2.2 (y x)).toReal) :=
    continuous_of_discreteTopology
  have c : Continuous (fun η : Space k => (η (x-1), η x, η (x+1))) := by fun_prop
  exact h.comp c

/-- Given a current row, the probability of a finite next-row pattern
is the product of the single-site masses specified in (6.2). -/
theorem kernel_cyl (T : LocalRule k) (I : Finset ℤ) (y η : Space k) :
    (transitionKernel T η).real (cyl I y) = weights T I y η := by
  change ((Measure.infinitePi fun x : ℤ =>
    (T (η (x-1)) (η x) (η (x+1))).toMeasure) ((I : Set ℤ).pi fun i => {y i})).toReal = _
  rw [Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton (y i)),ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun x _ =>
    congrArg ENNReal.toReal (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _))

/-- For an arbitrary old-row distribution, the Markov step integrates
the finite-window product of (6.2) against that distribution. -/
theorem bind_cyl (T : LocalRule k) (μ : Measure (Space k)) (I : Finset ℤ) (y : Space k) :
    (μ.bind (transitionKernel T)).real (cyl I y) = ∫ η, weights T I y η ∂μ := by
  have m := (clopen_cyl I y).isClosed.measurableSet
  have eq : weights T I y = fun η => (transitionKernel T η).real (cyl I y) :=
    funext fun η => (kernel_cyl T I y η).symm
  rw [eq]
  unfold Measure.real
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    ((transitionKernel T).measurable_coe m).ennreal_toReal.aestronglyMeasurable]
  rw [Measure.bind_apply m (transitionKernel T).aemeasurable]
  simp only [ENNReal.ofReal_toReal (measure_ne_top _ _)]

end
end Gacs.Paper.P18
