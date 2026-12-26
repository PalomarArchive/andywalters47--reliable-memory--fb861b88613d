module

public import Gacs.Paper.S06.Average
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! §6.1, Definitions 6.2–6.4. Use compactness of probability measures
on the compact row space and time averaging. A persistent one-site
probability gap obstructs even uniqueness of the invariant measure. -/

@[expose] public section

namespace Gacs.Paper.P18

open Mathathon.P18 MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section

variable {k : ℕ} {μ : ProbabilityMeasure (Space k)} {p : Rows k}

/-- Weak convergence implies convergence of probabilities of all
clopen events, in particular every word in (6.1). -/
theorem limit_clopen (h : Tendsto p atTop (𝓝 μ)) {E : Set (Space k)} (hE : IsClopen E) :
    Tendsto (fun j => (p j : Measure _).real E) atTop (𝓝 ((μ : Measure _).real E)) := by
  exact NNReal.tendsto_coe.mpr
    (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto h hE)

/-- By (6.2), weak convergence also gives convergence of finite
word probabilities after applying one step of the fixed rule. -/
theorem limit_step (h : Tendsto p atTop (𝓝 μ)) (T : LocalRule k)
    (I : Finset ℤ) (y : Space k) :
    Tendsto (fun j => ((p j : Measure _).bind (transitionKernel T)).real (cyl I y))
      atTop (𝓝 (((μ : Measure _).bind (transitionKernel T)).real (cyl I y))) := by
  simp only [bind_cyl]
  let f := BoundedContinuousFunction.mkOfCompact ⟨weights T I y,weights_cont T I y⟩
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h f

/-- A subsequential limit of the time averages of a Markov trajectory
is invariant under the same transition kernel. -/
theorem limit_invariant [NeZero k] (T : LocalRule k) (hp : evolve T p)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (h : Tendsto (avg p ∘ φ) atTop (𝓝 μ)) :
    (transitionKernel T).Invariant (μ : Measure _) := by
  apply cyl_ext
  intro I y
  have h1 := (limit_step h T I y).sub (limit_clopen h (clopen_cyl I y))
  have h0 := (avg_limit T p hp (cyl I y)).comp hφ.tendsto_atTop
  exact sub_eq_zero.mp (tendsto_nhds_unique h1 h0)

/-- When two trajectories under one fixed transition rule give a
clopen event probabilities separated by a uniform positive gap, that
rule has two distinct invariant probability measures. -/
theorem two_invariant [NeZero k] (T : LocalRule k) (p q : Rows k)
    (hp : evolve T p) (hq : evolve T q) (E : Set (Space k)) (hE : IsClopen E)
    (δ : ℝ) (hδ : 0 < δ)
    (gap : ∀ j, δ ≤ (p j : Measure _).real E - (q j : Measure _).real E) :
    ∃ μ ν : Measure (ℤ → Fin k), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (transitionKernel T).Invariant μ ∧ (transitionKernel T).Invariant ν ∧ μ ≠ ν := by
  let pair := fun n => (avg p n,avg q n)
  obtain ⟨z,_,φ,hφ,h⟩ := isCompact_univ.tendsto_subseq (x := pair) (fun _ => Set.mem_univ _)
  have hp' : Tendsto (avg p ∘ φ) atTop (𝓝 z.1) := h.fst_nhds
  have hq' : Tendsto (avg q ∘ φ) atTop (𝓝 z.2) := h.snd_nhds
  refine ⟨z.1,z.2,inferInstance,inferInstance,limit_invariant T hp hφ hp',
    limit_invariant T hq hφ hq',?_⟩
  have lim := (limit_clopen hp' hE).sub (limit_clopen hq' hE)
  have g := ge_of_tendsto lim (Eventually.of_forall fun n => avg_gap p q E δ gap (φ n))
  intro e
  rw [e,sub_self] at g
  exact hδ.not_ge g

end
end Gacs.Paper.P18
