module

public import Gacs.Paper.S06.Invariant
public import Gacs.Strong.Gap

/-! Theorem 3.1 on the infinite line implies the exact Mathathon
conclusion. The antecedent is the independently reviewed assertion.
This does not yet give a rule satisfying that assertion. -/

@[expose] public section

namespace Gacs.Paper.P18

open Mathathon.P18 MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Path Table Runs line localRow Field read)
open scoped ENNReal
noncomputable section

variable {q k d : ℕ} (e : Word q ≃ Fin k) (Q : Table q)

def relabel : LocalRule k := fun a b c =>
  let r := (e.symm a,e.symm b,e.symm c)
  ⟨fun y => ENNReal.ofReal (Q.entry r (e.symm y)),by
    have h := hasSum_fintype (fun y => ENNReal.ofReal (Q.entry r (e.symm y)))
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Q.range _ _).1),
      e.symm.sum_comp (Q.entry r),Q.total,ENNReal.ofReal_one] at h
    exact h⟩

/-- Recoding a positive real table as finite probability mass
functions preserves strict positivity in every entry. -/
theorem relabel_positive (h : Strong.Positive Q) : PositiveRates (relabel e Q) :=
  fun _ _ _ _ => ENNReal.ofReal_pos.mpr (h _ _)

def row (n : ℕ) (w : Path ℤ q) : Space k := e ∘ w n

/-- The recoded row is a measurable projection of the whole history. -/
theorem row_meas (n : ℕ) : Measurable (row e n) :=
  measurable_pi_iff.mpr fun x => (measurable_of_finite _).comp (Strong.read_point n x)

def marginal (μ : Measure (Path ℤ q)) [IsProbabilityMeasure μ] (n : ℕ) :
    ProbabilityMeasure (Space k) :=
  ⟨μ.map (row e n), (Measure.isProbabilityMeasure_map_iff
    (row_meas e n).aemeasurable).mpr inferInstance⟩

/-- The product of recoded masses is exactly the product of the
original entries for the same assignments to the output sites. -/
theorem relabel_weights (I : Finset ℤ) (y : Space k) (w : Path ℤ q) (n : ℕ) :
    weights (relabel e Q) I y (row e n w) =
      ∏ x ∈ I, Q.entry (localRow line w n x) (e.symm (y x)) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [relabel,row,Function.comp_apply,Equiv.symm_apply_apply,localRow,line]
  exact ENNReal.toReal_ofReal (Q.range _ _).1

variable {μ : Measure (Path ℤ q)} [IsProbabilityMeasure μ]

/-- Under Definition 2.14 the sequence of recoded row laws after
any fixed time shift follows exactly the official product kernel. -/
theorem relabel_step [NeZero k] {a : Word q} (h : Runs line Q a μ) (r : ℕ) :
    evolve (relabel e Q) (fun j => marginal e μ (r+j)) := by
  intro j
  apply cyl_ext
  intro I y
  have next := h.2.2 (r+j) I (e.symm ∘ y) Set.univ
    ⟨MeasurableSet.univ,fun _ _ _ _ => Set.mem_univ _⟩
  rw [Set.univ_inter,setIntegral_univ] at next
  rw [bind_cyl]
  change (μ.map (row e (r+(j+1)))).real (cyl I y) =
    ∫ η, weights (relabel e Q) I y η ∂(μ.map (row e (r+j)))
  have pre : row e (r+(j+1)) ⁻¹' cyl I y =
      {w | ∀ x ∈ I, w (r+j+1) x = (e.symm ∘ y) x} := by
    ext w
    change (∀ x ∈ I, e (w (r+(j+1)) x) = y x) ↔ ∀ x ∈ I, w (r+j+1) x = e.symm (y x)
    simp only [← Nat.add_assoc,e.eq_symm_apply]
  rw [integral_map (row_meas e _).aemeasurable (weights_cont _ _ _).aestronglyMeasurable,
    Measure.real,Measure.map_apply (row_meas e _) (clopen_cyl I y).isClosed.measurableSet,pre]
  simp only [relabel_weights]
  exact next

def reads (F : Field q d) (s : Word d) : Set (Space k) :=
  {η | read F (e.symm (η 0)) = s}

/-- The one-site field test is clopen. -/
theorem reads_clopen (F : Field q d) (s : Word d) : IsClopen (reads e F s) :=
  (isClopen_discrete {a : Fin k | read F (e.symm a) = s}).preimage (continuous_apply (0:ℤ))

/-- Reading a message from the recoded marginal and from the
underlying path gives exactly the same probability. -/
theorem reads_mass (F : Field q d) (s : Word d) (n : ℕ) :
    (marginal e μ n : Measure _).real (reads e F s) = μ.real (Strong.event F s n 0) := by
  change (μ.map (row e n) (reads e F s)).toReal = _
  rw [Measure.map_apply (row_meas e n) (reads_clopen e F s).isClosed.measurableSet]
  have eq : row e n ⁻¹' reads e F s = Strong.event F s n 0 := by
    ext w
    simp [row,reads,Strong.event]
  rw [eq]
  rfl

/-- Conditional challenge result. A proof of the reviewed homogeneous
discrete target yields a rule and two invariant measures with exactly
the types and quantifiers in the official Mathathon statement. -/
theorem of_target (h : Strong.Target) :
    ∃ (k : ℕ) (T : LocalRule k), PositiveRates T ∧
      ∃ μ ν : Measure (ℤ → Fin k), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        (transitionKernel T).Invariant μ ∧ (transitionKernel T).Invariant ν ∧ μ ≠ ν := by
  obtain ⟨q,d,P,F,hP⟩ := h 2 (by norm_num)
  obtain ⟨Q,a,b,μ,ν,hQ,_,r,u,gap⟩ := Strong.positive_rates (by norm_num) hP
  let e := Fintype.equivFin (Word q)
  let _ : NeZero (Fintype.card (Word q)) := ⟨Fintype.card_pos.ne'⟩
  let _ : IsProbabilityMeasure μ := r.1
  let _ : IsProbabilityMeasure ν := u.1
  refine ⟨_,relabel e Q,relabel_positive e Q hQ,two_invariant _ _ _
    (relabel_step e Q r 8) (relabel_step e Q u 8)
    _ (reads_clopen e F (read F a)) (1/2) (by norm_num) ?_⟩
  intro j
  rw [reads_mass,reads_mass]
  exact (gap 0 (8+j) (by omega)).le

end
end Gacs.Paper.P18
