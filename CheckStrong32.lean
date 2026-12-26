module

public import Strong32.Theorem

/-! The 3.2 acceptance statement for the infinite line. Expose the actual
constant initial row, including at time zero, and the order of the
quantifiers over the transition rates and the small perturbation. -/

@[expose] public section

namespace Gacs
open MeasureTheory Filter Topology Paper Paper.Continuous
open Strong (Word Field read Runs line)
open scoped Classical NNReal

/-- Even though Limit is expressed through finite-dimensional distributions,
the entire initial row on the integer line is almost surely the prescribed one. -/
theorem continuous_initial {q : ℕ} {R : Rates q} {a : Word q}
    {ν : Measure (ℝ≥0 → ℤ → Word q)} (h : Limit R a ν) :
    ∀ᵐ w ∂ν, w 0 = fun _ => a := by
  have := h.1
  obtain ⟨b,bp,small⟩ := sufficiently_small R
  let δ : ℕ → ℝ := fun k => b / ((k:ℝ)+1)
  have hs (k : ℕ) : smallStep R (δ k) :=
    small _ (by positivity) (div_le_self bp.le (by have := k.cast_nonneg (α := ℝ); linarith))
  choose μ run using fun k => Strong.runs_exists line (discretize R (hs k)) a
  have zero : Tendsto δ atTop (𝓝 0) := by
    simpa [δ,div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul b
  have same (x : ℤ) : ∀ᵐ w ∂ν, w 0 x = a := by
    have l := h.2 {(0,x)} (fun _ => a) δ hs μ zero run
    simp only [Finset.mem_singleton,forall_eq,NNReal.coe_zero,zero_div,Nat.floor_zero] at l
    have one (k : ℕ) : (μ k).real {w | w 0 x = a} = 1 := by
      have := (run k).1
      have v : {w | w 0 x = a} =ᵐ[μ k] Set.univ := by
        filter_upwards [(run k).2.1] with w e
        simp [e]
      rw [measureReal_congr v,probReal_univ]
    have value : ν.real {w | w 0 x = a} = 1 := tendsto_nhds_unique l (by
      simp_rw [one]
      exact tendsto_const_nhds)
    have meas : MeasurableSet {w : ℝ≥0 → ℤ → Word q | w 0 x = a} :=
      measurableSet_eq_fun ((measurable_pi_apply x).comp (measurable_pi_apply 0)) measurable_const
    apply (mem_ae_iff_prob_eq_one meas).mpr
    change (ν _).toReal = 1 at value
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν _),value,ENNReal.ofReal_one]
  filter_upwards [ae_all_iff.mpr same] with w hw
  exact funext hw

/-- A single rate matrix, field and decay function serve every small entrywise
perturbation, every message and every observation. Time zero has exact readback. -/
theorem theorem32_verified :
    ∃ (q d : ℕ) (R : Rates q) (F : Field q d) (C δ : ℝ) (f : ℝ≥0 → ℝ),
      0 < d ∧ 0 < C ∧ 0 < δ ∧ Tendsto f atTop (𝓝 0) ∧
      ∀ s : Word d, ∃ a : Word q, read F a = s ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ R' : Rates q,
        (∀ r z, |R'.entry r z - R.entry r z| < ε) →
        (∃ ν, Limit R' a ν) ∧
        ∀ ν, Limit R' a ν →
          (∀ᵐ w ∂ν, w 0 = fun _ => a) ∧
          ∀ (x : ℤ) (t : ℝ≥0), 0 < t → ν.real {w | read F (w t x) ≠ s} < f t + C*ε := by
  obtain ⟨q,d,R,F,C,δ,f,cpos,dpos,lim,ok⟩ := theorem32_one_matrix
  refine ⟨q,d,R,F,C,δ,f,F.nonempty,cpos,dpos,lim,?_⟩
  intro s
  obtain ⟨a,ha,test⟩ := ok s
  refine ⟨a,ha,?_⟩
  intro ε hp hs R' near
  obtain ⟨ex,readout⟩ := test ε hp hs R' near
  exact ⟨ex, fun ν h => ⟨continuous_initial h,readout ν h⟩⟩

end Gacs
#check Gacs.theorem32_verified
#print axioms Gacs.continuous_initial
#print axioms Gacs.theorem32_verified
#print axioms Gacs.theorem32_one_matrix
#print axioms Gacs.theorem32_weak_again
#print axioms Gacs.theorem32_per_tolerance
#print axioms Gacs.theorem31
#print axioms Gacs.theorem31_with_rings
