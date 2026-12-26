module

public import Gacs.Strong.Deterministic

/-! Simultaneous event estimates on arbitrary fixed finite sets of
site/date pairs. The allowed letters are specified before sampling.
Their dependence on the current input triple is permitted. -/

@[expose] public section

namespace Gacs.Strong
open MeasureTheory
open scoped Classical
noncomputable section

variable {X : Type} {q : ℕ} {v : View X} {a : Word q} {P : Table q}
    {μ : Measure (Path X q)} {ε : ℝ}

def atPoints (v : View X) (A : ℕ → Mask X q) (S : Finset (X × ℕ)) : Set (Path X q) :=
  {w | ∀ i ∈ S, w (i.2+1) i.1 ∈ A i.2 i.1 (localRow v w i.2 i.1)}

/-- All tests at updates strictly before n are known from rows through n. -/
theorem points_past (v : View X) (A : ℕ → Mask X q) (S : Finset (X × ℕ)) {n : ℕ}
    (dates : ∀ i ∈ S, i.2 < n) : Past n (atPoints v A S) := by
  constructor
  · simp only [atPoints,Set.ofPred_forall]
    refine MeasurableSet.biInter S.countable_toSet fun i _ => ?_
    exact measurableSet_setOfPred.mpr ((measurable_of_finite
      (fun p : Triple q × Word q => p.2 ∈ A i.2 i.1 p.1)).comp
        ((read_local v i.2 i.1).prodMk (read_point (i.2+1) i.1)))
  intro w u e hw i hi
  simpa only [localRow,e _ (dates i hi),e _ (dates i hi).le] using hw i hi

/-- Uniform per-site bounds on the prices imply their product bound
after every past event, even on a row with overlapping inputs. -/
theorem layer_bound (r : Rectangles v P a ε μ) (he : 0 ≤ ε) (n : ℕ) (S : Finset X)
    (A : Mask X q) (p : X → ℝ) (h : ∀ i ∈ S, ∀ z, price P ε A i z ≤ p i)
    (H : Set (Path X q)) (hH : Past n H) :
    μ.real (H ∩ box v n S A) ≤ μ.real H * ∏ i ∈ S, p i := by
  let : IsProbabilityMeasure μ := r.1
  refine (r.2.2 n S A H hH).trans ?_
  have e := partition_integral μ v n S hH (fun i _ => p i)
  rw [partition_integral μ v n S hH (price P ε A)]
  simp only [setIntegral_const,smul_eq_mul] at e
  rw [e]
  apply Finset.sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  exact Finset.prod_le_prod₀ (fun _ _ =>
    le_min zero_le_one (add_nonneg (mass_range _ _ _).1 he)) (fun i hi => h i hi _)

/-- Each fixed space-time set pays the product of its predetermined
one-site budgets. Masks and budgets may vary with place and time.
No site is tested twice in the same update. -/
theorem spacetime (r : Rectangles v P a ε μ) (he : 0 ≤ ε)
    (A : ℕ → Mask X q) (p : X × ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (S : Finset (X × ℕ)) (h : ∀ i ∈ S, ∀ z, price P ε (A i.2) i.1 z ≤ p i) :
    μ.real (atPoints v A S) ≤ ∏ i ∈ S, p i := by
  let : IsProbabilityMeasure μ := r.1
  suffices aux : ∀ n : ℕ, (∀ i ∈ S, i.2 < n) → μ.real (atPoints v A S) ≤ ∏ i ∈ S, p i from
    aux (S.sup Prod.snd + 1) fun i hi => Nat.lt_succ_of_le (Finset.le_sup hi)
  intro n dates
  induction n generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
      Nat.not_lt_zero _ (dates i hi)
    rw [hS,Finset.prod_empty]
    exact measureReal_le_one
  | succ n ih =>
    let T := S.filter (fun i => i.2 < n)
    let U := S.filter (fun i => ¬i.2 < n)
    let L := U.image Prod.fst
    have past : ∀ i ∈ T, i.2 < n := fun _ hi => (Finset.mem_filter.mp hi).2
    have now (i) (hi : i ∈ U) : i.2 = n := by
      obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hi
      have := dates i hs
      omega
    have back (x) (hx : x ∈ L) : (x,n) ∈ S := by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      rw [← now i hi]
      exact (Finset.mem_filter.mp hi).1
    have inj : Set.InjOn Prod.fst (↑U : Set (X × ℕ)) := fun i hi j hj e =>
      Prod.ext e ((now i hi).trans (now j hj).symm)
    have e : (∏ x ∈ L, p (x,n)) = ∏ i ∈ U, p i := by
      unfold L
      rw [Finset.prod_image inj]
      exact Finset.prod_congr rfl fun i hi => by rw [← now i hi]
    have sub : atPoints v A S ⊆ atPoints v A T ∩ box v n L (A n) :=
      fun _ hw => ⟨fun i hi => hw i (Finset.mem_filter.mp hi).1,fun i hi => hw (i,n) (back i hi)⟩
    have last := layer_bound r he n L (A n) (fun x => p (x,n))
      (fun x hx => h _ (back x hx)) _ (points_past v A T past)
    rw [e] at last
    refine (measureReal_mono sub).trans (last.trans ?_)
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun i => i.2 < n)]
    exact mul_le_mul_of_nonneg_right (ih T (fun i hi => h i (Finset.mem_filter.mp hi).1) past)
      (Finset.prod_nonneg (fun i _ => hp i))

/-- Simultaneous discrepancies of a deterministic gate satisfy the
standard sparse-fault inequality on every finite set of updates. -/
theorem fault_sparse {g : Triple q → Word q} (r : Perturbed v g a ε μ)
    (he : 0 ≤ ε) (h1 : ε ≤ 1) (S : Finset (X × ℕ)) :
    μ.real {w | ∀ i ∈ S, fault v g w i} ≤ ε ^ S.card := by
  have e := spacetime (rectangles_of_errors r he h1) he (fun _ => wrong g X) (fun _ => ε)
    (fun _ => he) S (fun _ _ _ => by simp [price,deterministic_mass,wrong,min_eq_right h1])
  simpa [atPoints,wrong,fault] using e

end
end Gacs.Strong
