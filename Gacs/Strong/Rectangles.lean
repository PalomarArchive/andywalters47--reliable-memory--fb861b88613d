module

public import Gacs.Strong.Paths
public import Mathlib.Tactic.Linarith

/-! Arbitrary one-step rectangles. The allowed letters at a site may depend
on the site's input triple. The test is required after every past event. -/

@[expose] public section

namespace Gacs.Strong
open MeasureTheory
open scoped Classical
noncomputable section

variable {X : Type} {q d : ℕ} {v : View X} {a : Word q}
  {P Q : Table q} {μ : Measure (Path X q)} {ε : ℝ}

abbrev Mask (X : Type) (q : ℕ) := X → Triple q → Finset (Word q)

def box (v : View X) (n : ℕ) (S : Finset X) (A : Mask X q) : Set (Path X q) :=
  {w | ∀ i ∈ S, w (n+1) i ∈ A i (localRow v w n i)}

def mass (Q : Table q) (r : Triple q) (B : Finset (Word q)) := ∑ y ∈ B, Q.entry r y

def price (P : Table q) (ε : ℝ) (A : Mask X q) (i : X) (r : Triple q) :=
  min 1 (mass P r (A i r) + ε)

/-- A conditional simultaneous-event bound, allowing more than a fixed
transition table. The budget is additive in each factor and clipped at one. -/
def Rectangles (v : View X) (P : Table q) (a : Word q) (ε : ℝ) (μ : Measure (Path X q)) :=
  IsProbabilityMeasure μ ∧ (∀ᵐ w ∂μ, w 0 = fun _ => a) ∧
  ∀ n S A H, Past n H →
    μ.real (H ∩ box v n S A) ≤ ∫ w in H, ∏ i ∈ S, price P ε A i (localRow v w n i) ∂μ

/-- The simultaneous event is measurable even when neighboring
masks depend on overlapping predecessor triples. -/
theorem box_meas (v : View X) (n : ℕ) (S : Finset X) (A : Mask X q) :
    MeasurableSet (box v n S A) := by
  simp only [box,Set.ofPred_forall]
  refine MeasurableSet.biInter S.countable_toSet fun i _ => ?_
  exact measurableSet_setOfPred.mpr ((measurable_of_finite
    (fun p : Triple q × Word q => p.2 ∈ A i p.1)).comp
      ((read_local v n i).prodMk (read_point (n+1) i)))

/-- It suffices to check rectangles on past events that specify
the inputs of the tested sites. -/
theorem build_rectangles [IsProbabilityMeasure μ] (v : View X) (P : Table q)
    (a : Word q) (ε : ℝ) (start : ∀ᵐ w ∂μ, w 0 = fun _ => a)
    (proof : ∀ n S A H, Past n H → ∀ z, fixedOn v n S H z →
      μ.real (H ∩ box v n S A) ≤ μ.real H * ∏ i ∈ S, price P ε A i (z i)) :
    Rectangles v P a ε μ := by
  refine ⟨inferInstance,start,fun n S A H h => ?_⟩
  rw [partition_mass μ v n S h (box_meas v n S A),partition_integral μ v n S h (price P ε A)]
  exact Finset.sum_le_sum fun p _ => proof n S A _ (part_past v n S h p)
    _ (part_fixed v n S H p)

def assign {S : Finset X} (y : ∀ i, i ∈ S → Word q) (i : X) : Word q :=
  if hi : i ∈ S then y i hi else default

/-- Summing disjoint single-letter cylinders yields the exact product
of arbitrary row probabilities under a fixed stochastic table. -/
theorem rectangle_product (r : Runs v Q a μ) (n : ℕ) (S : Finset X)
    (A : Mask X q) (H : Set (Path X q)) (h : Past n H) (z : X → Triple q)
    (fix : fixedOn v n S H z) :
    μ.real (H ∩ box v n S A) = μ.real H * ∏ i ∈ S, mass Q (z i) (A i (z i)) := by
  let : IsProbabilityMeasure μ := r.1
  let B : X → Finset (Word q) := fun i => A i (z i)
  let E := fun y : ∀ i, i ∈ S → Word q => H ∩ output n S (assign y)
  have dis : (↑(S.pi B) : Set (∀ i, i ∈ S → Word q)).PairwiseDisjoint E := by
    apply Set.pairwiseDisjoint_iff.mpr
    rintro y _ y' _ ⟨w,hw,hw'⟩
    funext i hi
    simpa [assign,hi] using (hw.2 i hi).symm.trans (hw'.2 i hi)
  have me (y) (_ : y ∈ S.pi B) : MeasurableSet (E y) :=
    h.1.inter (measurable_output _ _ _)
  have union : H ∩ box v n S A = ⋃ y ∈ S.pi B, E y := by
    ext w
    simp only [Set.mem_inter_iff,Set.mem_iUnion]
    constructor
    · rintro ⟨hw,hb⟩
      refine ⟨fun i _ => w (n+1) i, Finset.mem_pi.mpr ?_,hw,?_⟩
      · intro i hi
        change w (n+1) i ∈ A i (z i)
        rw [← fix w hw i hi]
        exact hb i hi
      · intro i hi
        simp [assign,hi]
    · rintro ⟨y,hy,hw,he⟩
      refine ⟨hw,fun i hi => ?_⟩
      rw [he i hi,fix _ hw i hi]
      simpa [assign,hi,B] using Finset.mem_pi.mp hy i hi
  change _ = μ.real H * ∏ i ∈ S, ∑ y ∈ B i, Q.entry (z i) y
  rw [union,measureReal_biUnion_finset dis me,Finset.prod_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [show E y = H ∩ output n S (assign y) from rfl,frozen r n S _ H h z fix,
    ← Finset.prod_attach S (fun i => Q.entry (z i) (assign y i))]
  exact congrArg (μ.real H * ·) (Finset.prod_congr rfl (fun i _ => by simp [assign,i.property]))

/-- Each allowed set has total probability between zero and one. -/
theorem mass_range (Q : Table q) (r : Triple q) (B : Finset (Word q)) :
    mass Q r B ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg (fun i _ => (Q.range r i).1),?_⟩
  rw [← Q.total r]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
    (fun i _ _ => (Q.range r i).1)

/-- A uniform one-row event estimate scales to arbitrary finite products. -/
theorem table_rectangles (r : Runs v Q a μ)
    (bound : ∀ z B, mass Q z B ≤ mass P z B + ε) : Rectangles v P a ε μ := by
  let : IsProbabilityMeasure μ := r.1
  refine build_rectangles _ _ _ _ r.2.1 fun n S A H h z fix => ?_
  rw [rectangle_product r n S A H h z fix]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => (mass_range _ _ _).1)
      (fun _ _ => le_min (mass_range _ _ _).2 (bound _ _))) measureReal_nonneg

def scale (q : ℕ) : ℝ := Fintype.card (Word q)

/-- There is at least one possible output word, even at width zero. -/
theorem scale_ge (q : ℕ) : 1 ≤ scale q := by
  unfold scale
  exact_mod_cast (Fintype.card_pos (α := Word q))

/-- Entrywise perturbation of size ε implies the rectangular test with
budget multiplied by the fixed output alphabet size. -/
theorem near_rectangles (r : Runs v Q a μ) (he : 0 ≤ ε) (h : Near P Q ε) :
    Rectangles v P a (scale q * ε) μ := by
  refine table_rectangles r fun z B => ?_
  calc
    _ ≤ ∑ y ∈ B, (P.entry z y + ε) := Finset.sum_le_sum fun y _ => by
      linarith [(abs_le.mp (h z y)).2]
    _ = mass P z B + B.card * ε := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      rfl
    _ ≤ mass P z B + scale q * ε :=
      add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (B.card_le_univ)) he) _

/-- Exact trajectories satisfy the stronger event test at every
nonnegative budget. In particular the test never excludes all laws. -/
theorem rectangles_exist [Countable X] (v : View X) (P : Table q) (a : Word q)
    (ε : ℝ) (he : 0 ≤ ε) : ∃ μ, Rectangles v P a ε μ := by
  obtain ⟨μ,r⟩ := runs_exists v P a
  exact ⟨μ, table_rectangles r (fun _ _ => le_add_of_nonneg_right he)⟩

/-- Stronger memory under all conditional rectangle bounds. The choice
of initial word is uniform over rates and over such laws. -/
def Wider (v : View X) (P : Table q) (F : Field q d) (c : ℝ) : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧
  ∀ s : Word d, ∃ a : Word q, read F a = s ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ μ, Rectangles v P a ε μ → Accurate F s c C ε μ

/-- On a countable lattice the stronger result suffices for the pinned
fixed-matrix target, with an explicit rescaling of both constants. -/
theorem wider_suffices [Countable X] {F : Field q d} {c : ℝ}
    (h : Wider v P F c) : Remembers v P F c := by
  obtain ⟨C,δ,hC,hδ,h1,h⟩ := h
  have hs : 0 < scale q := lt_of_lt_of_le zero_lt_one (scale_ge q)
  refine ⟨C * scale q,δ / scale q,mul_pos hC hs,div_pos hδ hs,
    (div_le_self hδ.le (scale_ge q)).trans h1, fun s => ?_⟩
  obtain ⟨a,ha,acc⟩ := h s
  refine ⟨a,ha,fun ε he hsmall Q hn => ⟨runs_exists _ _ _,fun μ r => ?_⟩⟩
  have hδ' : scale q * ε ≤ δ := by rw [mul_comm]; exact (le_div_iff₀ hs).mp hsmall
  intro i n ht
  rw [mul_assoc]
  exact acc _ (mul_pos hs he) hδ' μ (near_rectangles r he.le hn) i n ht

end
end Gacs.Strong
