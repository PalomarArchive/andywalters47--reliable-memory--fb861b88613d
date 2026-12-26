module

public import Cont32.Cut
public import Cont32.Semi
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A finite window of the cut line is an ordinary finite Markov chain, so its laws
at finitely many times converge as the slice goes to zero. -/

@[expose] public section

namespace Gacs.Paper.Continuous
open MeasureTheory ProbabilityTheory Filter Topology
open Gacs.Strong
open scoped Classical NNReal
noncomputable section

variable {q : ℕ}

def box (N : ℕ) : Finset ℤ := Finset.Icc (-(N:ℤ)) N

abbrev Pane (q N : ℕ) := box N → Word q

def see (N : ℕ) (w : ℤ → Word q) : Pane q N := fun i => w i

def ext {N : ℕ} (z : Pane q N) : ℤ → Word q := fun x => if h : x ∈ box N then z ⟨x,h⟩ else default

def input (N : ℕ) (z : Pane q N) (x : ℤ) : Triple q :=
  (ext z (cut N x).1, ext z (cut N x).2.1, ext z (cut N x).2.2)

theorem ext_see {N : ℕ} (w : ℤ → Word q) {x : ℤ} (h : x ∈ box N) : ext (see N w) x = w x := by
  simp [ext,see,h]

theorem cut_box {N : ℕ} {x : ℤ} (h : x ∈ box N) :
    (cut N x).1 ∈ box N ∧ (cut N x).2.1 ∈ box N ∧ (cut N x).2.2 ∈ box N := by
  simp only [box,Finset.mem_Icc] at h ⊢
  unfold cut line
  split <;> simp only [] <;> omega

theorem cut_mid (N : ℕ) (x : ℤ) : (cut N x).2.1 = x := by unfold cut line; split <;> rfl

theorem input_see {N : ℕ} (w : Path ℤ q) (n : ℕ) {x : ℤ} (h : x ∈ box N) :
    localRow (cut N) w n x = input N (see N (w n)) x := by
  obtain ⟨a,b,c⟩ := cut_box h
  simp [localRow,input,ext_see,a,b,c]

/-- The matrix of one slice, as a polynomial in the slice length. -/
def slice (R : Rates q) (N : ℕ) (δ : ℝ) : Matrix (Pane q N) (Pane q N) ℝ :=
  fun z y => ∏ i : box N, approximant R δ (input N z i) (y i)

theorem slice_zero (R : Rates q) (N : ℕ) : slice R N 0 = 1 := by
  funext z y
  have e (i : box N) : approximant R 0 (input N z i) (y i) = if z i = y i then 1 else 0 := by
    have m : (input N z i).2.1 = z i := by
      simp only [input,cut_mid,ext]; exact dite_eq_left i.2
    simp only [approximant,m,zero_mul,sub_zero,eq_comm]
  simp only [slice,e,Matrix.one_apply]
  by_cases h : z = y
  · subst h; simp
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

def rate (R : Rates q) (N : ℕ) : Matrix (Pane q N) (Pane q N) ℝ :=
  ∑ z, ∑ y, deriv (fun δ => slice R N δ z y) 0 • Matrix.single z y (1:ℝ)

theorem slice_deriv (R : Rates q) (N : ℕ) : HasDerivAt (slice R N) (rate R N) 0 := by
  have f : slice R N = fun δ => ∑ z, ∑ y, slice R N δ z y • Matrix.single z y (1:ℝ) := by
    funext δ
    conv_lhs => rw [Matrix.matrix_eq_sum_single (slice R N δ)]
    simp [Matrix.smul_single]
  have d (z y : Pane q N) : DifferentiableAt ℝ (fun δ => slice R N δ z y) 0 := by
    have one (i : box N) : DifferentiableAt ℝ (fun δ => approximant R δ (input N z i) (y i)) 0 := by
      unfold approximant
      split <;> fun_prop
    unfold slice
    generalize (Finset.univ : Finset (box N)) = S
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S ni ih =>
      simp only [Finset.prod_insert ni]
      exact (one i).mul ih
  rw [f]
  exact HasDerivAt.fun_sum fun z _ => HasDerivAt.fun_sum fun y _ => (d z y).hasDerivAt.smul_const _

theorem one_norm (N : ℕ) : NormOneClass (Matrix (Pane q N) (Pane q N) ℝ) := by
  constructor
  rw [← Matrix.diagonal_one,Matrix.linfty_opNorm_diagonal]
  exact norm_one

/-- Powers of the slice matrix converge entry by entry. -/
theorem slice_limit (R : Rates q) (N : ℕ) (r : ℝ) (z y : Pane q N) : ∃ L : ℝ,
    ∀ (δ : ℕ → ℝ) (m : ℕ → ℕ), (∀ k, 0 < δ k) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun k => m k * δ k) atTop (𝓝 r) →
      Tendsto (fun k => (slice R N (δ k)^(m k)) z y) atTop (𝓝 L) := by
  have := one_norm (q := q) N
  refine ⟨NormedSpace.exp (r•rate R N) z y,fun δ m pos zero l => ?_⟩
  have c : Continuous (Matrix.entryLinearMap ℝ ℝ z y) :=
    LinearMap.continuous_of_finiteDimensional _
  exact (c.tendsto _).comp (powers (slice_deriv R N) (slice_zero R N) pos zero l)

theorem see_meas (N n : ℕ) : Measurable (fun w : Path ℤ q => see N (w n)) :=
  measurable_pi_iff.mpr fun i => read_point n i.1

theorem see_past (N n : ℕ) (A : Set (Pane q N)) : Past n {w : Path ℤ q | see N (w n) ∈ A} := by
  refine ⟨(see_meas N n) MeasurableSet.of_discrete,fun w u e h => ?_⟩
  change see N (u n) ∈ A
  rw [← e n le_rfl]; exact h

theorem past_inter {n : ℕ} {H K : Set (Path ℤ q)} (h : Past n H) (k : Past n K) : Past n (H ∩ K) :=
  ⟨h.1.inter k.1,fun w u e m => ⟨h.2 w u e m.1,k.2 w u e m.2⟩⟩

theorem past_mono {n m : ℕ} (l : n ≤ m) {H : Set (Path ℤ q)} (h : Past n H) : Past m H :=
  ⟨h.1,fun w u e => h.2 w u fun j hj => e j (hj.trans l)⟩

theorem by_pane {μ : Measure (Path ℤ q)} [IsProbabilityMeasure μ] (N n : ℕ) {E : Set (Path ℤ q)}
    (m : MeasurableSet E) : μ.real E = ∑ z, μ.real (E ∩ {w | see N (w n) = z}) := by
  have u : E = ⋃ z, E ∩ {w | see N (w n) = z} := by ext w; simp
  conv_lhs => rw [u]
  refine measureReal_iUnion_fintype ?_ fun z =>
    m.inter (measurableSet_eq_fun (see_meas N n) measurable_const)
  intro a b ne
  exact Set.disjoint_left.mpr fun _ ha hb => ne (ha.2.symm.trans hb.2)

variable {R : Rates q} {δ : ℝ} {h : smallStep R δ} {N : ℕ} {a : Word q} {μ : Measure (Path ℤ q)}

theorem pane_step (r : Runs (cut N) (discretize R h) a μ) (n : ℕ) {H : Set (Path ℤ q)} (p : Past n H)
    (y : Pane q N) : μ.real (H ∩ {w | see N (w (n+1)) = y}) =
      ∑ z, μ.real (H ∩ {w | see N (w n) = z}) * slice R N δ z y := by
  have : IsProbabilityMeasure μ := r.1
  have m : MeasurableSet {w : Path ℤ q | see N (w (n+1)) = y} :=
    measurableSet_eq_fun (see_meas N _) measurable_const
  rw [by_pane N n (p.1.inter m)]
  refine Finset.sum_congr rfl fun z _ => ?_
  have e : {w : Path ℤ q | see N (w (n+1)) = y} = output n (box N) (ext y) := by
    ext w
    simp only [output,Set.mem_ofPred_eq]
    constructor
    · rintro rfl x hx; exact (ext_see _ hx).symm
    · intro k; funext i
      exact (k i i.2).trans (by simp [ext])
  have f := frozen r n (box N) (ext y) (H ∩ {w | see N (w n) = z})
    (past_inter p (see_past N n {z})) (input N z) (fun w hw x hx => by rw [input_see w n hx,hw.2])
  rw [Set.inter_right_comm,e,f]
  congr 1
  rw [slice,← Finset.prod_coe_sort]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [discretize,ext]

theorem pane_steps (r : Runs (cut N) (discretize R h) a μ) (n m : ℕ) {H : Set (Path ℤ q)} (p : Past n H)
    (y : Pane q N) : μ.real (H ∩ {w | see N (w (n+m)) = y}) =
      ∑ z, μ.real (H ∩ {w | see N (w n) = z}) * (slice R N δ^m) z y := by
  induction m generalizing y with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    rw [← add_assoc,pane_step r (n+m) (past_mono (Nat.le_add_right _ _) p) y]
    simp only [ih,pow_succ,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    exact Finset.sum_comm

theorem floor_time {t : ℝ} (t0 : 0 ≤ t) {δ : ℕ → ℝ} (pos : ∀ k, 0 < δ k) (z : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k => (⌊t/δ k⌋₊:ℝ) * δ k) atTop (𝓝 t) := by
  have low : Tendsto (fun k => t - δ k) atTop (𝓝 t) := by simpa using tendsto_const_nhds.sub z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun k => ?_) (fun k => ?_)
  · have f := Nat.lt_floor_add_one (t/δ k)
    rw [div_lt_iff₀ (pos k)] at f
    change t - δ k ≤ (⌊t/δ k⌋₊:ℝ) * δ k
    linarith
  · exact (le_div_iff₀ (pos k)).mp (Nat.floor_le (div_nonneg t0 (pos k).le))

def at' (δ : ℝ) (t : ℝ≥0) : ℕ := ⌊(t:ℝ)/δ⌋₊

theorem at_mono {δ : ℝ} (p : 0 < δ) {s t : ℝ≥0} (l : s ≤ t) : at' δ s ≤ at' δ t :=
  Nat.floor_le_floor (div_le_div_of_nonneg_right (by exact_mod_cast l) p.le)

theorem all_past {δ : ℝ} (p : 0 < δ) (N : ℕ) (A : ℝ≥0 → Set (Pane q N)) (T : Finset ℝ≥0) {t : ℝ≥0}
    (l : ∀ s ∈ T, s ≤ t) : Past (at' δ t) {w : Path ℤ q | ∀ s ∈ T, see N (w (at' δ s)) ∈ A s} := by
  induction T using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty,false_imp_iff,implies_true]
             exact ⟨MeasurableSet.univ,fun _ _ _ _ => trivial⟩
  | insert s T _ ih =>
    simp only [Finset.forall_mem_insert] at l ⊢
    exact past_inter (past_mono (at_mono p l.1) (see_past N _ (A s))) (ih l.2)

/-- Every finite list of questions about the cut line has a limiting answer. -/
theorem pane_limit (R : Rates q) (a : Word q) (N : ℕ) (A : ℝ≥0 → Set (Pane q N)) (T : Finset ℝ≥0) :
    ∀ t, (∀ s ∈ T, s ≤ t) → ∀ y : Pane q N, ∃ L : ℝ,
    ∀ (δ : ℕ → ℝ) (h : ∀ k, smallStep R (δ k)) (μ : ℕ → Measure (Path ℤ q)),
      Tendsto δ atTop (𝓝 0) → (∀ k, Runs (cut N) (discretize R (h k)) a (μ k)) →
      Tendsto (fun k => (μ k).real ({w | ∀ s ∈ T, see N (w (at' (δ k) s)) ∈ A s} ∩
        {w | see N (w (at' (δ k) t)) = y})) atTop (𝓝 L) := by
  induction T using Finset.induction_on_max with
  | empty =>
    intro t _ y
    obtain ⟨L,hL⟩ := slice_limit R N t (fun _ => a) y
    refine ⟨L,fun δ h μ z r => ?_⟩
    have e (k : ℕ) : (μ k).real ({w | ∀ s ∈ (∅ : Finset ℝ≥0), see N (w (at' (δ k) s)) ∈ A s} ∩
        {w | see N (w (at' (δ k) t)) = y}) = (slice R N (δ k)^(at' (δ k) t)) (fun _ => a) y := by
      have : IsProbabilityMeasure (μ k) := (r k).1
      have s := pane_steps (r k) 0 (at' (δ k) t) (H := Set.univ)
        ⟨MeasurableSet.univ,fun _ _ _ _ => trivial⟩ y
      simp only [zero_add,Set.univ_inter] at s
      simp only [Finset.notMem_empty,false_imp_iff,implies_true,Set.ofPred_true,Set.univ_inter]
      rw [s,Finset.sum_eq_single (fun _ => a)]
      · have o : (μ k).real {w | see N (w 0) = fun _ => a} = 1 := by
          have full : {w : Path ℤ q | see N (w 0) = fun _ => a} =ᵐ[μ k] Set.univ := by
            rw [eventuallyEqSet_univ]
            filter_upwards [(r k).2.1] with w hw
            funext i; simp [see,hw]
          rw [measureReal_congr full,probReal_univ]
        rw [o,one_mul]
      · intro z' _ ne
        have o : (μ k).real {w | see N (w 0) = z'} = 0 := by
          rw [measureReal_eq_zero_iff,measure_eq_zero_iff_ae_notMem]
          filter_upwards [(r k).2.1] with w hw
          intro bad
          exact ne (Eq.trans (Eq.symm bad) (by funext i; simp [see,hw]))
        rw [o,zero_mul]
      · simp
    simp only [e]
    exact hL δ _ (fun k => (h k).1) z (floor_time t.coe_nonneg (fun k => (h k).1) z)
  | insert s T top ih =>
    intro t l y
    have st : s ≤ t := l s (Finset.mem_insert_self _ _)
    have below : ∀ x ∈ T, x ≤ s := fun x hx => (top x hx).le
    choose L hL using ih s below
    choose P hP using fun z => slice_limit R N ((t:ℝ)-s) z y
    refine ⟨∑ z, (if z ∈ A s then L z else 0) * P z,fun δ h μ zero r => ?_⟩
    have pos (k) := (h k).1
    have e (k : ℕ) : (μ k).real ({w | ∀ x ∈ insert s T, see N (w (at' (δ k) x)) ∈ A x} ∩
        {w | see N (w (at' (δ k) t)) = y}) =
        ∑ z, (if z ∈ A s then (μ k).real ({w | ∀ x ∈ T, see N (w (at' (δ k) x)) ∈ A x} ∩
          {w | see N (w (at' (δ k) s)) = z}) else 0) *
            (slice R N (δ k)^(at' (δ k) t - at' (δ k) s)) z y := by
      have c := pane_steps (r k) (at' (δ k) s) (at' (δ k) t - at' (δ k) s)
        (all_past (pos k) N A (insert s T) (t := s) (by
          simpa using below)) y
      rw [Nat.add_sub_cancel' (at_mono (pos k) st)] at c
      rw [c]
      refine Finset.sum_congr rfl fun z _ => ?_
      congr 1
      split
      · rename_i hz
        congr 1; ext w
        simp only [Finset.forall_mem_insert,Set.mem_inter_iff,Set.mem_ofPred_eq]
        constructor
        · exact fun k => ⟨k.1.2,k.2⟩
        · exact fun k => ⟨⟨k.2 ▸ hz,k.1⟩,k.2⟩
      · rename_i hz
        have o : ({w : Path ℤ q | ∀ x ∈ insert s T, see N (w (at' (δ k) x)) ∈ A x} ∩
            {w | see N (w (at' (δ k) s)) = z}) = ∅ := by
          ext w
          simp only [Finset.forall_mem_insert,Set.mem_inter_iff,Set.mem_ofPred_eq,
            Set.mem_empty_iff_false,iff_false]
          exact fun k => hz (k.2 ▸ k.1.1)
        rw [o,measureReal_empty]
    simp only [e]
    refine tendsto_finsetSum _ fun z _ => Tendsto.mul ?_ ?_
    · split
      · exact hL z δ h μ zero r
      · exact tendsto_const_nhds
    · refine hP z δ _ pos zero ?_
      have d := (floor_time t.coe_nonneg pos zero).sub (floor_time s.coe_nonneg pos zero)
      refine d.congr fun k => ?_
      rw [Nat.cast_sub (at_mono (pos k) st)]
      simp only [at',sub_mul]

end
end Gacs.Paper.Continuous
#print axioms Gacs.Paper.Continuous.pane_limit
