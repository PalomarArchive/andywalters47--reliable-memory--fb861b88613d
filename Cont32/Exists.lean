module

public import Cont32.Window
public import Cont32.Statement
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

/-! The continuous-time process exists: for every rate matrix and every constant
start, the time-sliced automata converge to one law. This is the statement the
paper uses on p. 18 for its limit of discrete approximations. -/

@[expose] public section

namespace Gacs.Paper.Continuous
open MeasureTheory ProbabilityTheory Filter Topology
open Gacs.Strong
open scoped Classical NNReal
noncomputable section

variable {q : ℕ}

abbrev Spot := ℝ≥0 × ℤ

/-- The answers a sliced history gives at chosen sites and times. -/
def ask (δ : ℝ) (I : Finset Spot) (y : Spot → Word q) : Set (Path ℤ q) :=
  {w | ∀ p ∈ I, w (at' δ p.1) p.2 = y p}

theorem ask_meas (δ : ℝ) (I : Finset Spot) (y : Spot → Word q) : MeasurableSet (ask δ I y) := by
  simp only [ask,Set.ofPred_forall]
  exact MeasurableSet.biInter I.countable_toSet fun p _ =>
    measurableSet_eq_fun (read_point _ p.2) measurable_const

theorem cut_limit (R : Rates q) (a : Word q) (I : Finset Spot) (y : Spot → Word q) (N : ℕ)
    (big : ∀ p ∈ I, p.2 ∈ box N) : ∃ L : ℝ,
    ∀ (δ : ℕ → ℝ) (h : ∀ k, smallStep R (δ k)) (μ : ℕ → Measure (Path ℤ q)),
      Tendsto δ atTop (𝓝 0) → (∀ k, Runs (cut N) (discretize R (h k)) a (μ k)) →
      Tendsto (fun k => (μ k).real (ask (δ k) I y)) atTop (𝓝 L) := by
  let A : ℝ≥0 → Set (Pane q N) := fun t => {z | ∀ p ∈ I, p.1 = t → ext z p.2 = y p}
  let T := I.image Prod.fst
  let t := T.sup id
  choose L hL using pane_limit R a N A T t (fun s hs => Finset.le_sup (f := id) hs)
  refine ⟨∑ z, L z,fun δ h μ zero r => ?_⟩
  have e (k : ℕ) : ask (δ k) I y = {w | ∀ s ∈ T, see N (w (at' (δ k) s)) ∈ A s} := by
    ext w
    simp only [ask,T,A,Set.mem_ofPred_eq,Finset.forall_mem_image]
    constructor
    · intro m p _ p' hp' same
      rw [ext_see _ (big p' hp'),← same]; exact m p' hp'
    · intro m p hp
      rw [← ext_see (N := N) (w (at' (δ k) p.1)) (big p hp)]
      exact m hp p hp rfl
  have s (k : ℕ) : (μ k).real (ask (δ k) I y) = ∑ z, (μ k).real
      ({w | ∀ s ∈ T, see N (w (at' (δ k) s)) ∈ A s} ∩ {w | see N (w (at' (δ k) t)) = z}) := by
    have : IsProbabilityMeasure (μ k) := (r k).1
    rw [by_pane N (at' (δ k) t) (ask_meas (δ k) I y),e k]
  simp only [s]
  exact tendsto_finsetSum _ fun z _ => hL z δ h μ zero r

def leak (R : Rates q) (I : Finset Spot) : ℝ :=
  ∑ p ∈ I, Real.exp (4*(p.1:ℝ)*total R) * 2^p.2.natAbs

/-- Whole line against cut line, uniformly in the slice. -/
theorem cut_close (R : Rates q) (a : Word q) (I : Finset Spot) (y : Spot → Word q) (N : ℕ)
    {δ : ℝ} (h : smallStep R δ) {μ : Measure (Path ℤ q)} (r : Runs line (discretize R h) a μ) :
    |μ.real (ask δ I y) - (history (cut N) a (mapLaw (discretize R h))).real (ask δ I y)| ≤
      leak R I * (1/2)^N := by
  rw [runs_unique r (evolve_runs (map_realizes _) line a)]
  let V := inputLaw ℤ (mapLaw (discretize R h))
  have push (v : View ℤ) : (history v a (mapLaw (discretize R h))).real (ask δ I y) =
      V.real (Strong.evolve v a ⁻¹' ask δ I y) := by
    rw [history,measureReal_def,Measure.map_apply (measurable_evolve v a) (ask_meas δ I y)]; rfl
  rw [push,push]
  let bad : Set (Input ℤ q) := ⋃ p ∈ I, differ N a (at' δ p.1) p.2
  have small : V.real bad ≤ leak R I * (1/2)^N := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    rw [leak,Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    have nt : (at' δ p.1:ℝ)*δ ≤ (p.1:ℝ) :=
      (le_div_iff₀ h.1).mp (Nat.floor_le (div_nonneg p.1.2 h.1.le))
    refine (differ_time R h N a nt p.2).trans (le_of_eq ?_)
    rw [one_div,inv_pow]; ring
  have same {u : Input ℤ q} (hu : u ∉ bad) :
      Strong.evolve line a u ∈ ask δ I y ↔ Strong.evolve (cut N) a u ∈ ask δ I y := by
    simp only [bad,Set.mem_iUnion,not_exists,differ,Set.mem_ofPred_eq,not_not] at hu
    exact forall₂_congr fun p hp => by rw [hu p hp]
  have one : V.real (Strong.evolve line a ⁻¹' ask δ I y) ≤
      V.real (Strong.evolve (cut N) a ⁻¹' ask δ I y) + V.real bad :=
    (measureReal_mono fun u hu => by
      by_cases b : u ∈ bad
      · exact Or.inr b
      · exact Or.inl ((same b).mp hu)).trans (measureReal_union_le _ _)
  have two : V.real (Strong.evolve (cut N) a ⁻¹' ask δ I y) ≤
      V.real (Strong.evolve line a ⁻¹' ask δ I y) + V.real bad :=
    (measureReal_mono fun u hu => by
      by_cases b : u ∈ bad
      · exact Or.inr b
      · exact Or.inl ((same b).mpr hu)).trans (measureReal_union_le _ _)
  rw [abs_le]; constructor <;> linarith

theorem reference (R : Rates q) (a : Word q) : ∃ (δ : ℕ → ℝ) (h : ∀ k, smallStep R (δ k))
    (μ : ℕ → Measure (Path ℤ q)), Tendsto δ atTop (𝓝 0) ∧
      ∀ k, Runs line (discretize R (h k)) a (μ k) := by
  obtain ⟨b,bp,small⟩ := sufficiently_small R
  let δ : ℕ → ℝ := fun k => b / ((k:ℝ)+1)
  have hs (k : ℕ) : smallStep R (δ k) := small _ (by positivity)
    (div_le_self bp.le (by have := k.cast_nonneg (α := ℝ); linarith))
  choose μ hμ using fun k => Strong.runs_exists line (discretize R (hs k)) a
  refine ⟨δ,hs,μ,?_,hμ⟩
  simpa [δ,div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul b

/-- Limits may be exchanged when the approximation is uniform. -/
theorem diagonal {P : ℕ → ℝ} {L e : ℕ → ℝ} {l : ℝ} (ez : Tendsto e atTop (𝓝 0))
    (Ll : Tendsto L atTop (𝓝 l))
    (near : ∀ N, ∃ p : ℕ → ℝ, Tendsto p atTop (𝓝 (L N)) ∧ ∀ k, |P k - p k| ≤ e N) :
    Tendsto P atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop]
  intro η ηp
  have η3 : 0 < η/3 := by positivity
  obtain ⟨N,hN⟩ := ((ez.eventually_lt_const η3).and (Metric.tendsto_nhds.mp Ll _ η3)).exists
  obtain ⟨p,hp,c⟩ := near N
  obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp hp _ η3
  refine ⟨K,fun k hk => ?_⟩
  have x := hK k hk
  have z := c k
  rw [← Real.dist_eq] at z
  have tri := (dist_triangle (P k) (p k) l).trans (add_le_add_right (dist_triangle (p k) (L N) l) _)
  linarith [hN.1,hN.2]

/-- Every finite list of questions has a limiting answer, the same for all slicings. -/
theorem line_limit (R : Rates q) (a : Word q) (I : Finset Spot) (y : Spot → Word q) : ∃ L : ℝ,
    ∀ (δ : ℕ → ℝ) (h : ∀ k, smallStep R (δ k)) (μ : ℕ → Measure (Path ℤ q)),
      Tendsto δ atTop (𝓝 0) → (∀ k, Runs line (discretize R (h k)) a (μ k)) →
      Tendsto (fun k => (μ k).real (ask (δ k) I y)) atTop (𝓝 L) := by
  let N₀ := I.sup fun p => p.2.natAbs
  have big (N : ℕ) : ∀ p ∈ I, p.2 ∈ box (N+N₀) := fun p hp => by
    have : p.2.natAbs ≤ N₀ := Finset.le_sup (f := fun p : Spot => p.2.natAbs) hp
    simp only [box,Finset.mem_Icc]; omega
  choose L hL using fun N => cut_limit R a I y (N+N₀) (big N)
  let e : ℕ → ℝ := fun N => leak R I * (1/2)^(N+N₀)
  have c0 : 0 ≤ leak R I := Finset.sum_nonneg fun _ _ => by positivity
  have ez : Tendsto e atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat N₀)).const_mul (leak R I)
    simpa [e] using this
  have near (δ : ℕ → ℝ) (h : ∀ k, smallStep R (δ k)) (μ : ℕ → Measure (Path ℤ q))
      (z : Tendsto δ atTop (𝓝 0)) (r : ∀ k, Runs line (discretize R (h k)) a (μ k)) (N : ℕ) :
      ∃ p : ℕ → ℝ, Tendsto p atTop (𝓝 (L N)) ∧ ∀ k, |(μ k).real (ask (δ k) I y) - p k| ≤ e N :=
    ⟨_,hL N δ h (fun k => history (cut (N+N₀)) a (mapLaw (discretize R (h k)))) z
      (fun k => evolve_runs (map_realizes _) _ a),fun k => cut_close R a I y (N+N₀) (h k) (r k)⟩
  obtain ⟨δ,h,μ,z,r⟩ := reference R a
  have cau : CauchySeq L := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2*e N) (fun n m N hn hm => ?_)
      (by simpa using ez.const_mul 2)
    obtain ⟨p,hp,cp⟩ := near δ h μ z r n
    obtain ⟨p',hp',cp'⟩ := near δ h μ z r m
    refine le_of_tendsto' (hp.dist hp') fun k => ?_
    have mono {n : ℕ} (hn : N ≤ n) : e n ≤ e N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) c0
    have a := cp k
    have b := cp' k
    rw [← Real.dist_eq] at a b
    have t := dist_triangle_left (p k) (p' k) ((μ k).real (ask (δ k) I y))
    linarith [mono hn,mono hm]
  obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete cau
  exact ⟨l,fun δ h μ z r => diagonal ez hl (near δ h μ z r)⟩

def answer (R : Rates q) (a : Word q) (I : Finset Spot) (y : Spot → Word q) : ℝ :=
  (line_limit R a I y).choose

theorem answer_spec (R : Rates q) (a : Word q) (I : Finset Spot) (y : Spot → Word q) :
    ∀ (δ : ℕ → ℝ) (h : ∀ k, smallStep R (δ k)) (μ : ℕ → Measure (Path ℤ q)),
      Tendsto δ atTop (𝓝 0) → (∀ k, Runs line (discretize R (h k)) a (μ k)) →
      Tendsto (fun k => (μ k).real (ask (δ k) I y)) atTop (𝓝 (answer R a I y)) :=
  (line_limit R a I y).choose_spec

def fill {I : Finset Spot} (y : I → Word q) (p : Spot) : Word q :=
  if h : p ∈ I then y ⟨p,h⟩ else default

/-- The limiting law at a finite set of sites and times. -/
def finite (R : Rates q) (a : Word q) (I : Finset Spot) : Measure (I → Word q) :=
  ∑ y, ENNReal.ofReal (answer R a I (fill y)) • Measure.dirac y

theorem atom_top (b : ℝ) {I : Finset Spot} (y : I → Word q) (s : Set (I → Word q)) :
    (ENNReal.ofReal b • Measure.dirac y) s < ⊤ := by
  rw [smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

instance (R : Rates q) (a : Word q) (I : Finset Spot) : IsFiniteMeasure (finite R a I) := by
  constructor
  rw [finite,sum_apply]
  exact ENNReal.sum_lt_top.mpr fun y _ => atom_top _ y _

def look (δ : ℝ) (I : Finset Spot) (w : Path ℤ q) : I → Word q := fun p => w (at' δ p.1.1) p.1.2

theorem look_meas (δ : ℝ) (I : Finset Spot) : Measurable (look (q := q) δ I) :=
  measurable_pi_iff.mpr fun p => read_point _ p.1.2

theorem look_ask (δ : ℝ) (I : Finset Spot) (y : I → Word q) :
    {w | look δ I w = y} = ask δ I (fill y) := by
  ext w
  simp only [look,ask,fill,Set.mem_ofPred_eq,funext_iff,Subtype.forall]
  exact forall₂_congr fun p hp => by simp [hp]

theorem finite_limit (R : Rates q) (a : Word q) (I : Finset Spot) (s : Set (I → Word q))
    {δ : ℕ → ℝ} {h : ∀ k, smallStep R (δ k)} {μ : ℕ → Measure (Path ℤ q)}
    (z : Tendsto δ atTop (𝓝 0)) (r : ∀ k, Runs line (discretize R (h k)) a (μ k)) :
    Tendsto (fun k => (μ k).real {w | look (δ k) I w ∈ s}) atTop (𝓝 ((finite R a I).real s)) := by
  have pos (y : I → Word q) : 0 ≤ answer R a I (fill y) :=
    ge_of_tendsto' (answer_spec R a I (fill y) δ h μ z r) fun _ => measureReal_nonneg
  have v : (finite R a I).real s = ∑ y, if y ∈ s then answer R a I (fill y) else 0 := by
    rw [measureReal_def,finite,sum_apply,ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [smul_apply,Measure.dirac_apply]
      by_cases hy : y ∈ s <;> simp [hy,pos y]
    · intro y _
      exact (atom_top _ y s).ne
  have u (k : ℕ) : (μ k).real {w | look (δ k) I w ∈ s} =
      ∑ y, if y ∈ s then (μ k).real (ask (δ k) I (fill y)) else 0 := by
    have : IsProbabilityMeasure (μ k) := (r k).1
    have e : {w | look (δ k) I w ∈ s} = ⋃ y ∈ (Finset.univ.filter (· ∈ s)), {w | look (δ k) I w = y} := by
      ext w; simp
    rw [e,measureReal_biUnion_finset,Finset.sum_filter]
    · simp only [look_ask]
    · intro b _ c _ ne
      exact Set.disjoint_left.mpr fun w p t => ne (p.symm.trans t)
    · exact fun y _ => (look_meas (δ k) I) (measurableSet_singleton y)
  simp only [u,v]
  refine tendsto_finsetSum _ fun y _ => ?_
  split
  · exact answer_spec R a I (fill y) δ h μ z r
  · exact tendsto_const_nhds

theorem finite_prob (R : Rates q) (a : Word q) (I : Finset Spot) : IsProbabilityMeasure (finite R a I) := by
  obtain ⟨δ,h,μ,z,r⟩ := reference R a
  have l := finite_limit R a I Set.univ z r
  have c (k : ℕ) : (μ k).real {w | look (δ k) I w ∈ Set.univ} = 1 := by
    have : IsProbabilityMeasure (μ k) := (r k).1
    simp
  simp only [c] at l
  have one := tendsto_nhds_unique l tendsto_const_nhds
  constructor
  rw [measureReal_def] at one
  exact (ENNReal.toReal_eq_one_iff _).mp one

theorem projective (R : Rates q) (a : Word q) :
    IsProjectiveMeasureFamily (α := fun _ : Spot => Word q) (finite R a) := by
  intro I J sub
  obtain ⟨δ,h,μ,z,r⟩ := reference R a
  have m : Measurable (Finset.restrict₂ (π := fun _ : Spot => Word q) sub) :=
    Finset.measurable_restrict₂ sub
  have : IsFiniteMeasure ((finite R a I).map (Finset.restrict₂ (π := fun _ : Spot => Word q) sub)) :=
    inferInstance
  refine Measure.ext fun s ms => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def,← measureReal_def,map_measureReal_apply m ms]
  exact tendsto_nhds_unique (finite_limit R a J s z r) (finite_limit R a I _ z r)

/-- The process exists for every rate matrix and every constant start. -/
theorem exists_all : Exists := by
  intro q R a
  have := finite_prob R a
  let M := projectiveLimit (α := fun _ : Spot => Word q) (finite R a) (projective R a)
  have pl : IsProjectiveLimit M (finite R a) := isProjectiveLimit_projectiveLimit _
  let c := MeasurableEquiv.curry ℝ≥0 ℤ (Word q)
  have pM : IsProbabilityMeasure M := inferInstance
  refine ⟨M.map c,(Measure.isProbabilityMeasure_map_iff c.measurable.aemeasurable).mpr pM,
    fun I y δ h μ z r => ?_⟩
  let y' : I → Word q := fun p => y p
  let s : Set (I → Word q) := {y'}
  have l := finite_limit R a I s z r
  have right : (M.map c).real {w | ∀ p ∈ I, w p.1 p.2 = y p} = (finite R a I).real s := by
    rw [← pl I,measureReal_def,measureReal_def,c.map_apply,
      Measure.map_apply I.measurable_restrict (measurableSet_singleton _)]
    congr 2
    ext f
    simp only [y',Set.mem_preimage,Set.mem_singleton_iff,funext_iff,Subtype.forall,Set.mem_ofPred_eq]
    rfl
  have left (k : ℕ) : {w : Path ℤ q | look (δ k) I w ∈ s} =
      {w | ∀ p ∈ I, w ⌊(p.1:ℝ)/δ k⌋₊ p.2 = y p} := by
    ext w
    simp only [s,y',look,at',Set.mem_singleton_iff,funext_iff,Subtype.forall,Set.mem_ofPred_eq]
  rw [right]
  simpa only [left] using l

/-- What is left of Theorem 3.2 is the machine part. -/
theorem target_of_sliced (h : Sliced) : Target := target h exists_all

end
end Gacs.Paper.Continuous
#print axioms Gacs.Paper.Continuous.exists_all
#print axioms Gacs.Paper.Continuous.target_of_sliced
