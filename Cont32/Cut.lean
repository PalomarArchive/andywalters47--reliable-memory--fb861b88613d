module

public import Gacs.Paper.S02.Rates
public import Gacs.Strong.Unique

/-! Cutting the line far away changes little: the same random tables drive the whole
line and the cut line, and a difference moves inward at a bounded rate. The bound
depends on elapsed time, not on the slice. -/

@[expose] public section

namespace Gacs.Paper.Continuous
open MeasureTheory ProbabilityTheory
open Gacs.Strong
open scoped Classical
noncomputable section

variable {q : ℕ}

/-- The line, except that sites at distance N or more read only themselves. -/
def cut (N : ℕ) : View ℤ := fun x => if x.natAbs < N then line x else (x,x,x)

/-- A fresh row is independent of anything the earlier rows decide. -/
theorem fresh {ν : Measure (MapLetter q)} [IsProbabilityMeasure ν] (n : ℕ)
    {E : Set (Input ℤ q)} (mE : MeasurableSet E)
    (past : ∀ u w : Input ℤ q, (∀ j < n, u j = w j) → u ∈ E → w ∈ E)
    {D : Set (Row ℤ q)} (mD : MeasurableSet D) :
    (inputLaw ℤ ν).real (E ∩ {u | u n ∈ D}) = (inputLaw ℤ ν).real E * (rowLaw ℤ ν).real D := by
  let S := Finset.range n
  let T : Finset ℕ := {n}
  let left : Input ℤ q → S → Row ℤ q := fun u j => u j
  let right : Input ℤ q → T → Row ℤ q := fun u j => u j
  let fill : (S → Row ℤ q) → Input ℤ q := fun f j => if h : j ∈ S then f ⟨j,h⟩ else default
  have mf : Measurable fill := by
    apply measurable_pi_iff.mpr
    intro j
    by_cases hj : j ∈ S
    · simp only [fill,dite_eq_left hj]; exact measurable_pi_apply _
    · simp only [fill,dite_eq_right hj]; exact measurable_const
  have indep : iIndepFun (fun j (u : Input ℤ q) => u j) (inputLaw ℤ ν) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => rowLaw ℤ ν) (X := fun _ f => f)
      (fun _ => measurable_id)
  have sep : IndepFun left right (inputLaw ℤ ν) :=
    indep.indepFun_finset S T (by simp [S,T]) (fun _ => measurable_pi_apply _)
  let j : T := ⟨n,by simp [T]⟩
  have eq : left ⁻¹' (fill ⁻¹' E) = E := by
    ext u
    have same : ∀ i < n, fill (left u) i = u i := fun i hi => by
      have his : i ∈ S := Finset.mem_range.mpr hi
      simp [fill,left,his]
    exact ⟨past _ _ same,past _ _ (fun i hi => (same i hi).symm)⟩
  have e := sep.measure_inter_preimage_eq_mul _ _ (mE.preimage mf) (mD.preimage (measurable_pi_apply j))
  rw [eq] at e
  change inputLaw ℤ ν (E ∩ {u | u n ∈ D}) = inputLaw ℤ ν E * inputLaw ℤ ν {u | u n ∈ D} at e
  have m : inputLaw ℤ ν {u | u n ∈ D} = rowLaw ℤ ν D :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => rowLaw ℤ ν) n).measure_preimage
      mD.nullMeasurableSet
  simp only [Measure.real,e,m,ENNReal.toReal_mul]

def moves (x : ℤ) : Set (Row ℤ q) := {f | ∃ r : Triple q, f x r ≠ r.2.1}

theorem moves_meas (x : ℤ) : MeasurableSet (moves (q := q) x) :=
  (MeasurableSet.of_discrete (s := {f : MapLetter q | ∃ r, f r ≠ r.2.1})).preimage
    (measurable_pi_apply x)

def total (R : Rates q) := ∑ r, intensity R r

theorem total_nonneg (R : Rates q) : 0 ≤ total R :=
  Finset.sum_nonneg fun r _ => (bound_rate R r).1

/-- The chance that a site's table does anything at all in one short step. -/
theorem moves_small (R : Rates q) {δ : ℝ} (h : smallStep R δ) (x : ℤ) :
    (rowLaw ℤ (mapLaw (discretize R h))).real (moves x) ≤ δ * total R := by
  let Q := discretize R h
  let A : Set (MapLetter q) := {f | ∃ r, f r ≠ r.2.1}
  have e : (rowLaw ℤ (mapLaw Q)).real (moves x) = (mapLaw Q).real A :=
    (measurePreserving_eval_infinitePi (fun _ : ℤ => mapLaw Q) x).measureReal_preimage
      (MeasurableSet.of_discrete (s := A)).nullMeasurableSet
  change (rowLaw ℤ (mapLaw Q)).real (moves x) ≤ _
  rw [e]
  have u : A = ⋃ r ∈ (Finset.univ : Finset (Triple q)), {f : MapLetter q | f r = r.2.1}ᶜ := by
    ext f; simp [A]
  rw [u]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  rw [total,Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [probReal_compl_eq_one_sub (MeasurableSet.of_discrete)]
  have v : (mapLaw Q).real {f | f r = r.2.1} = 1 - δ*intensity R r := by
    rw [map_realizes Q r r.2.1]
    simp [Q,discretize,approximant]
  rw [v]; linarith

def differ (N : ℕ) (a : Word q) (n : ℕ) (x : ℤ) : Set (Input ℤ q) :=
  {u | Strong.evolve line a u n x ≠ Strong.evolve (cut N) a u n x}

theorem differ_meas (N : ℕ) (a : Word q) (n : ℕ) (x : ℤ) : MeasurableSet (differ N a n x) :=
  (measurableSet_eq_fun ((read_point n x).comp (measurable_evolve line a))
    ((read_point n x).comp (measurable_evolve (cut N) a))).compl

theorem differ_past (N : ℕ) (a : Word q) (n : ℕ) (x : ℤ) (u w : Input ℤ q)
    (e : ∀ j < n, u j = w j) (h : u ∈ differ N a n x) : w ∈ differ N a n x := by
  simp only [differ,Set.mem_ofPred_eq] at h ⊢
  rwa [causal line a u w n e n le_rfl,causal (cut N) a u w n e n le_rfl] at h

/-- A new difference needs a neighbor that differs and a table that moves. -/
theorem differ_next (N : ℕ) (a : Word q) (n : ℕ) (x : ℤ) (near : x.natAbs < N) :
    differ N a (n+1) x ⊆ differ N a n x ∪
      ((differ N a n (x-1) ∩ {u | u n ∈ moves x}) ∪ (differ N a n (x+1) ∩ {u | u n ∈ moves x})) := by
  intro u h
  by_contra no
  simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_ofPred_eq,not_or,not_and] at no
  obtain ⟨c,l,r⟩ := no
  have c' : Strong.evolve line a u n x = Strong.evolve (cut N) a u n x := not_not.mp c
  apply h
  simp only [Strong.evolve,cut,near,ite_true,line]
  by_cases m : u n ∈ moves x
  · have l' : Strong.evolve line a u n (x-1) = Strong.evolve (cut N) a u n (x-1) := not_not.mp fun k => l k m
    have r' : Strong.evolve line a u n (x+1) = Strong.evolve (cut N) a u n (x+1) := not_not.mp fun k => r k m
    rw [c',l',r']
  · have s : ∀ t : Triple q, u n x t = t.2.1 := by simpa [moves] using m
    rw [s,s]; exact c'

/-- The chance that the cut is felt at x after n steps. -/
theorem differ_small (R : Rates q) {δ : ℝ} (h : smallStep R δ) (N : ℕ) (a : Word q) (n : ℕ) (x : ℤ) :
    (inputLaw ℤ (mapLaw (discretize R h))).real (differ N a n x) ≤
      (1 + 4*(δ*total R))^n * (2^x.natAbs/2^N) := by
  have c0 : 0 ≤ δ*total R := mul_nonneg h.1.le (total_nonneg R)
  have far (n : ℕ) (x : ℤ) (hx : ¬ x.natAbs < N) :
      (1:ℝ) ≤ (1 + 4*(δ*total R))^n * (2^x.natAbs/2^N) := by
    have p : (1:ℝ) ≤ (1 + 4*(δ*total R))^n := one_le_pow₀ (by linarith)
    have s : (1:ℝ) ≤ 2^x.natAbs/2^N := by
      rw [one_le_div (by positivity)]
      exact pow_le_pow_right₀ one_le_two (not_lt.mp hx)
    exact one_le_mul_of_one_le_of_one_le p s
  induction n generalizing x with
  | zero =>
    have e : differ N a 0 x = ∅ := by ext u; simp [differ,Strong.evolve]
    rw [e,measureReal_empty]; positivity
  | succ n ih =>
    by_cases hx : x.natAbs < N
    swap
    · exact measureReal_le_one.trans (far _ _ hx)
    have side (y : ℤ) (hy : y.natAbs ≤ x.natAbs+1) :
        (inputLaw ℤ (mapLaw (discretize R h))).real (differ N a n y ∩ {u | u n ∈ moves x}) ≤
          (1 + 4*(δ*total R))^n * (2^x.natAbs/2^N) * (2*(δ*total R)) := by
      rw [fresh n (differ_meas N a n y) (differ_past N a n y) (moves_meas x)]
      have p : (2:ℝ)^y.natAbs ≤ 2^x.natAbs*2 := by
        rw [← pow_succ]; exact pow_le_pow_right₀ one_le_two hy
      have b : (1 + 4*(δ*total R))^n * ((2:ℝ)^y.natAbs/2^N) ≤
          (1 + 4*(δ*total R))^n * (2^x.natAbs*2/2^N) := by gcongr
      refine (mul_le_mul ((ih y).trans b) (moves_small R h x) measureReal_nonneg (by positivity)).trans
        (le_of_eq ?_)
      ring
    refine (measureReal_mono (differ_next N a n x hx)).trans ((measureReal_union_le _ _).trans ?_)
    have both := (measureReal_union_le (μ := inputLaw ℤ (mapLaw (discretize R h)))
      (differ N a n (x-1) ∩ {u | u n ∈ moves x}) (differ N a n (x+1) ∩ {u | u n ∈ moves x})).trans
      (add_le_add (side (x-1) (by omega)) (side (x+1) (by omega)))
    refine (add_le_add (ih x) both).trans (le_of_eq ?_)
    ring

/-- The same, in elapsed time. -/
theorem differ_time (R : Rates q) {δ : ℝ} (h : smallStep R δ) (N : ℕ) (a : Word q) {n : ℕ} {t : ℝ}
    (nt : n*δ ≤ t) (x : ℤ) :
    (inputLaw ℤ (mapLaw (discretize R h))).real (differ N a n x) ≤
      Real.exp (4*t*total R) * (2^x.natAbs/2^N) := by
  refine (differ_small R h N a n x).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have c := total_nonneg R
  have one : 1 + 4*(δ*total R) ≤ Real.exp (4*(δ*total R)) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by have := mul_nonneg h.1.le c; linarith) one n).trans ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  nlinarith

end
end Gacs.Paper.Continuous
#print axioms Gacs.Paper.Continuous.differ_time
