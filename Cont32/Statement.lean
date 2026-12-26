module

public import Gacs.Paper.S02.Rates
public import Gacs.Strong.Paths

/-! DRAFT for review. Not installed, not adopted. `Continuous.Target` is not proved.
Gács, math/0003117v2, Theorem 3.2 (p. 21): a one-dimensional rate matrix that
remembers a field from constant starts, in continuous time.

* The process is defined as on p. 18: the limit of time-sliced automata.
* A perturbation changes each rate by less than ε (Definition 2.20).
* `Target` is the weak reading: for each allowed error κ, some rate matrix.
  The proof of Theorem 7.3 gives this order, since clocks fail at a fixed rate.
* `Strongest` is the reading Definition 3.1 asks for: one rate matrix whose error
  shrinks with the noise. It implies `Target`. See `Strong32.lean`. -/

@[expose] public section

namespace Gacs.Paper.Continuous
open MeasureTheory Filter Topology
open Gacs.Strong (Word Triple Table Path Field Runs line read)
open scoped Classical NNReal
noncomputable section

variable {q d : ℕ}

/-- The law of the continuous process: every time-sliced version converges to it
on every finite set of sites and times. -/
def Limit (R : Rates q) (a : Word q) (ν : Measure (ℝ≥0 → ℤ → Word q)) : Prop :=
  IsProbabilityMeasure ν ∧
  ∀ (I : Finset (ℝ≥0 × ℤ)) (y : ℝ≥0 × ℤ → Word q) (δ : ℕ → ℝ) (h : ∀ k, smallStep R (δ k))
    (μ : ℕ → Measure (Path ℤ q)), Tendsto δ atTop (𝓝 0) →
    (∀ k, Runs line (discretize R (h k)) a (μ k)) →
    Tendsto (fun k => (μ k).real {w | ∀ p ∈ I, w ⌊(p.1:ℝ)/δ k⌋₊ p.2 = y p}) atTop
      (𝓝 (ν.real {w | ∀ p ∈ I, w p.1 p.2 = y p}))

/-- Theorem 3.2. -/
def Target : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ (q d : ℕ) (R : Rates q) (F : Field q d) (ε : ℝ) (f : ℝ≥0 → ℝ),
    0 < ε ∧ Tendsto f atTop (𝓝 0) ∧ ∀ s : Word d, ∃ a : Word q, read F a = s ∧
    ∀ R' : Rates q, nearRates R R' ε → (∃ ν, Limit R' a ν) ∧
      ∀ ν, Limit R' a ν → ∀ (x : ℤ) (t : ℝ≥0), 0 < t → ν.real {w | read F (w t x) ≠ s} < f t + κ

/-- The part about the machine. It speaks only of ordinary discrete-time laws,
so all present probability tools apply. The bound may not depend on the slice. -/
def Sliced : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ (q d : ℕ) (R : Rates q) (F : Field q d) (ε : ℝ) (f : ℝ≥0 → ℝ),
    0 < ε ∧ Tendsto f atTop (𝓝 0) ∧ ∀ s : Word d, ∃ a : Word q, read F a = s ∧
    ∀ R' : Rates q, nearRates R R' ε → ∃ δ₀ > 0, ∀ (δ : ℝ) (h : smallStep R' δ), δ ≤ δ₀ →
      ∀ μ, Runs line (discretize R' h) a μ → ∀ (x : ℤ) (t : ℝ≥0), 0 < t →
        μ.real {w | read F (w ⌊(t:ℝ)/δ⌋₊ x) ≠ s} ≤ f t + κ

/-- The part about the process. It mentions no machine. -/
def Exists : Prop := ∀ (q : ℕ) (R : Rates q) (a : Word q), ∃ ν, Limit R a ν

/-- One site at one time takes finitely many values, so an event there is a finite sum. -/
theorem split {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {g : Ω → Word q} (m : Measurable g) (S : Finset (Word q)) :
    μ.real {w | g w ∈ S} = ∑ y ∈ S, μ.real {w | g w = y} := by
  have e : {w | g w ∈ S} = ⋃ y ∈ S, {w | g w = y} := by ext w; simp
  rw [e,measureReal_biUnion_finset]
  · intro a _ b _ ne
    exact Set.disjoint_left.mpr fun w p r => ne (p.symm.trans r)
  · exact fun y _ => m (measurableSet_singleton y)

/-- The two parts together give Theorem 3.2. -/
theorem target (h : Sliced) (e : Exists) : Target := by
  intro κ pos
  obtain ⟨q,d,R,F,ε,f,εp,lim,spec⟩ := h (κ/2) (half_pos pos)
  refine ⟨q,d,R,F,ε,f,εp,lim,fun s => ?_⟩
  obtain ⟨a,start,ok⟩ := spec s
  refine ⟨a,start,fun R' near => ⟨e q R' a,fun ν hν x t tp => ?_⟩⟩
  obtain ⟨δ₀,δp,bound⟩ := ok R' near
  obtain ⟨b,bp,small⟩ := sufficiently_small R'
  let δ : ℕ → ℝ := fun k => min δ₀ b / ((k:ℝ)+1)
  have mp : 0 < min δ₀ b := lt_min δp bp
  have le (k : ℕ) : δ k ≤ min δ₀ b := div_le_self mp.le (by have := k.cast_nonneg (α := ℝ); linarith)
  have hs (k : ℕ) : smallStep R' (δ k) := small _ (by positivity) ((le k).trans (min_le_right _ _))
  choose μ hμ using fun k => Strong.runs_exists line (discretize R' (hs k)) a
  have zero : Tendsto δ atTop (𝓝 0) := by
    simpa [δ,div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (min δ₀ b)
  let S : Finset (Word q) := Finset.univ.filter fun y => read F y ≠ s
  have : IsProbabilityMeasure ν := hν.1
  have conv : Tendsto (fun k => (μ k).real {w | read F (w ⌊(t:ℝ)/δ k⌋₊ x) ≠ s}) atTop
      (𝓝 (ν.real {w | read F (w t x) ≠ s})) := by
    have l (k : ℕ) : (μ k).real {w | read F (w ⌊(t:ℝ)/δ k⌋₊ x) ≠ s} =
        ∑ y ∈ S, (μ k).real {w | w ⌊(t:ℝ)/δ k⌋₊ x = y} := by
      have : IsProbabilityMeasure (μ k) := (hμ k).1
      rw [← split (μ k) (g := fun w => w ⌊(t:ℝ)/δ k⌋₊ x) (by fun_prop) S]
      simp [S]
    have r : ν.real {w | read F (w t x) ≠ s} = ∑ y ∈ S, ν.real {w | w t x = y} := by
      rw [← split ν (g := fun w => w t x) (by fun_prop) S]
      simp [S]
    simp only [l,r]
    refine tendsto_finsetSum _ fun y _ => ?_
    simpa using hν.2 {(t,x)} (fun _ => y) δ hs μ zero hμ
  have top := le_of_tendsto' conv fun k =>
    bound (δ k) (hs k) ((le k).trans (min_le_left _ _)) (μ k) (hμ k) x t tp
  linarith

/-- Coins that settle at random moments cost no more than coins read on a known
date, if they are independent. `m i` is the chance that coin `i` settles now. -/
theorem random_dates {ι : Type} (I : Finset ι) (m : ι → ℝ) {p t : ℝ} (pt : p ≤ t) (t1 : t ≤ 1)
    (m0 : ∀ i ∈ I, 0 ≤ m i) :
    (1-t)^I.card ≤ ∏ i ∈ I, ((1 - m i)*(1-t) + m i*(1-p)) := by
  rw [← Finset.prod_const]
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I ni ih =>
    rw [Finset.prod_insert ni,Finset.prod_insert ni]
    have k := m0 i (Finset.mem_insert_self _ _)
    have one : 1-t ≤ (1 - m i)*(1-t) + m i*(1-p) := by
      nlinarith [mul_nonneg k (sub_nonneg.mpr pt)]
    have zero : 0 ≤ 1-t := sub_nonneg.mpr t1
    exact mul_le_mul one (ih fun j hj => m0 j (Finset.mem_insert_of_mem hj))
      (Finset.prod_nonneg fun _ _ => zero) (zero.trans one)

/-- Theorem 3.2 as Definition 3.1 (p. 20) reads: ONE rate matrix, and an error
f(t) + C·ε for every small enough perturbation ε. -/
def Strongest : Prop :=
  ∃ (q d : ℕ) (R : Rates q) (F : Field q d) (C δ : ℝ) (f : ℝ≥0 → ℝ),
    0 < C ∧ 0 < δ ∧ Tendsto f atTop (𝓝 0) ∧ ∀ s : Word d, ∃ a : Word q, read F a = s ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ R' : Rates q, nearRates R R' ε → (∃ ν, Limit R' a ν) ∧
      ∀ ν, Limit R' a ν → ∀ (x : ℤ) (t : ℝ≥0), 0 < t → ν.real {w | read F (w t x) ≠ s} < f t + C*ε

/-- The strong reading implies the weak one. -/
theorem weaken (h : Strongest) : Target := by
  intro κ pos
  obtain ⟨q,d,R,F,C,δ,f,Cp,δp,lim,spec⟩ := h
  refine ⟨q,d,R,F,min δ (κ/C),f,lt_min δp (div_pos pos Cp),lim,fun s => ?_⟩
  obtain ⟨a,start,ok⟩ := spec s
  refine ⟨a,start,fun R' near => ?_⟩
  obtain ⟨e,b⟩ := ok _ (lt_min δp (div_pos pos Cp)) (min_le_left _ _) R' near
  refine ⟨e,fun ν hν x t tp => (b ν hν x t tp).trans_le ?_⟩
  have := mul_le_mul_of_nonneg_left (min_le_right δ (κ/C)) Cp.le
  rw [mul_div_cancel₀ _ Cp.ne'] at this
  linarith

end
end Gacs.Paper.Continuous
#print axioms Gacs.Paper.Continuous.target
#print axioms Gacs.Paper.Continuous.random_dates
#print axioms Gacs.Paper.Continuous.weaken
