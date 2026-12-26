module

public import Paper.Statements
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # The statement of Theorem D

This file imports the definitions of `Paper/Statements.lean` and Mathlib, and nothing else. It contains every further
definition which a reader has to trust in order to know what Theorem D says. The only proofs in it show that the
time-sliced matrix is a transition matrix. `Paper/Continuous.lean` proves the statement.

Theorem D is Theorem 3.2 (p. 21) of P. Gács, *Reliable cellular automata with self-organization*,
arXiv:math/0003117v2 (2024): memory in continuous time. -/

@[expose] public section

namespace Memory
open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section

variable {q d : ℕ}

/-- A transition rate matrix (Definition 2.16): in the context `r` the cell jumps to the state `y` at the rate `R(r, y)`.
The rate of the present state is zero. -/
structure RateMatrix (q : ℕ) where
  rate : Context q → State q → ℝ
  nonneg : ∀ r y, 0 ≤ rate r y
  center : ∀ r, rate r r.2.1 = 0

/-- The total rate at which the cell leaves its state. -/
def RateMatrix.leave (R : RateMatrix q) (r : Context q) : ℝ := ∑ y, R.rate r y

/-- The time step `δ` is so small that the sliced matrix has positive entries on the diagonal. -/
def RateMatrix.Fine (R : RateMatrix q) (δ : ℝ) : Prop := 0 < δ ∧ ∀ r, δ * R.leave r < 1

/-- The entries of the sliced matrix (p. 18): `δ R(r, y)` for a new state `y`, and the rest for the present state. -/
def RateMatrix.sliceProb (R : RateMatrix q) (δ : ℝ) (r : Context q) (y : State q) : ℝ :=
  if y = r.2.1 then 1 - δ * R.leave r else δ * R.rate r y

theorem RateMatrix.slice_nonneg (R : RateMatrix q) {δ : ℝ} (h : R.Fine δ) (r : Context q) (y : State q) :
    0 ≤ R.sliceProb δ r y := by
  unfold sliceProb
  split
  · exact sub_nonneg.mpr (h.2 r).le
  · exact mul_nonneg h.1.le (R.nonneg r y)

theorem RateMatrix.slice_total (R : RateMatrix q) (δ : ℝ) (r : Context q) : ∑ y, R.sliceProb δ r y = 1 := by
  have e : ∑ y ∈ Finset.univ.erase r.2.1, R.sliceProb δ r y = δ * R.leave r := by
    rw [leave,← Finset.sum_erase_add _ _ (Finset.mem_univ r.2.1),R.center,add_zero,Finset.mul_sum]
    exact Finset.sum_congr rfl fun y h => ite_eq_right (Finset.ne_of_mem_erase h)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r.2.1),e,sliceProb,ite_eq_left rfl]
  ring

/-- The automaton in discrete time with the step `δ`. -/
def RateMatrix.slice (R : RateMatrix q) {δ : ℝ} (h : R.Fine δ) : Matrix q where
  prob := R.sliceProb δ
  total := R.slice_total δ
  range r y := ⟨R.slice_nonneg h r y,(Finset.single_le_sum (f := R.sliceProb δ r)
    (fun y _ => R.slice_nonneg h r y) (Finset.mem_univ y)).trans_eq (R.slice_total δ r)⟩

/-- `ν` is the law of the process on the line with the rates `R` which starts with the state `a` in every cell (pp. 17-18).
For every sequence of time steps which tends to zero, the trajectories of the sliced automata converge to `ν` in
distribution at every finite set of places and times. At the time `t` the sliced automaton has made `⌊t/δ⌋` steps. -/
def Process (R : RateMatrix q) (a : State q) (ν : Measure (ℝ≥0 → ℤ → State q)) : Prop :=
  IsProbabilityMeasure ν ∧
  ∀ (I : Finset (ℝ≥0 × ℤ)) (y : ℝ≥0 × ℤ → State q) (δ : ℕ → ℝ) (h : ∀ k, R.Fine (δ k))
    (μ : ℕ → Measure (History ℤ q)), Tendsto δ atTop (𝓝 0) →
    (∀ k, Trajectory line (R.slice (h k)) a (μ k)) →
    Tendsto (fun k => (μ k).real {w | ∀ p ∈ I, w ⌊(p.1 : ℝ) / δ k⌋₊ p.2 = y p}) atTop
      (𝓝 (ν.real {w | ∀ p ∈ I, w p.1 p.2 = y p}))

/-- `R'` is an `ε`-perturbation of `R`: each rate changes by less than `ε` (Definition 2.20). -/
def NearRates (R R' : RateMatrix q) (ε : ℝ) : Prop := ∀ r y, |R'.rate r y - R.rate r y| < ε

/-- **Theorem D.** For every `c > 0` there are one rate matrix, one field and constants `C`, `δ`, such that for every message
there is a state `a` with this content of the field, and the following holds for all `0 < ε ≤ δ` and every
`ε`-perturbation of the rates. The process which starts with `a` in every cell exists, and at every place and every time
`t > 0` it shows a wrong message with probability less than `t^(-c) + C ε`. -/
def TheoremD : Prop :=
  ∀ c : ℝ, 0 < c → ∃ (q d : ℕ) (R : RateMatrix q) (F : Field q d) (C δ : ℝ), 0 < C ∧ 0 < δ ∧
    ∀ s : State d, ∃ a : State q, read F a = s ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ R' : RateMatrix q, NearRates R R' ε →
      (∃ ν, Process R' a ν) ∧
      ∀ ν, Process R' a ν →
        (∀ᵐ w ∂ν, w 0 = fun _ => a) ∧
        ∀ (x : ℤ) (t : ℝ≥0), 0 < t → ν.real {w | read F (w t x) ≠ s} < (t : ℝ) ^ (-c) + C * ε

/-- **Theorem E, continuous time.** For every `β < 1` there are a rate matrix and a field such that, for all small `ε` and
every `ε`-perturbation of the rates, the field is wrong with probability at most `ε^β`, at every place and every time. -/
def TheoremE' : Prop :=
  ∀ β : ℝ, β < 1 → ∃ (q d : ℕ) (R : RateMatrix q) (F : Field q d) (δ : ℝ), 0 < δ ∧
    ∀ s : State d, ∃ a : State q, read F a = s ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ R' : RateMatrix q, NearRates R R' ε →
      (∃ ν, Process R' a ν) ∧
      ∀ ν, Process R' a ν → ∀ (x : ℤ) (t : ℝ≥0), ν.real {w | read F (w t x) ≠ s} ≤ ε ^ β

end
end Memory
