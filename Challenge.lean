module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Tactic.FunProp

/-! # What is claimed

This file imports Mathlib and nothing else. It states the theorems of the paper without proofs: each `sorry` below is
deliberate. `Solution.lean` has the proofs. The command `lake comparator` checks that the proofs prove exactly these
statements, with exactly these definitions, from the three standard axioms of Lean.

The definitions are those of `Paper/Statements.lean`, `Paper/ContinuousStatement.lean` and `Gacs/Paper/S06/Official.lean`,
word for word. Page numbers refer to P. Gács, *Reliable cellular automata with self-organization*,
arXiv:math/0003117v2 (2024). Theorems A and B are Theorem 3.1 there, and Theorem D is Theorem 3.2. -/

@[expose] public section

namespace Memory
open MeasureTheory
noncomputable section

-- Lean knows two equal ways to regard the real numbers as a normed space. The imports for Problem 18 would make it choose the
-- other one. This line keeps the choice of `Paper/Statements.lean`, because the comparison is literal.
attribute [-instance] InnerProductSpace.toNormedSpace

/-! ## Space, states, histories -/

/-- A local state is a string of `q` bits (p. 11). -/
abbrev State (q : ℕ) := Fin q → Bool

/-- The states of a cell's left neighbour, of the cell itself, and of its right neighbour. -/
abbrev Context (q : ℕ) := State q × State q × State q

/-- A space-time history: `w n x` is the state of site `x` at time `n`. -/
abbrev History (X : Type) (q : ℕ) := ℕ → X → State q

/-- The three sites which a site reads. -/
abbrev Neighbours (X : Type) := X → X × X × X

/-- The infinite line. -/
def line : Neighbours ℤ := fun x => (x-1, x, x+1)

/-- The ring of `N` cells. -/
def ring (N : ℕ) : Neighbours (ZMod N) := fun x => (x-1, x, x+1)

/-- What site `x` reads at time `n`. -/
def context {X : Type} {q : ℕ} (v : Neighbours X) (w : History X q) (n : ℕ) (x : X) : Context q :=
  (w n (v x).1, w n (v x).2.1, w n (v x).2.2)

/-! ## The transition matrix and the field -/

/-- A probabilistic transition matrix `P(r, y)`: the probability of the new state `y` in the context `r` (Section 2.3). -/
structure Matrix (q : ℕ) where
  prob : Context q → State q → ℝ
  range : ∀ r y, prob r y ∈ Set.Icc (0 : ℝ) 1
  total : ∀ r, ∑ y, prob r y = 1

/-- A field: `d ≥ 1` chosen bit positions of the state (Definition 3.1). -/
structure Field (q d : ℕ) where
  nonempty : 0 < d
  pos : Fin d → Fin q
  ordered : StrictMono pos

/-- The content of the field `F` in the state `a`. -/
def read {q d : ℕ} (F : Field q d) (a : State q) : State d := a ∘ F.pos

/-! ## Random histories -/

/-- `H` is an event which is decided by the history up to and including time `n`. -/
def Past {X : Type} {q : ℕ} (n : ℕ) (H : Set (History X q)) : Prop :=
  MeasurableSet H ∧ ∀ w u, (∀ m ≤ n, w m = u m) → w ∈ H → u ∈ H

/-- `μ` is the law of a trajectory of the matrix `Q` which starts with the state `a` in every cell. Given the past up to
time `n`, the states at time `n+1` of any finite set `S` of cells are independent, each with the law `Q(context, ·)`. -/
def Trajectory {X : Type} {q : ℕ} (v : Neighbours X) (Q : Matrix q) (a : State q) (μ : Measure (History X q)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ w ∂μ, w 0 = fun _ => a) ∧
  ∀ n (S : Finset X) (y : X → State q) H, Past n H →
    μ.real (H ∩ {w | ∀ x ∈ S, w (n+1) x = y x}) =
      ∫ w in H, ∏ x ∈ S, Q.prob (context v w n x) (y x) ∂μ

/-- `Q` is an `ε`-perturbation of `P`: no entry differs by more than `ε`. -/
def Near {q : ℕ} (P Q : Matrix q) (ε : ℝ) : Prop :=
  ∀ r y, |Q.prob r y - P.prob r y| ≤ ε

/-- The probability which `P` gives to a set `B` of states in the context `r`. -/
def mass {q : ℕ} (P : Matrix q) (r : Context q) (B : Finset (State q)) : ℝ := ∑ y ∈ B, P.prob r y

/-- `μ` is the law of a *noisy history* of `P` at level `ε`. It starts with the state `a` in every cell. Choose, for every
cell `x` of a finite set and every context `r`, a set `A x r` of states. Given the past up to time `n`, the probability
that at time `n+1` all these cells have a state in their set is at most the product, over the cells, of
`min 1 (P(r, A x r) + ε)`. The process need not be Markov: the noise may depend on the whole past. -/
def Noisy {X : Type} {q : ℕ} (v : Neighbours X) (P : Matrix q) (a : State q) (ε : ℝ) (μ : Measure (History X q)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ w ∂μ, w 0 = fun _ => a) ∧
  ∀ n (S : Finset X) (A : X → Context q → Finset (State q)) H, Past n H →
    μ.real (H ∩ {w | ∀ x ∈ S, w (n+1) x ∈ A x (context v w n x)}) ≤
      ∫ w in H, ∏ x ∈ S, min 1 (mass P (context v w n x) (A x (context v w n x)) + ε) ∂μ

/-! ## Memory -/

/-- On the line: at every site and every time `n ≥ 1` the field differs from the message `s` with probability less than
`n^(-c) + C ε`. This is (3.1) with `f(t) = t^(-c)`. -/
def LineBound {X : Type} {q d : ℕ} (F : Field q d) (s : State d) (c C ε : ℝ) (μ : Measure (History X q)) : Prop :=
  ∀ (x : X) (n : ℕ), 0 < n → μ.real {w | read F (w n x) ≠ s} < (n : ℝ) ^ (-c) + C * ε

/-- The function (3.2). -/
def h₀ (N : ℕ) (c : ℝ) : ℝ := c ^ Real.sqrt (Real.log N)

/-- On a ring of `N` cells there are two further terms: `C N^(-c)`, and a term which grows with the time. -/
def RingBound {q d : ℕ} (F : Field q d) (s : State d) (c c₂ C ε : ℝ) (N : ℕ) (μ : Measure (History (ZMod N) q)) : Prop :=
  ∀ (x : ZMod N) (n : ℕ), 0 < n →
    μ.real {w | read F (w n x) ≠ s} < (n : ℝ) ^ (-c) + C * (N : ℝ) ^ (-c) + C * ε + C * n * ε ^ h₀ N c₂

/-- `P` remembers the field `F` on the line, under every noisy history. -/
def Remembers {q d : ℕ} (P : Matrix q) (F : Field q d) (c : ℝ) : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧
  ∀ s : State d, ∃ a : State q, read F a = s ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ μ, Noisy line P a ε μ → LineBound F s c C ε μ

/-- `P` remembers the field `F` on the line, for every perturbed matrix; and trajectories exist. -/
def RemembersMatrix {q d : ℕ} (P : Matrix q) (F : Field q d) (c : ℝ) : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧
  ∀ s : State d, ∃ a : State q, read F a = s ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ Q : Matrix q, Near P Q ε →
    (∃ μ, Trajectory line Q a μ) ∧ ∀ μ, Trajectory line Q a μ → LineBound F s c C ε μ

/-- One matrix, one field, one starting state for each message and one set of constants serve the line and every ring with
at least `N₀` cells. -/
def RemembersEverywhere {q d : ℕ} (P : Matrix q) (F : Field q d) (c : ℝ) : Prop :=
  ∃ (C δ c₂ : ℝ) (N₀ : ℕ), 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧ 1 < c₂ ∧ 0 < N₀ ∧
  ∀ s : State d, ∃ a : State q, read F a = s ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ δ →
    (∀ μ, Noisy line P a ε μ → LineBound F s c C ε μ) ∧
    ∀ N, N₀ ≤ N → ∀ μ, Noisy (ring N) P a ε μ → RingBound F s c c₂ C ε N μ

/-- **Theorem A.** For every `c > 1` there are a transition matrix on the line and a field which it remembers from uniform
starts: under every noisy history, and in particular for every perturbed matrix. -/
def TheoremA : Prop :=
  ∀ c : ℝ, 1 < c → ∃ (q d : ℕ) (P : Matrix q) (F : Field q d), Remembers P F c ∧ RemembersMatrix P F c

/-- **Theorem B.** The same on the line and on all large rings at once. -/
def TheoremB : Prop :=
  ∀ c : ℝ, 1 < c → ∃ (q d : ℕ) (P : Matrix q) (F : Field q d), RemembersEverywhere P F c

/-- **Theorem E, discrete time.** For every `β < 1` there are a transition matrix on the line and a field such that, for all
small `ε`, the field is wrong with probability at most `ε^β`, at every site and at every time, however late or early. This
holds under every noisy history and for every perturbed matrix. So the error tends to zero with the noise. -/
def TheoremE : Prop :=
  ∀ β : ℝ, β < 1 → ∃ (q d : ℕ) (P : Matrix q) (F : Field q d) (δ : ℝ), 0 < δ ∧
  ∀ s : State d, ∃ a : State q, read F a = s ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ δ →
    (∀ μ, Noisy line P a ε μ → ∀ (x : ℤ) (n : ℕ), μ.real {w | read F (w n x) ≠ s} ≤ ε ^ β) ∧
    ∀ Q : Matrix q, Near P Q ε → ∀ μ, Trajectory line Q a μ → ∀ (x : ℤ) (n : ℕ), μ.real {w | read F (w n x) ≠ s} ≤ ε ^ β

/-! ## Continuous time -/

open Filter Topology
open scoped NNReal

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

/-! ## The theorems -/

namespace Memory

/-- **Theorem A** (Gács, Theorem 3.1, infinite line). For every `c > 1` some nearest-neighbour automaton on `ℤ` keeps a message
from a uniform start: for all small `ε`, a read at time `n ≥ 1` is wrong with probability less than `n^(-c) + C ε`. -/
theorem theoremA : TheoremA := by
  sorry

/-- **Theorem B** (Theorem 3.1 with rings). One matrix serves the line and every ring of `N ≥ N₀` cells; on a ring the bound
has the further terms `C N^(-c)` and `C n ε^h₀(N)`, the second of which grows with the time `n`. -/
theorem theoremB : TheoremB := by
  sorry

/-- **Theorem D** (Gács, Theorem 3.2, for independent cells in continuous time): the bound `t^(-c) + C ε` for one rate matrix. -/
theorem theoremD : TheoremD := by
  sorry

/-- **Theorem E**, discrete time: for `β < 1` the error is at most `ε^β` at each site and time. Not stated in the source. -/
theorem theoremE : TheoremE := by
  sorry

/-- **Theorem E**, continuous time: the same bound `ε^β` for a rate matrix. Not stated in the source. -/
theorem theoremE' : TheoremE' := by
  sorry

end Memory

/-! ## The positive rates conjecture: Problem 18 of the Mathathon -/

namespace Mathathon.P18

open MeasureTheory ProbabilityTheory

/-- A local rule of a one-dimensional nearest-neighbour probabilistic cellular automaton with
state set `Fin k`: `T a b c` is the law of the next state of a site whose left neighbour, the site
itself and its right neighbour are currently in states `a`, `b`, `c`. -/
abbrev LocalRule (k : ℕ) : Type := Fin k → Fin k → Fin k → PMF (Fin k)

/-- The rule has positive rates: from every neighbourhood, every state is reached with positive
probability. -/
def PositiveRates {k : ℕ} (T : LocalRule k) : Prop :=
  ∀ a b c s : Fin k, 0 < T a b c s

/-- The one-step transition kernel of the automaton on configurations `ℤ → Fin k`: given the
configuration `η`, all sites update simultaneously and independently, site `x` taking its next
state with law `T (η (x - 1)) (η x) (η (x + 1))`. -/
noncomputable def transitionKernel {k : ℕ} (T : LocalRule k) :
    Kernel (ℤ → Fin k) (ℤ → Fin k) where
  toFun η := Measure.infinitePi fun x : ℤ => (T (η (x - 1)) (η x) (η (x + 1))).toMeasure
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
        (fun _ => by simp)) ?_
    rintro _ ⟨s, t, ht, rfl⟩
    have ht' : ∀ i, MeasurableSet (t i) := fun i => ht i (Set.mem_univ i)
    have h : (fun η : ℤ → Fin k =>
        (Measure.infinitePi fun x : ℤ => (T (η (x - 1)) (η x) (η (x + 1))).toMeasure)
          ((s : Set ℤ).pi t)) =
        fun η => ∏ x ∈ s, (T (η (x - 1)) (η x) (η (x + 1))).toMeasure (t x) := by
      funext η
      exact Measure.infinitePi_pi _ (fun i _ => ht' i)
    rw [h]
    refine Finset.measurable_prod s fun x _ => ?_
    have hg : Measurable
        (fun p : Fin k × Fin k × Fin k => (T p.1 p.2.1 p.2.2).toMeasure (t x)) :=
      measurable_of_countable _
    have hf : Measurable (fun η : ℤ → Fin k => (η (x - 1), η x, η (x + 1))) := by
      fun_prop
    exact (hg.comp hf :)

/-- **Corollary C.** The conclusion is Problem 18 of the Mathathon, with the name, the definitions and the statement of its official file. -/
theorem exists_positiveRates_two_invariant_measures :
    ∃ (k : ℕ) (T : LocalRule k), PositiveRates T ∧
      ∃ μ ν : Measure (ℤ → Fin k), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        (transitionKernel T).Invariant μ ∧ (transitionKernel T).Invariant ν ∧ μ ≠ ν := by
  sorry

end Mathathon.P18
