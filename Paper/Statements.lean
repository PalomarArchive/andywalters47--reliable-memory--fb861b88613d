module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Defs

/-! # The statements of the paper

This file imports Mathlib and nothing else. It contains every definition which a reader has to trust in order to know what
Theorems A and B say, and no proof. `Paper/Results.lean` proves the two statements, and proves that they are equivalent
to the statements used inside the library.

Page numbers refer to P. Gács, *Reliable cellular automata with self-organization*, arXiv:math/0003117v2 (2024). -/

@[expose] public section

namespace Memory
open MeasureTheory
noncomputable section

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

/-- The sentence on finite space of p. 21, read as a bound for the wrong read at time `n`: no time factor. It is stated with
an additional constant `C` and only for perturbed matrices, which makes it weaker. -/
def PrintedRing {q d : ℕ} (P : Matrix q) (F : Field q d) : Prop :=
  ∃ (C δ c₂ : ℝ) (N₀ : ℕ), 0 < δ ∧ 1 < c₂ ∧
  ∀ s : State d, ∃ a : State q, read F a = s ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ N, N₀ ≤ N → ∀ Q : Matrix q, Near P Q ε →
    ∀ μ, Trajectory (ring N) Q a μ → ∀ (x : ZMod N) (n : ℕ), 0 < n →
      μ.real {w | read F (w n x) ≠ s} ≤ C * ε ^ h₀ N c₂

end
end Memory
