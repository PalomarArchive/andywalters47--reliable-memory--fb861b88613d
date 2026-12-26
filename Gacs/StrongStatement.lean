module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Infinite-space discrete Theorem 3.1 of Gács, math/0003117v2, pp. 20–21.
The matrix perturbation convention is explicit below. A fixed table per
exponent must work at all sufficiently small rates from constant starts. -/

@[expose] public section

namespace Gacs.Strong
open MeasureTheory
noncomputable section

abbrev Word (q : ℕ) := Fin q → Bool
abbrev Triple (q : ℕ) := Word q × Word q × Word q
abbrev Path (X : Type) (q : ℕ) := ℕ → X → Word q
abbrev View (X : Type) := X → X × X × X

def line : View ℤ := fun x => (x-1, x, x+1)

structure Field (q d : ℕ) where
  nonempty : 0 < d
  pos : Fin d → Fin q
  ordered : StrictMono pos

structure Table (q : ℕ) where
  entry : Triple q → Word q → ℝ
  range : ∀ r a, entry r a ∈ Set.Icc (0 : ℝ) 1
  total : ∀ r, ∑ a, entry r a = 1

variable {X : Type} {q d : ℕ}

def read (F : Field q d) (a : Word q) : Word d := a ∘ F.pos

def localRow (v : View X) (w : Path X q) (n : ℕ) (x : X) : Triple q :=
  (w n (v x).1, w n (v x).2.1, w n (v x).2.2)

def Past (n : ℕ) (H : Set (Path X q)) : Prop :=
  MeasurableSet H ∧ ∀ w u, (∀ m ≤ n, w m = u m) → w ∈ H → u ∈ H

/-- The initial row is one symbol repeated everywhere. Definition 2.14
is integrated over every measurable event in the past through time n.
The fresh outputs at distinct sites are conditionally independent. -/
def Runs (v : View X) (Q : Table q) (a : Word q) (μ : Measure (Path X q)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ w ∂μ, w 0 = fun _ => a) ∧
  ∀ n (S : Finset X) (y : X → Word q) H, Past n H →
    μ.real (H ∩ {w | ∀ x ∈ S, w (n+1) x = y x}) =
      ∫ w in H, ∏ x ∈ S, Q.entry (localRow v w n x) (y x) ∂μ

/-- Every nearby stochastic table is tested, including the unchanged
table and replacement by any independent letter with probability ε. -/
def Near (P Q : Table q) (ε : ℝ) : Prop :=
  ∀ r y, |Q.entry r y - P.entry r y| ≤ ε

/-- A bound on each individual observation, uniform over sites and times.
The field is correct at time zero by the condition on the starting letter. -/
def Accurate (F : Field q d) (s : Word d) (c C ε : ℝ) (μ : Measure (Path X q)) : Prop :=
  ∀ (x : X) (n : ℕ), 0 < n →
    μ.real {w | read F (w n x) ≠ s} < (n : ℝ) ^ (-c) + C * ε

/-- The constants and the one starting letter per message work for
all small perturbations. Existence is required for each table and start. -/
def Remembers (v : View X) (P : Table q) (F : Field q d) (c : ℝ) : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧
  ∀ s : Word d, ∃ a : Word q, read F a = s ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ Q : Table q, Near P Q ε →
    (∃ μ, Runs v Q a μ) ∧ ∀ μ, Runs v Q a μ → Accurate F s c C ε μ

/-- The required homogeneous, synchronous, infinite-line assertion.
Only the line view is allowed. The alphabet, table and field are fixed
before the message, noise level, site and observation time are chosen. -/
def Target : Prop :=
  ∀ c : ℝ, 1 < c → ∃ (q d : ℕ) (P : Table q) (F : Field q d), Remembers line P F c

end
end Gacs.Strong
