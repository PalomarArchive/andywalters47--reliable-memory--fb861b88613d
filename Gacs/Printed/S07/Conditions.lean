module

public import Gacs.Paper.S02.PCA

/-! §7.1, pp. 59–61. A zero-one event is represented by its
measurable success set, and a product by simultaneous membership.
Conditions are finite families with disjoint space-time rectangles. -/

@[expose] public section

namespace Gacs.Printed.Seven
open Gacs Gacs.Paper

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open scoped ENNReal Classical
noncomputable section

structure Rectangle where
  left : ℤ
  right : ℤ
  low : Time
  high : Time

def region (V : Rectangle) :=
  (Set.Ico V.left V.right) ×ˢ (Set.Ioc V.low V.high)

def after (V : Rectangle) (u : Time) := ∀ z ∈ region V, u ≤ z.2

def separated (V W : Rectangle) := Disjoint (region V) (region W)

def contained (W V : Rectangle) := region W ⊆ region V

/-- A point in two disjoint rectangles cannot exist. -/
theorem separated_excludes {V W : Rectangle} (h : separated V W)
    {x : ℤ} {t : Time} (v : (x,t) ∈ region V) : (x,t) ∉ region W :=
  fun w => Set.disjoint_left.mp h v w

/-- The empty rectangle meets any lower time constraint. -/
theorem after_empty {V : Rectangle} (e : region V = ∅) (u : Time) : after V u := by
  intro z hz
  rw [e] at hz
  contradiction

inductive Kind (α : Type)
  | killer
  | dummy
  | test (a : α)

abbrev Condition (α : Type) := Kind α × Rectangle

structure Tests (Ω α : Type) [MeasurableSpace Ω] where
  bound : α → ℝ≥0∞
  unit : ∀ i, bound i ≤ 1
  event : α → Rectangle → Set Ω
  meas : ∀ i V, MeasurableSet (event i V)
  empty : ∀ i V, region V = ∅ → event i V = ∅

variable {Ω α : Type} [MeasurableSpace Ω] (T : Tests Ω α)

def b : Kind α → ℝ≥0∞
  | .killer => 0
  | .dummy => 1
  | .test i => T.bound i

def g : Condition α → Set Ω
  | (.killer,_) => ∅
  | (.dummy,_) => Set.univ
  | (.test i,V) => T.event i V

/-- Including the two special types, every bound lies in [0,1]. -/
theorem b_le_one (i : Kind α) : b T i ≤ 1 := by
  cases i with
  | killer => exact zero_le_one
  | dummy => exact le_rfl
  | test i => exact T.unit i

/-- Every condition, including both special types, is an event. -/
theorem g_meas (c : Condition α) : MeasurableSet (g T c) := by
  rcases c with ⟨(_|_|i),V⟩
  · exact MeasurableSet.empty
  · exact MeasurableSet.univ
  · exact T.meas _ _

/-- In an empty rectangle the dummy succeeds and no other type does. -/
theorem g_empty (i : Kind α) (V : Rectangle) (h : region V = ∅) :
    g T (i,V) = if i = .dummy then Set.univ else ∅ := by
  cases i <;> simp [g,T.empty _ _ h]

variable {ι : Type}

def disjointWindows (s : Finset ι) (C : ι → Condition α) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → separated (C i).2 (C j).2

def together (s : Finset ι) (C : ι → Condition α) := {ω | ∀ i ∈ s, ω ∈ g T (C i)}

/-- A finite product of the condition indicators is the indicator
of this measurable event. -/
theorem together_meas (s : Finset ι) (C : ι → Condition α) :
    MeasurableSet (together T s C) := by
  simp only [together,Set.ofPred_forall]
  exact MeasurableSet.biInter s.countable_toSet fun _ _ => g_meas T _

def earlier (A : Time → MeasurableSpace Ω) (u : Time) (E : Set Ω) :=
  E = Set.univ ∨ ∃ t < u, MeasurableSet[A t] E

def Ordinary (μ : Measure Ω) (A : Time → MeasurableSpace Ω) :=
  ∀ u : Time, ∀ {ι : Type} (s : Finset ι) (C : ι → Condition α),
    (∀ i ∈ s, after (C i).2 u) → disjointWindows s C →
    ∀ H, earlier A u H → μ (H ∩ together T s C) ≤ μ H * ∏ i ∈ s, b T (C i).1

/-- Equation (7.7) implies the unconditioned single-test
bound (7.4), also at time zero. -/
theorem single_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Time → MeasurableSpace Ω} (h : Ordinary T μ A) (c : Condition α) :
    μ (g T c) ≤ b T c.1 := by
  have d := h 0 ({()} : Finset Unit) (fun _ => c)
    (fun _ _ _ _ => zero_le) (fun _ _ _ _ ne => False.elim (ne (Subsingleton.elim _ _)))
    Set.univ (Or.inl rfl)
  simpa [together] using d

end
end Gacs.Printed.Seven
