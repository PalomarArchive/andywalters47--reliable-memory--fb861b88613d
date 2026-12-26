module

public import Gacs.Printed.S07.FirstBudget

/-! §7.1, Example 7.5 and Proposition 7.6. Dates in the first
interpretation are the actual positive integer updates of the PCA. -/

@[expose] public section

namespace Gacs.Printed.Seven
open Gacs Gacs.Paper

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open scoped ENNReal Classical
noncomputable section

def column (V : Rectangle) :=
  V.right = V.left + 1 ∧ ∃ l r : ℕ, l ≤ r ∧ V.low = l ∧ V.high = r

def singleStep (V : Rectangle) :=
  V.right = V.left + 1 ∧ ∃ n : ℕ, V.low = n ∧ V.high = (n : Time) + 1

def col (x : ℤ) (l r : ℕ) : Rectangle := ⟨x,x+1,l,r⟩

/-- A grid-aligned column of nonnegative duration has the prescribed
shape. The two dates are measured in units of one work period. -/
theorem grid_column {l r : ℕ} (x : ℤ) (h : l ≤ r) : column (col x l r) :=
  ⟨rfl,l,r,h,rfl,rfl⟩

/-- Within such a column, exactly the updates with input dates
from l through r−1 are tested. -/
theorem inside_col (x : ℤ) (l r n : ℕ) : inside (col x l r) n ↔ l ≤ n ∧ n < r := by
  simp only [inside,region,col,Set.mem_prod,Set.mem_Ico,Set.mem_Ioc]
  have l1 : (l:Time) < n+1 ↔ l ≤ n := by
    rw [← Nat.cast_succ,Nat.cast_lt]
    omega
  have r1 : (n:Time)+1 ≤ r ↔ n < r := by
    rw [← Nat.cast_succ,Nat.cast_le]
    omega
  simp [l1,r1]

variable {q : ℕ} (P : Table q)

def gridTests : Tests (Paths q) (Choice P) where
  bound C := ceiling P C.toQuestion
  unit C := ceiling_le _ _
  event C V := if column V then firstHit C.toQuestion V else ∅
  meas C V := by split; exact first_meas _ _; exact MeasurableSet.empty
  empty C V h := by
    split
    · exact Set.eq_empty_of_forall_notMem fun w hw => by
        obtain ⟨j,s⟩ := hw
        have t : (V.left,(j:Time)+1) ∈ region V := s.2.1.1
        rw [h] at t
        contradiction
    · rfl

/-- In an allowed rectangle, the event of Example 7.5 requires the
first eligible letter, with its own previous triple, to belong to the
designated subset. No earlier eligible response is permitted. -/
theorem example75 (C : Choice P) (x : ℤ) {l r : ℕ} (h : l ≤ r) (w : Paths q) :
    w ∈ (gridTests P).event C (col x l r) ↔
      ∃ n, (∀ j < n, ¬((l ≤ j ∧ j < r) ∧
        w (j+1) x ∈ C.eligible (localRow line w j x))) ∧
      (l ≤ n ∧ n < r) ∧ w (n+1) x ∈ C.eligible (localRow line w n x) ∧
        w (n+1) x ∈ C.desired (localRow line w n x) := by
  simp only [gridTests,ite_eq_left (grid_column x h),firstHit,Set.mem_ofPred_eq,
    successful,waiting,asked,inside_col,enters,and_assoc]
  rfl

/-- Every test in Example 7.5 is paid on its own rectangle, including
all combinations for which the event is defined to be empty. -/
theorem grid_paid : paid P (gridTests P) := by
  intro C V
  by_cases h : column V
  · simp only [gridTests,ite_eq_left h]
    exact first_ceiling _ _
  · simp only [gridTests,ite_eq_right h]
    exact impossible _ _ _

/-- Proposition 7.6 for the synchronous infinite-line PCA with
unit period and lattice spacing, canonical filtration, arbitrary
initial distribution and tests at actual update dates. -/
theorem proposition76 {μ : Measure (Paths q)} [IsProbabilityMeasure μ]
    (r : PCA P (canonical μ) (natural ℤ q)) :
    Ordinary (gridTests P) μ (natural ℤ q).know :=
  ordinary r (grid_paid P)

end
end Gacs.Printed.Seven
