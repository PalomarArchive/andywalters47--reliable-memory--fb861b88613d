module

public import Gacs.Printed.S07.RealScan

/-! The real scan only narrows the event. Hence the same
multiplicative bound also covers the literal reading of 7.5. -/

@[expose] public section

namespace Gacs.Printed.Seven
open Gacs Gacs.Paper

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open scoped ENNReal Classical
noncomputable section

variable {q : ℕ} (P : Table q)

/-- Eligibility at a real time in an integer-held history is measurable. -/
theorem scan_meas (K : SubsetMap q) (x : ℤ) (t : Time) :
    MeasurableSet {w | scan K x w t} :=
  measurableSet_setOfPred.mpr ((measurable_of_finite
    (fun p : Triple q × Word q => p.2 ∈ K p.1)).comp
      ((Strong.read_local line ⌊t-1⌋₊ x).prodMk (Strong.read_point ⌊t⌋₊ x)))

def literalTests : Tests (Paths q) (Choice P) where
  bound := (gridTests P).bound
  unit := (gridTests P).unit
  event C V := (gridTests P).event C V ∩ {w | ¬scan C.eligible V.left w V.low}
  meas C V := ((gridTests P).meas C V).inter (scan_meas _ _ _).compl
  empty C V h := by rw [(gridTests P).empty _ _ h,Set.empty_inter]

/-- The literal condition type agrees exactly with scanning every
real time in the column, with the left endpoint excluded. -/
theorem literal_example75 (C : Choice P) (x : ℤ) {l r : ℕ} (h : l ≤ r) (w : Paths q) :
    w ∈ (literalTests P).event C (col x l r) ↔ realFirst C.toQuestion x w l r := by
  rw [real_iff]
  simp only [literalTests,gridTests,ite_eq_left (grid_column x h),guarded]

/-- Proposition 7.6 holds also under the literal real-time scan of
the held discrete path. No switch at a left endpoint is counted. -/
theorem proposition76_literal {μ : Measure (Paths q)} [IsProbabilityMeasure μ]
    (r : PCA P (canonical μ) (natural ℤ q)) :
    Ordinary (literalTests P) μ (natural ℤ q).know := by
  apply ordinary r
  intro C V
  exact monotone (grid_paid P C V) (Set.Subset.refl _) (fun _ h => h.1) le_rfl

end
end Gacs.Printed.Seven
