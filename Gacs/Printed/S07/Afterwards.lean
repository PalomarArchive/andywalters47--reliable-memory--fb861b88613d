module

public import Gacs.Printed.S07.Bailout

/-! A complete (7.13) expansion with a wrong upper price.
It separates the hypothesis of Theorem 7.2 from the weaker
ordinary trajectory property of Proposition 7.6. -/

@[expose] public section

namespace Gacs.Printed.Seven
open Gacs Gacs.Paper

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open scoped ENNReal Classical
noncomputable section

/-- Every history passes one of the alternatives, namely the
one for its actual predecessor triple and written letter. -/
theorem catches_all (w : Paths 2) : w ∈ detected (exactTests four) bailout := by
  refine ⟨observed w,?_⟩
  intro j
  fin_cases j
  · change w ∈ g (exactTests four) (label (observed w),firstBox)
    rw [alternative_eq]
    exact rfl
  · change w ∈ g (exactTests four) ((selector (observed w) false).choose w)
    simp [selector,chooseTwo,branch,g]

/-- Only the realized alternative is charged. Its price is
1/4 and every other alternative has selected the killer. -/
theorem charge_quarter (w : Paths 2) :
    realized (exactTests four) bailout w = ENNReal.ofReal (1/4) := by
  have h (i : Index) :
      (∏ j : Fin 2, b (exactTests four) ((lookup i (decide (j = 0))).select.choose w).1) =
        if observed w = i then ENNReal.ofReal (1/4) else 0 := by
    rw [Fin.prod_univ_two]
    by_cases e : observed w = i <;>
      simp [lookup,selector,chooseTwo,fixed,branch,b,exactTests,label,four_entry,e]
  change (∑ i : Index, ∏ j : Fin 2,
    b (exactTests four) ((lookup i (decide (j = 0))).select.choose w).1) = _
  simp [h]

def underpriced : Tests (Paths 2) Unit where
  bound _ := ENNReal.ofReal (1/4)
  unit _ := ENNReal.ofReal_le_one.mpr (by norm_num)
  event _ V := if V = parent then Set.univ else ∅
  meas _ _ := by split <;> simp
  empty _ V h := by
    split
    · subst V
      have e : ((0:ℤ),(1:Time)) ∈ region parent := by norm_num [region,parent,col]
      rw [h] at e
      contradiction
    · rfl

variable {Ω : Type}

def omitAll (A : Clock Ω) (V : Rectangle) (α : Type) : Expansion A V α where
  n := 0
  k _ := 0
  term i := Fin.elim0 i
  disjoint i := Fin.elim0 i

def always (A : Clock Ω) (V : Rectangle) (α : Type) : Expansion A V α where
  n := 1
  k _ := 0
  term _ i := Fin.elim0 i
  disjoint _ _ i := Fin.elim0 i

variable {α : Type} [MeasurableSpace Ω] {A : Clock Ω}

/-- An empty event needs no alternatives. -/
theorem omit_valid (T : Tests Ω α) (μ : Measure Ω) (V : Rectangle) (d : ℝ≥0∞) :
    printed713 T (omitAll A V α) μ ∅ d := by
  exact ⟨Filter.Eventually.of_forall fun _ h => False.elim h,
    Filter.Eventually.of_forall fun w => by
      change (∑ i : Fin 0, ∏ j : Fin 0, b T (((omitAll A V α).term i j).select.choose w).1) ≤ d
      simp⟩

/-- A unit bound permits one alternative with no factors. -/
theorem always_valid (T : Tests Ω α) (μ : Measure Ω) (V : Rectangle) (D : Set Ω) :
    printed713 T (always A V α) μ D 1 := by
  refine ⟨Filter.Eventually.of_forall fun w _ => ⟨(0 : Fin 1),?_⟩,
    Filter.Eventually.of_forall fun w => by
      change (∑ i : Fin 1, ∏ j : Fin 0, b T (((always A V α).term i j).select.choose w).1) ≤ 1
      simp⟩
  intro i
  exact Fin.elim0 i

/-- All the finite tests of this upper family satisfy both
displayed clauses of (7.13), in fact on every path. -/
theorem all_expansions (μ : Measure (Paths 2)) :
    printedCanonical (exactTests four) μ (natural ℤ 2).know underpriced := by
  intro a V
  cases a with
  | killer => exact ⟨_,omit_valid _ _ V _⟩
  | dummy => exact ⟨_,always_valid _ _ V _⟩
  | test i =>
    by_cases e : V = parent
    · subst V
      exact ⟨bailout,Filter.Eventually.of_forall fun w _ => catches_all w,
        Filter.Eventually.of_forall fun w => (charge_quarter w).le⟩
    · simp only [g,underpriced,ite_eq_right e]
      exact ⟨_,omit_valid _ _ V _⟩

/-- A positive ordinary PCA and a finite expansion satisfying the
two inequalities in (7.13) can give an upper test that fails even
(7.4). This does not assume the false adaptive inequality. -/
theorem ordinary_insufficient :
    ∃ μ : Measure (Paths 2), Runs line four (fun _ => false) μ ∧
      Ordinary (exactTests four) μ (natural ℤ 2).know ∧
      printedCanonical (exactTests four) μ (natural ℤ 2).know underpriced ∧
      ¬Ordinary underpriced μ (natural ℤ 2).know := by
  obtain ⟨μ,run⟩ := Strong.runs_exists line four (fun _ => false)
  let _ : IsProbabilityMeasure μ := run.1
  refine ⟨μ,run,example73 four (pca_iff.mp run).2,all_expansions μ,?_⟩
  intro upper
  have h := single_bound underpriced upper (.test (),parent)
  norm_num [underpriced,g,b,ENNReal.ofReal_lt_one] at h

end
end Gacs.Printed.Seven
