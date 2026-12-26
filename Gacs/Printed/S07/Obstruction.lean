module

public import Gacs.Printed.S07.Masses

/-! A strictly positive, synchronous, nearest-neighbor PCA on the
infinite line satisfies (7.7) but violates (7.11). This concerns
the two trajectory definitions, not the memory claims. -/

@[expose] public section

namespace Gacs.Printed.Seven
open Gacs Gacs.Paper

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open scoped ENNReal Classical
noncomputable section

variable {μ : Measure (Paths 2)} [IsProbabilityMeasure μ]

/-- The first event can be inspected at time three under either
interpretation of the scan. -/
theorem before_three :
    MeasurableSet[(natural ℤ 2).know 3] marked ∧
    MeasurableSet[(natural ℤ 2).know 3] (marked ∩ earlyᶜ) := by
  have a : Past 2 marked := occur_known singleFlip.desired 1
  have d : Past 1 early := occur_known singleFlip.eligible 0
  have x : MeasurableSet[(natural ℤ 2).know 3] marked :=
    (natural ℤ 2).increasing (by norm_num : (↑(2:ℕ) : Time) ≤ 3) _ ((past_iff 2 _).mpr a)
  have y : MeasurableSet[(natural ℤ 2).know 3] early :=
    (natural ℤ 2).increasing (by norm_num : (↑(1:ℕ) : Time) ≤ 3) _ ((past_iff 1 _).mpr d)
  exact ⟨x,x.inter y.compl⟩

/-- On the synchronous update reading (7.11) would require 1/4
to be at most 1/8 for this table, which is false. -/
theorem grid_fails (run : PCA four (canonical μ) (natural ℤ 2)) :
    ¬printed711 (gridTests four) μ (natural ℤ 2).know := by
  apply not_printed _ (natural ℤ 2).increasing picked
  · rw [grid_marked]
    exact before_three.1
  · change ceiling four singleFlip.toQuestion < 1
    rw [half_price,ENNReal.ofReal_lt_one]
    norm_num
  · rw [grid_marked,marked_mass run,ENNReal.ofReal_pos]
    norm_num

/-- On the literal real-time reading (7.11) would instead require
1/8 to be at most 1/16. This fails as well. -/
theorem real_fails (run : PCA four (canonical μ) (natural ℤ 2)) :
    ¬printed711 (literalTests four) μ (natural ℤ 2).know := by
  apply not_printed _ (natural ℤ 2).increasing picked
  · rw [literal_marked]
    exact before_three.2
  · change ceiling four singleFlip.toQuestion < 1
    rw [half_price,ENNReal.ofReal_lt_one]
    norm_num
  · rw [literal_marked,guarded_mass run,ENNReal.ofReal_pos]
    norm_num

/-- Explicit counterexample to the discrete universal assertion
in Propositions 7.11 and 7.12. One strictly positive PCA from the
all-zero configuration satisfies Proposition 7.6 under both readings
but violates even the two-selector subcase of the adaptive inequality. -/
theorem obstruction :
    Strong.Positive four ∧
    ∃ μ : Measure (Paths 2), Runs line four (fun _ => false) μ ∧
      Ordinary (gridTests four) μ (natural ℤ 2).know ∧
      Ordinary (literalTests four) μ (natural ℤ 2).know ∧
      ¬printed711 (gridTests four) μ (natural ℤ 2).know ∧
      ¬printed711 (literalTests four) μ (natural ℤ 2).know := by
  obtain ⟨μ,run⟩ := Strong.runs_exists line four (fun _ => false)
  let _ : IsProbabilityMeasure μ := run.1
  have p := (pca_iff.mp run).2
  exact ⟨Strong.uniform_positive 2,μ,run,proposition76 four p,
    proposition76_literal four p,grid_fails p,real_fails p⟩

end
end Gacs.Printed.Seven
