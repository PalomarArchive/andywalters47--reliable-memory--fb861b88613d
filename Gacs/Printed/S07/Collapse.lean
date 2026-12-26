module

public import Gacs.Printed.S07.Stopping
public import Gacs.Printed.S07.Proposition76

/-! The printed adaptive product bound allows an event observed
in an earlier window to select dummy or killer later. Its necessary
consequence below is the obstruction reported in #4009. -/

@[expose] public section

namespace Gacs.Printed.Seven
open Gacs Gacs.Paper

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open scoped ENNReal Classical
noncomputable section

def span : Interval := ⟨1,4,by norm_num,by norm_num⟩
def firstBox := col 0 1 2
def secondBox := col 0 3 4

variable {Ω α : Type} {A : Clock Ω}

/-- The first window uses (1,2], inside the selected interval. -/
theorem first_inside (z) (h : z ∈ region firstBox) : 1 ≤ z.2 ∧ z.2 ≤ span.hi := by
  have e : 1 < z.2 ∧ z.2 ≤ 2 := by simpa [firstBox,region,col] using h.2
  exact ⟨e.1.le,e.2.trans (by norm_num [span])⟩

/-- The delayed window uses (3,4], strictly after the first ends. -/
theorem second_inside (z) (h : z ∈ region secondBox) : 3 ≤ z.2 ∧ z.2 ≤ span.hi := by
  have e : 3 < z.2 ∧ z.2 ≤ 4 := by simpa [secondBox,region,col] using h.2
  exact ⟨e.1.le,e.2⟩

/-- These two fixed rectangles are disjoint. -/
theorem two_disjoint : separated firstBox secondBox := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  have h : z.2 ≤ 2 := by simpa [firstBox,col] using hz.2.2
  exact (by norm_num : ¬(3:Time) ≤ 2) ((second_inside z hw).1.trans h)

def chooseTwo (inc : Monotone A) (a : Kind α) (E : Set Ω) (m : MeasurableSet[A 3] E) :
    Bool → Selector A span α
  | true => fixed A span 1 ⟨le_rfl,by norm_num [span]⟩ (a,firstBox) first_inside
  | false => branch inc span 3 (by norm_num [span]) E m
    (.dummy,secondBox) (.killer,secondBox) second_inside second_inside

variable [MeasurableSpace Ω] (T : Tests Ω α)

/-- If the first condition is settled by time three, the literal
(7.11) forces its probability to be at most its own probability
multiplied by its stated price. No random dates are needed. -/
theorem collapse {μ : Measure Ω} [IsProbabilityMeasure μ] (inc : Monotone A)
    (h : printed711 T μ A) (a : Kind α) (m : MeasurableSet[A 3] (g T (a,firstBox))) :
    μ (g T (a,firstBox)) ≤ b T a * μ (g T (a,firstBox)) := by
  let E := g T (a,firstBox)
  let C := chooseTwo inc a E m
  have dis (w : Ω) : disjointWindows Finset.univ (fun i => (C i).choose w) := by
    have j : ((C false).choose w).2 = secondBox := by
      by_cases hw : w ∈ E <;> simp [C,chooseTwo,branch,hw]
    intro i _ k _ ne
    cases i <;> cases k <;> try contradiction
    · rw [j]
      exact two_disjoint.symm
    · rw [j]
      exact two_disjoint
  have eq : jointEvent T Finset.univ C = E := by
    ext w
    by_cases hw : w ∈ E <;>
      simp [jointEvent,Bool.forall_bool,C,chooseTwo,branch,fixed,hw]
    · exact ⟨Set.mem_univ _,hw⟩
    · exact fun u => False.elim u
  have cost : bill T Finset.univ C = E.indicator (fun _ => b T a) := by
    funext w
    by_cases hw : w ∈ E <;>
      simp [bill,C,chooseTwo,branch,fixed,b,hw]
  have d := h span Finset.univ C dis Set.univ (Or.inl rfl)
  rw [Set.univ_inter,measure_univ,one_mul,eq,cost,lintegral_indicator_const (g_meas _ _)] at d
  exact d

/-- A possible subunit-price success thus contradicts the printed
inequality, already for a finite two-test family. -/
theorem not_printed {μ : Measure Ω} [IsProbabilityMeasure μ] (inc : Monotone A)
    (a : Kind α) (m : MeasurableSet[A 3] (g T (a,firstBox)))
    (small : b T a < 1) (pos : 0 < μ (g T (a,firstBox))) :
    ¬printed711 T μ A := by
  intro h
  have d := collapse T inc h a m
  have e := (ENNReal.div_le_iff pos.ne' (measure_ne_top _ _)).mpr d
  rw [ENNReal.div_self pos.ne' (measure_ne_top _ _)] at e
  exact small.not_ge e

end
end Gacs.Printed.Seven
