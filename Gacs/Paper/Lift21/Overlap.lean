module

public import Gacs.Paper.S14.Record

/-! D → Pursuit.forward. The timing claim in 21.11 for comparable opponents, allowing unequal sizes as well as unequal periods. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

/-- Dates of retained choices of the two centers at a contested edge.
A is a common lower bound on the time between successive choices.
The first later decision may lag the first earlier one by 2.4 A. -/
structure ContestClock (A : Time) where
  early : ℕ → Time
  late : Time
  last : Time
  pos : 0 < A
  first : early 0 ≤ late
  lag : 5 * late ≤ 5 * early 0 + 12 * A
  spacing : ∀ i < 3, early i + A ≤ early (i+1)
  other : late + A ≤ last

/-- The common window is measured after losing up to 24 percent
of A at each end of both stages to computation and signal travel. -/
def interiorDate (A a b t : Time) : Prop :=
  a + 6*A/25 ≤ t ∧ t + 6*A/25 < b

variable {A : Time} (v : ContestClock A)

namespace ContestClock

/-- The first three dates on the earlier side and the first on
the later side suffice. Some earlier stage starts no later than
half an A after the later start and ends at least that late. -/
theorem bracket : ∃ i : ℕ, i < 3 ∧ v.early i ≤ v.late + A/2 ∧
    v.late + A/2 ≤ v.early (i+1) := by
  have h : v.late + A/2 ≤ v.early 3 := by
    have u := v.lag
    have a : v.early 0 + A ≤ v.early 1 := v.spacing 0 (by decide)
    have b : v.early 1 + A ≤ v.early 2 := v.spacing 1 (by decide)
    have c : v.early 2 + A ≤ v.early 3 := v.spacing 2 (by decide)
    have z := v.pos
    rify at *
    linarith
  rcases le_total (v.late+A/2) (v.early 1) with e|e
  · exact ⟨0,by decide,v.first.trans le_self_add,e⟩
  rcases le_total (v.late+A/2) (v.early 2) with d|d
  · exact ⟨1,by decide,e,d⟩
  exact ⟨2,by decide,d,h⟩

/-- Both actual growth windows contain an entire closed interval
of length A/64. No knowledge of which earlier choice will be useful
is required when requesting the four observations. -/
theorem overlap :
    ∃ i : ℕ, i < 3 ∧ ∃ t : Time, ∀ z ∈ Set.Icc t (t+A/64),
      interiorDate A (v.early i) (v.early (i+1)) z ∧
      interiorDate A v.late v.last z := by
  obtain ⟨i,h,l,r⟩ := v.bracket
  let a := max (v.early i) v.late
  have k : a+A/2 ≤ v.early (i+1) := by
    rcases le_total (v.early i) v.late with q|q
    · simpa only [a,max_eq_right q] using r
    · have d := v.spacing i h
      have p := v.pos
      rw [show a = _ from max_eq_left q]
      rify at d p ⊢
      linarith
  have g : a ≤ v.late+A/2 := max_le l le_self_add
  have m : a+A/2 ≤ v.last := by
    have q := v.other
    rify at g q ⊢
    linarith
  refine ⟨i,h,a+6*A/25,?_⟩
  rintro z ⟨e,d⟩
  have u : z+6*A/25 < a+A/2 := by
    have p := v.pos
    rify at p d ⊢
    linarith
  exact ⟨⟨(add_le_add_left (le_max_left _ _) _).trans e,u.trans_le k⟩,
    ⟨(add_le_add_left (le_max_right _ _) _).trans e,u.trans_le m⟩⟩

end ContestClock

end
end Gacs.Paper.Lift21
