module

public import Gacs.Paper.S15.Sweep

/-! Lemma 15.3. Advance the earlier of the two
next dates. Ties and strings of moves on a single
date need no interpolation or deletion of vertices. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {B : ℕ} {H : Spacing B} {p x u y : Event}
  {ps us : List Event}

/-- Sweep two chains whose first intervals overlap
and whose terminal dates agree. A reversal of order,
including equality, forces an original vertex of one
chain onto a closed interval of the other. -/
theorem sweep (h : Chain (along H) p ps x) (g : Chain (along H) u us y)
    (a : H.here x.x x.t) (b : H.here y.x y.t)
    (l : p.t ≤ closes u us) (r : u.t ≤ closes p ps)
    (m : p.x ≤ u.x) (t : x.t = y.t) (e : y.x ≤ x.x) :
    meeting p ps u us := by
  suffices k : ∀ n : ℕ, ps.length+us.length ≤ n → meeting p ps u us from k _ le_rfl
  intro n
  induction n generalizing p u ps us with
  | zero =>
    intro z
    have v : ps = [] := List.length_eq_zero_iff.mp (by omega)
    have w : us = [] := List.length_eq_zero_iff.mp (by omega)
    subst ps us
    cases h; cases g
    exact touching t.le r (le_antisymm m e)
  | succ n ih =>
    intro z
    rcases lt_or_eq_of_le m with d|d
    · cases h with
      | nil =>
        cases g with
        | nil => exact False.elim (d.not_ge e)
        | @step u v y us k g =>
          have o : v.t ≤ closes _ [] := (ends_by (.step k g)).trans t.ge
          have m' := next_right (.nil _) a k l o d
          rw [meeting_comm]
          apply before
          rw [meeting_comm]
          exact ih (.nil _) g (l.trans (head_le g)) o m' (by simp_all)
      | @step p q x ps j h =>
        by_cases d' : q.t ≤ closes u us
        · have m' := next_left j g b r d' d
          apply before
          apply ih h g d' (r.trans (head_le h)) m'
          simp only [List.length_cons] at z
          omega
        cases g with
        | nil =>
          have v : q.t ≤ y.t := (ends_by (.step j h)).trans t.le
          exact False.elim (d' v)
        | @step u v y us k g =>
          have o : v.t ≤ q.t := le_of_not_ge d'
          have m' := next_right (.step j h) a k l o d
          rw [meeting_comm]
          apply before
          rw [meeting_comm]
          apply ih (.step j h) g (l.trans (head_le g)) o m'
          simp only [List.length_cons] at z ⊢
          omega
    rcases le_total p.t u.t with f|f
    · exact touching f r d
    rw [meeting_comm]
    exact touching f l d.symm

/-- With common starting and ending dates
and the occupancy condition, the order reversal
of 15.3 suffices. -/
theorem crossing (h : Chain (along H) p ps x) (g : Chain (along H) u us y)
    (a : H.here x.x x.t) (b : H.here y.x y.t)
    (l : p.t = u.t) (r : x.t = y.t) (m : p.x ≤ u.x) (e : y.x ≤ x.x) :
    meeting p ps u us :=
  sweep h g a b (l.le.trans (head_le g)) (l.ge.trans (head_le h)) m r e

end
end Gacs.Paper.Fifteen
