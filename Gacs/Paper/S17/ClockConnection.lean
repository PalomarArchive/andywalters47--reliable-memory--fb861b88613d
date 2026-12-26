module

public import Gacs.Paper.S17.ClockColumn

/-! 17.2 → edgeRead and grantRead. Derive both active writer histories from the actual control calls on a pair and the initial attachment. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}
namespace Stage
variable (j : Stage p d) {x : ℤ} {r : Bool} {n : ℕ} {a u b t : Time}

open Seventeen (baseAt row)

/-- The physical member fields used by the opening link check. -/
abbrev occupant (x : ℤ) (u : Time) := (j.A.F (j.h x u)).toCell

/-- On the opening date genuine siblings have consecutive
ordinary member addresses, including when the ages straddle
the cyclic boundary. -/
theorem open_match {y : ℤ} (l : member j.A x a) (m : member j.A y a)
    (contact : siblings (j.occupant x a) (j.occupant y a) r) :
    Matched (j.markAt x a).toCell (j.markAt y a).toCell r := by
  have X := j.registered l
  have Y := j.registered m
  refine ⟨X,Y,?_,(Thirteen.link_facts _ _ r contact).2.1⟩
  rcases contact.2.2.1 with same|split
  · exact same.2.1
  have e := split.1
  change (j.markAt y a).addr.val % (j.s.Q:ℤ) =
    (j.markAt x a).addr.val % (j.s.Q:ℤ) + sign r at e
  rwa [Int.emod_eq_of_lt X.2.1 X.2.2,Int.emod_eq_of_lt Y.2.1 Y.2.2] at e

/-- Address and color coherence on the actual grid follow from
continued membership across the physical Finish. No
assumption is made here about the intervening age difference. -/
theorem matches_at {y : ℤ} (g : PairGrid j.A.h x y a b)
    (fund : Gap15.funded j.s)
    (left : MemberRun j.A x a b) (right : MemberRun j.A y a b)
    (lx : j.retainedBit x a b) (ly : j.retainedBit y a b)
    (contact : siblings (j.occupant x a) (j.occupant y a) r)
    (h : n ≤ g.n) :
    Matched (j.markAt x (g.date n)).toCell (j.markAt y (g.date n)).toCell r := by
  have old := j.open_match (left.live _ ⟨le_rfl,left.first⟩)
    (right.live _ ⟨le_rfl,right.first⟩) contact
  have f := g.point h
  refine ⟨j.registered (left.live _ ⟨f.1,f.2.1⟩),j.registered (right.live _ ⟨f.1,f.2.1⟩),?_,?_⟩
  · rw [j.stored fund left f.1 f.2.1,j.stored fund right f.1 f.2.1]
    exact old.next
  exact (j.earlier_bit g left lx h).trans (old.fit.trans (j.earlier_bit g.swap right ly h).symm)

/-- The writer obligation of 17.2, on a real retained pair.
The two columns need not share a clock or see the same read
date. The only additional clock hypotheses are
outstanding opening calls. -/
theorem clocks {o : ℤ} {i : ℕ} (fund : Gap15.funded j.s)
    (left : MemberRun j.A (Seventeen.baseAt j.A o i) a b)
    (right : MemberRun j.A (Seventeen.baseAt j.A o (i+1)) a b)
    (first : joint j.A o a i)
    (ox : j.outstanding (Seventeen.baseAt j.A o i) true a b)
    (oy : j.outstanding (Seventeen.baseAt j.A o (i+1)) false a b) :
    edgeLog j.A j.pulse o a b i := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite
    (Seventeen.baseAt j.A o i) (Seventeen.baseAt j.A o (i+1)) left.first
  exact from_columns g.first g.last g.increasing
    (j.checked_at g (forward_site _ _ _) fund left right ox j.retained first.2.2.2.1)
    (j.checked_at g.swap (prior_site _ _ _) fund right left oy j.retained (Eq.symm first.2.2.2.1))
    (fun _ h => j.matches_at g fund left right j.retained j.retained first h) first

end Stage
end
end Gacs.Paper.Frontier
