module

public import Gacs.Paper.S17.RidgeFrost

/-! §17.2. Real status on the two columns before a first meeting. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
variable {r : Bool} {y : ℤ} {u : Time} {n : ℕ}

/-- On opening the seam the old lip is marked and any pending
read saw a dark port. The newborn has a full March count and
no earlier read can remain in flight. -/
structure OpeningClock (j : Stage p d) (x : ℤ) (r : Bool) (a b : Time) : Prop where
  warm : (j.markAt x a).frozen.val ≠ 0 ∨ 3 < (j.countAt x a).val
  blind : ∀ t ∈ Set.Ioc a b, ∀ u, PhysicalRead j.A x u t → u < a →
    ¬seenLetter j.M.L (j.A.h (near j.A x r) u)

/-- If the two clocks have never met then every observed row has
one of the two initial protections. A fresh update is always marked. -/
theorem still_open (g : PairGrid j.A.h x y a b)
    (pos : near j.A x r = y) (left : MemberRun j.A x a b) (right : MemberRun j.A y a b)
    (frame : ∀ n ≤ g.n, Matched (j.markAt x (g.date n)).toCell (j.markAt y (g.date n)).toCell r)
    (start : OpeningClock j x r a b) (stop : n ≤ g.n)
    (gap : ∀ i, i ≤ n → ¬siblings (j.markAt x (g.date i)).toCell (j.markAt y (g.date i)).toCell r) :
    (j.markAt x (g.date n)).frozen.val ≠ 0 ∨ 3 < (j.countAt x (g.date n)).val := by
  induction n with
  | zero => rw [g.first]; exact start.warm
  | succ k ih =>
    have l : k < g.n := stop
    by_cases z : j.A.h x (g.date (k+1)) = j.A.h x (g.date k)
    · unfold markAt countAt
      rw [z]
      exact ih l.le (fun i t => gap _ (Nat.le_succ_of_le t))
    left
    obtain ⟨v,e,eq⟩ := PairGrid.active (A:=j.A) g left l z
    have step := g.strict _ _ (Nat.lt_succ_self _) l
    have time : g.date (k+1) ∈ Set.Ioc a b :=
      ⟨(g.point l.le).1.trans_lt step,(g.point stop).2.1⟩
    have live := left.live _ ⟨time.1.le,time.2⟩
    rcases lt_or_ge v a with early|old
    · have new : (j.A.F (j.A.h x (g.date (k+1)))).kind.live := by
        rw [show (j.A.F (j.A.h x (g.date (k+1)))).kind = .member from live]
        trivial
      have same : Matched (j.A.F (atTime j.A.h v x)).toCell
          (j.markAt y (g.date k)).toCell r := by
        change Matched (j.A.F (j.A.h x v)).toCell _ _
        rw [eq]
        exact frame _ l.le
      exact (marked_donor j.memberUpdates e.called same.this.1 new (not_end same)
        (start.blind _ time v e early)).1
    obtain ⟨i,c,_,_,_,held,seen⟩ := PairGrid.row_of_read (A:=j.A) g left right
      ((limits j.s).2.2.2.2) l e
    rw [max_eq_right old] at seen
    refine Seam.marked (r:=r) j.memberUpdates e live ?_ ?_
    · rw [pos,←seen,←held i le_rfl c]
      exact frame _ (c.trans l.le)
    rw [pos,←seen,←held i le_rfl c]
    exact gap i (by omega)

end Stage

end
end Gacs.Paper.Frontier
