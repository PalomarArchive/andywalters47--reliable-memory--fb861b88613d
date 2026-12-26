module

public import Gacs.Paper.S17.ApertureGap

/-! §17.2. Each actual connected opening has at most one outstanding joint after service. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

variable {r g : Rims j.s}

/-- A separated pair of old pieces needs beam data only at a seam
which has no paid contact already and is the sole such ungranted
edge in its own component. -/
def seams (j : Stage p d) (x : ℤ) (a : Time) (r : Rims j.s) :=
  ∀ g k, j.Surround x (purged j.A a) r g k →
    seamAt j.A x g (purged j.A a) (settledAt j.A a r) k →
    (∀ l, seamAt j.A x g (purged j.A a) (settledAt j.A a r) l → k = l) →
    k+1-g.L+(g.R-(k+1)) ≤ delta →
    ¬j.earlierBond x k (purged j.A a) (settledAt j.A a r) (j.warmEnd a r) →
    warmConflict j.A x (settledAt j.A a r + j.serviceTail r) k

/-- Occupancy follows by servicing the whole tested band, while
vacancy is needed only between the two nearest earlier members. -/
theorem Surround.filled (gap : j.Surround x (purged j.A a) r g k)
    (f : funded j.s) (safe : j.watchedRow x (purged j.A a) (j.warmEnd a r))
    (front : Crossing j.A j.issuer j.portal x r (purged j.A a) (j.warmEnd a r))
    (age : ∀ n, r.L ≤ n → n < r.R →
      Seventeen.young j.A (Seventeen.baseAt j.A x n) (purged j.A a) (j.warmEnd a r)) :
    Filled j.A x g (purged j.A a) (settledAt j.A a r) := by
  have stop : settledAt j.A a r ≤ j.warmEnd a r := le_self_add
  refine ⟨j.ground,le_self_add.trans after_rounds,gap.holes,
    fun i h => (front.placed j.fills j.writesFace (j.protocol f) after_rounds stop i h).1,
    ?_,?_,?_⟩
  · intro i _ h
    have checks := safe i (h.trans_le g.inside)
    exact ⟨checks.warm,fun y u w l b => checks.test y u w l (b.trans stop)⟩
  · exact fun i l h w p u => age i (gap.low.trans l) (h.trans_le gap.high) w p (u.trans stop)
  exact fun i h w l u => front.steady.aligned i h w l (u.trans stop)

/-- Within a two-sided tested strip the old members can split the
missing intervals arbitrarily. No connected damage hypothesis or
late-date global emptiness test is needed. -/
theorem component_contact (f : funded j.s)
    (left : 0 < r.L) (right : r.R < j.s.Q)
    (safe : j.watchedRow x (purged j.A a) (j.warmEnd a r))
    (front : Crossing j.A j.issuer j.portal x r (purged j.A a) (j.warmEnd a r))
    (age : ∀ n, r.L ≤ n → n < r.R →
      Seventeen.young j.A (Seventeen.baseAt j.A x n) (purged j.A a) (j.warmEnd a r))
    (ready : j.seams x a r) (date : t ∈ Set.Icc (j.observeAt a r) (j.warmEnd a r))
    (on : k+1 < j.s.Q) (low : r.L ≤ k+1) (high : k < r.R) :
    joint j.A x t k := by
  have current : settledAt j.A a r ≤ t := le_self_add.trans date.1
  by_cases old : j.earlierBond x k (purged j.A a) (settledAt j.A a r) (j.warmEnd a r)
  · exact old.carries f safe front.steady on current date.2
  by_cases installed : entryEdge j.A x (purged j.A a) (settledAt j.A a r) k
  · exact grant_carries f safe front.steady on installed current date.2
  obtain ⟨g,gap⟩ := surround left right (front.outside _ (show r.L-1 < j.s.Q by omega) (.inl (by omega)))
    (front.outside _ right (.inr le_rfl)) low high
  have wall := gap.filled f safe front age
  have seam : seamAt j.A x g (purged j.A a) (settledAt j.A a r) k :=
    ⟨on,gap.first,gap.last,installed⟩
  have price := (wall.bounds (j.protocol f) seam).2.2
  have beam := ready g k gap seam (fun _ => wall.unique (j.protocol f) seam) price old
  exact beam.closes (grid p.qread j.w j.n)
    (by rw [add_assoc]; exact date.1) (by rw [add_assoc]; exact date.2)
end Stage

end
end Gacs.Paper.Frontier

