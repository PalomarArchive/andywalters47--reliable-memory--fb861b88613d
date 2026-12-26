module

public import Gacs.Paper.S15.Running

/-! The short-interval overlap test in
15.10 and the boundary case of 15.11.
Check the actual positions of consecutive
vertices, including simultaneous moves. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {a b : Time} {g : Time → OpenGap} {p q i : Event} {ps : List Event}

def rightOf (g : Time → OpenGap) (i : Event) := (g i.t).r ≤ i.x
def leftOf (g : Time → OpenGap) (i : Event) := i.x ≤ (g i.t).l

def skipOver (g : Time → OpenGap) (p q : Event) :=
  rowStep A p q ∧ transfers A p q ∧
    p.x = (g p.t).r ∧ q.x = (g q.t).l ∧ p.x = q.x+1

/-- All steps on this route occur
in the time order of the gap argument. -/
theorem route_order (h : Chain (routeStep A) p ps q) : p.t ≤ q.t := by
  induction h with
  | nil => exact le_rfl
  | step d _ ih =>
    rcases d with d|d
    · exact (ordered_step A (row_link A d)).trans ih
    exact (displacement A _ _ (Or.inr (Or.inl d.1))).1.trans ih

/-- Every original vertex has its
own date in the closed time interval. -/
theorem route_date (h : Chain (routeStep A) p ps q) (e : vertex p ps i) :
    i.t ∈ Set.Icc p.t q.t := by
  obtain ⟨_,_,_,l,r⟩ := at_vertex h e
  exact ⟨route_order A l,route_order A r⟩

/-- On the unit grid a nonempty
overlap allows at most one exception
to crossing through an interior vertex.
The old right endpoint must transfer
directly to the new left endpoint. -/
theorem skip_case (d : Grid A) (z : GapBand A g a b)
    (u : p.t ∈ Set.Icc a b) (v : q.t ∈ Set.Icc a b)
    (w : 0 < width A.M.B (g p.t)) (e : routeStep A p q)
    (l : rightOf g p) (r : leftOf g q) :
    skipOver A g p q := by
  unfold rightOf at l
  unfold leftOf at r
  unfold width at w
  rw [d.width] at w
  rcases e with e|e
  · obtain ⟨c,y⟩ : p.t ≤ q.t ∧ q.t ≤ p.t+3*A.M.P.upper := by
      rw [e.2.1,d.period]
      norm_num [Ten.one]
    have m := (z.meets _ u _ v y (c.trans le_self_add)).2
    have k : transfers A p q := by
      rcases e.1 with (t|t)|t
      · have := t.1.1
        omega
      · exact Or.inl t
      exact Or.inr t
    have j : |p.x-q.x| = A.M.B := k.elim
      (fun t => (parent_link A _ _ t).2.1) (fun t => (germ_data A t).2.1)
    have f := le_of_eq j
    rw [abs_le,d.width] at f
    exact ⟨e,k,by omega,by omega,by omega⟩
  have m : p.t = q.t := e.1.elim (fun x => x.1) (fun x => x.1.symm)
  rw [← m] at r
  have y := (displacement A _ _ (Or.inr (Or.inl e.1))).2
  rw [abs_le,d.width] at y
  omega

end
end Gacs.Paper.Fifteen
