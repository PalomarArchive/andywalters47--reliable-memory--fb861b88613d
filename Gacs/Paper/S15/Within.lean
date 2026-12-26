module

public import Gacs.Paper.S15.Movement

/-! Part 15.8(a) away from a cut. The
hypotheses are exactly the two address
checks on nonparental steps and the actual
caller and wish checks on transfers. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p q : Event} {ps : List Event}

def baseAt (i : Event) := Twelve.origin i.x (atCell A i).toHead
def colonyAt (i : Event) := Twelve.colony i.x (atCell A i).toHead

def withinStep (p q : Event) :=
  routeStep A p q ∧ actualCall A p q ∧
  (tall A p q → addrAt A p = addrAt A q) ∧
  (sideways A p q → common (atCell A p) (atCell A q))

def paidSide (p q : Event) : ℕ := if slowStep A p q then 0 else 1

/-- A genuine sideways move consumes one
of the non-steep links. -/
theorem side_count (h : sideways A p q) : paidSide A p q = 1 := by
  have e : p.t = q.t := h.1.elim (fun v => v.1) (fun v => v.1.symm)
  have w : ¬slowStep A p q := by
    rintro ((v|v)|v)
    · exact v.1.2.1.ne e
    · exact (parent_link A p q v).1.ne e
    exact (germ_data A v).1.ne e
  exact ite_eq_right w

/-- A link here is stationary in raw
address, outward along the parent relation,
or a paid unit horizontal step. -/
theorem within_move (h : withinStep A p q) :
    addrAt A p = addrAt A q ∨ outwardMove A p q ∨
    (paidSide A p q = 1 ∧ |addrAt A p - addrAt A q| = 1) := by
  rcases h.1 with k|k
  · rcases k.1 with (u|u)|u
    · exact Or.inl (h.2.2.1 u)
    · exact Or.inr (Or.inl (non_germ_out A h.2.1 u))
    exact Or.inr (Or.inl (germ_out A h.2.1 u))
  refine Or.inr (Or.inr ⟨side_count A k,?_⟩)
  obtain ⟨j,_,e,_⟩ := k.2
  rcases e.2.2.1 with d|d
  · have k := d.2.1
    simp only [addrAt,k,sub_add_cancel_left,abs_neg]
    cases j <;> simp [sign]
  exact False.elim (no_both (h.2.2.2 k) d.2)

/-- The positions of all these endpoints
are measured from one originating colony,
which need not contain the positions. -/
theorem base_step (g : Grid A) (b : A.M.B = s.B) (h : withinStep A p q) :
    baseAt A p = baseAt A q := by
  rcases h.1 with k|k
  · rcases k.1 with (u|u)|u
    · exact origin_within A b g (Or.inl ⟨u,h.2.2.1 u⟩)
    · exact transfer_origin A b (Or.inl u)
    exact transfer_origin A b (Or.inr u)
  exact origin_within A b g (Or.inr ⟨k,h.2.2.2 k⟩)

/-- All the original vertices of such
a segment share that starting coordinate. -/
theorem base_chain (g : Grid A) (b : A.M.B = s.B) (h : Chain (withinStep A) p ps q)
    {i : Event} (v : vertex p ps i) : baseAt A p = baseAt A i := by
  induction h with
  | nil => rw [show i = _ by simpa [vertex] using v]
  | step e _ ih =>
    rcases List.mem_cons.mp v with t|t
    · rw [t]
    exact (base_step A g b e).trans (ih t)

end
end Gacs.Paper.Fifteen
