module

public import Gacs.Paper.S15.Paths

/-! The geometric part of 15.3. A site occupied by
a segment through a date must be separated by B
from every other occupied site on that date. This
will use left limits for the instantaneous links. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

structure Spacing (B : ℕ) where
  here : ℤ → Time → Prop
  apart : ∀ {x y t}, here x t → here y t → x < y → x+B ≤ y

variable {B : ℕ} (H : Spacing B)

def along (p q : Event) :=
  flow p q B ∧ ∀ t ∈ Set.Icc p.t q.t, H.here p.x t

def closes (p : Event) (ps : List Event) := (ps.headD p).t

variable {H} {p r u q : Event} {ps qs : List Event} {t : Time}

/-- The first interval is never backwards. -/
theorem head_le (h : Chain (along H) p ps q) : p.t ≤ closes p ps := by
  cases h with
  | nil => exact le_rfl
  | step a _ => exact a.1.1

/-- Every head interval ends no later than
the terminal time of the chain. -/
theorem ends_by (h : Chain (along H) p ps q) : closes p ps ≤ q.t := by
  induction h with
  | nil => exact le_rfl
  | step _ g ih => exact (head_le g).trans ih

/-- The left endpoint's site occurs throughout
the closed first interval. The terminal point
supplies the singleton case. -/
theorem covers_head (h : Chain (along H) p ps q) (a : H.here q.x q.t)
    (l : p.t ≤ t) (d : t ≤ closes p ps) : H.here p.x t := by
  cases h with
  | nil =>
    have e := le_antisymm l d
    exact e ▸ a
  | step b _ => exact b.2 t ⟨l,d⟩

/-- Equal positions at overlapping head
intervals give a meeting at an original vertex,
namely whichever starting date is later. -/
theorem touching (l : p.t ≤ u.t) (a : u.t ≤ closes p ps)
    (f : p.x = u.x) : meeting p ps u qs := by
  refine ⟨u,Or.inr ⟨List.mem_cons_self,?_⟩⟩
  cases ps with
  | nil =>
    have b : u.t = p.t := le_antisymm a l
    change u = p
    cases p; cases u; simp_all
  | cons => exact Or.inl ⟨f.symm,l,a⟩

/-- A forward step from the left at or before
the right path's next date cannot overtake the
current point on the right. -/
theorem next_left {v : Event} (h : along H p r) (g : Chain (along H) u qs v)
    (a : H.here v.x v.t) (e : u.t ≤ r.t) (b : r.t ≤ closes u qs)
    (z : p.x < u.x) : r.x ≤ u.x := by
  have k := H.apart (h.2 _ ⟨h.1.1,le_rfl⟩) (covers_head g a e b) z
  have m := abs_le.mp h.1.2
  omega

/-- The symmetric restriction for a forward
step of the right path. -/
theorem next_right (h : Chain (along H) p ps q) (a : H.here q.x q.t)
    (g : along H u r) (e : p.t ≤ r.t) (b : r.t ≤ closes p ps)
    (z : p.x < u.x) : p.x ≤ r.x := by
  have k := H.apart (covers_head h a e b) (g.2 _ ⟨g.1.1,le_rfl⟩) z
  have m := abs_le.mp g.1.2
  omega

end
end Gacs.Paper.Fifteen
