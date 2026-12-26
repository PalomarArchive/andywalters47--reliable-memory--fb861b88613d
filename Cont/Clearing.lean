module

public import Cont.Unfed

/-! **The empty body is clear of arms except those of its two neighbours.** `rooted`: an arm cell at a site y at a date had, within
one lifetime before, the end member of its root row at its own distance back. `Beside`: from date r on, the only rows with an end
member which could feed an arm in the body of x stand at x-B' and x+B'. Then one lifetime after r an arm cell in the body of x stands
on the grid of x with the address of the arm of that neighbour. With no row on one side, no arm from that side. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Ext
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {x y z : ℤ} {a N n r : ℕ} {D : Bool}

theorem Site.first (S : Site j x a N) (nN : n ≤ N) : Site j x a n :=
  ⟨S.fund,S.warm,fun y hy v lo hi => S.tests y hy v lo (hi.trans (date_le.mpr nN))⟩

/-- The base of the root row of an arm cell at y at distance m. -/
def rootBase (j : Stage p d) (y : ℤ) (D : Bool) (m : ℤ) : ℤ := back j y D m-endAddr j.s D*(j.s.B:ℤ)

/-- The end member of the root row is a claim of the row with that base. -/
theorem rootAt_claim {m : ℤ} (h : rootAt j (back j y D m) D a n) :
    claim j (rootBase j y D m) (endAddr j.s D) (date a n) := by
  have e : pt j (rootBase j y D m) (endAddr j.s D) = spot j (back j y D m) D ((0:ℕ):ℤ) := by
    unfold rootBase spot pt
    push_cast
    ring
  unfold rootAt at h
  rw [← e] at h
  exact h

/-- From date r on the rows with an end member less than two bodies from x stand at the two neighbours only; `left`, `right` say
whether a row is allowed there. -/
def Beside (j : Stage p d) (x : ℤ) (left right : Prop) (a r N : ℕ) : Prop :=
  ∀ z D i, r ≤ i → i ≤ N → x-2*(j.s.Q:ℤ)*j.s.B < z → z < x+2*(j.s.Q:ℤ)*j.s.B → claim j z (endAddr j.s D) (date a i) →
    (D = true → z < x) → (D = false → x < z) → (z = x-(j.s.Q:ℤ)*j.s.B ∧ left) ∨ (z = x+(j.s.Q:ℤ)*j.s.B ∧ right)

end
end Gacs.Paper.SteadyBirth.Ext
