module

public import Gacs.Paper.Gap15.FreshRead

/-! G → 15.16. Turn a single physical damage-free rectangle into the tests needed at the moving edge and on the whole swept strip. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {x l r : ℤ} {n i j : ℕ} {a t u v : Time}

/-- Raw absence of damage on the integer sites used by all
wide §10 tests for [l,r]. The extra five periods behind
include the previous view. The three ahead pay for the end
of a test window. Both are explicit margins for 15.17. -/
def clearArea (A : Scene s S D) (l r : ℤ) (a t : Time) :=
  ∀ y z, 10*l-31*A.M.B ≤ 10*y → 10*y < 10*r+41*A.M.B →
    a < z+5*A.M.P.upper → z ≤ t+3*A.M.P.upper → A.h y z ∉ A.M.L.bad

namespace clearArea
variable (c : clearArea A l r a t)
include c

/-- Recover a wide §10 guard anywhere in the strip,
including the full preceding observation period. -/
theorem guard (h : x ∈ Set.Icc l r)
    (d : a < v+A.M.P.upper) (e : v ≤ t) :
    Fourteen.guard A.M A.h x v true := by
  apply Fourteen.cover
  rintro z m y ⟨i,k,b⟩
  have q := Ten.in_I.mp k
  simp only [ite_true] at q
  apply c i z (by have := h.1; omega) (by have := h.2; omega) _ (y.trans (add_le_add_left e _)) b
  exact (d.trans (add_lt_add_left m _)).trans_eq (by ring)

/-- A strip beginning at least two periods after startup
does not invoke the special initial birth exception. -/
theorem testedAt (ready : 2*A.M.P.upper ≤ a) (h : x ∈ Set.Icc l r)
    (d : a < v+A.M.P.upper) (e : v ≤ t) :
    tested A ⟨x,v⟩ ∧ Fourteen.guard A.M A.h x v true := by
  have b := c.guard h d e
  have late : A.M.P.upper < v := by
    rw [two_mul] at ready
    exact lt_of_add_lt_add_right (ready.trans_lt d)
  exact ⟨⟨fun _ g => (late.not_ge g).elim,fun _ => b⟩,b⟩

/-- The sender of every matched activation in the strip
has the complete observation window, not just a clean final row. -/
theorem viewAt (ready : 2*A.M.P.upper ≤ a) (h : x ∈ Set.Icc l r)
    (e : u ∈ Set.Icc a t) : viewed A x u :=
  fun _ k m => c.testedAt ready h (e.1.trans_lt m) (k.trans e.2)

end clearArea

end
end Gacs.Paper.Gap15
