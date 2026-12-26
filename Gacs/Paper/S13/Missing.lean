module

public import Gacs.Paper.S13.Propagation

/-! Geometric content of Lemma 13.14(b). Rounding
a two-sided deficit gives half of it at a fixed end.
The dynamic assertion with the full deficit is separate. -/

@[expose] public section

namespace Gacs.Paper.Thirteen

open MeasureTheory Twelve
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {c : ℕ → Cell s} {n m d : ℕ} {j : Bool}

/-- A width shortage d for n+1 sites leaves at least
one of the two distances to a designated member short
by the ceiling of d/2, for its fixed address residue. -/
theorem deficit {x : Cell s} (short : n+1+d ≤ s.Q) (l : m ≤ n) :
    (m:ℤ) + ((d+1)/2:ℕ) ≤ toEnd false x ∨
    ((n-m:ℕ):ℤ) + ((d+1)/2:ℕ) ≤ toEnd true x := by
  simp only [toEnd,Bool.false_eq_true,ite_false,ite_true]
  omega

/-- If the designated member retains that address,
whichever valid arm or collection of domains reaches
it with fewer steps than the required distance still
has an unprotected nongerm outer endpoint. -/
theorem short_side (w : walk c j n) (ok : ∀ i ≤ n, valid (c i)) (size : n < s.Q)
    (k : (c 0).kind ≠ .germ) (member : (c n).kind = .member)
    (short : (n:ℤ) < toEnd j (c n)) :
    ¬legitimate (c 0) j :=
  fun g => short.not_ge (member_cost w ok size g k le_rfl member)

/-- A fixed protected side requires consuming the
entire deficit on the opposite side. This sharpens the
two-sided estimate when one end is already at a
legitimate boundary. -/
theorem other_side (w : walk c false n) (ok : ∀ i ≤ n, valid (c i))
    (short : n+1+d ≤ s.Q) (l : m ≤ n) (k : (c 0).kind ≠ .germ)
    (p : legitimate (c 0) false) (member : (c m).kind = .member) :
    ((n-m:ℕ):ℤ) + d ≤ toEnd true (c m) := by
  have h := member_cost w ok (by omega) p k l member
  simp only [toEnd,Bool.false_eq_true,ite_false,ite_true] at h ⊢
  omega

end
end Gacs.Paper.Thirteen
